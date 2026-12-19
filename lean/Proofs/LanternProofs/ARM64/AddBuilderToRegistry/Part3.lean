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


def log3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 43 (rd (a.recipient+0) 1),
    ev e 44 (wr (target m a+49) 1),
    ev e 45 (rd (a.recipient+1) 1),
    ev e 46 (wr (target m a+50) 1),
    ev e 47 (rd (a.recipient+2) 1),
    ev e 48 (wr (target m a+51) 1),
    ev e 49 (rd (a.recipient+3) 1),
    ev e 50 (wr (target m a+52) 1)]

theorem run3 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 43 s) (bank : Bank m a 8 s.mem.read8)
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 51 t ∧
      Segment e s t (log3 e m a) ∧
      Bank m a 12 t.mem.read8 ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s43 := s
  have h43 : Ready e 43 s43 := h
  have b43 : Bank m a 8 s43.mem.read8 := bank
  have fit43 : Fits (a.recipient+0) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span43 (q : Reference.Address) (hq : Within (a.recipient+0) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := readOne ha h43 (by decide) 9 3 0 (by decide) rfl
    fit43 (fun q hq => Or.inr (span43 q hq))
    (by rw [g3];exact BitVec.add_zero _) (u8At m (a.recipient+0)) ((b43.input he fit43 span43))
  have b44 : Bank m a 8 s44.mem.read8 := by rw [m43]; exact b43
  obtain ⟨s45,h45,p44,wr44,r44⟩ := publishByte ha h44 (by decide)
    (fit he b44.ready (off:=49) (n:=1) (by decide)) (output he b44.ready (by decide)) 9 8 49 rfl
    (by rw [r43 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 49).symm) (v:=u8At m (a.recipient+0)) (byteBound _ _) x43
  have b45 := record b44 he (by decide) wr44
  have fit45 : Fits (a.recipient+1) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span45 (q : Reference.Address) (hq : Within (a.recipient+1) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := readOne ha h45 (by decide) 9 3 1 (by decide) rfl
    fit45 (fun q hq => Or.inr (span45 q hq))
    (by rw [r44 3,r43 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 1).symm) (u8At m (a.recipient+1)) ((b45.input he fit45 span45))
  have b46 : Bank m a 9 s46.mem.read8 := by rw [m45]; exact b45
  obtain ⟨s47,h47,p46,wr46,r46⟩ := publishByte ha h46 (by decide)
    (fit he b46.ready (off:=50) (n:=1) (by decide)) (output he b46.ready (by decide)) 9 8 50 rfl
    (by rw [r45 8 (by decide) (by decide),r44 8,r43 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 50).symm) (v:=u8At m (a.recipient+1)) (byteBound _ _) x45
  have b47 := record b46 he (by decide) wr46
  have fit47 : Fits (a.recipient+2) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span47 (q : Reference.Address) (hq : Within (a.recipient+2) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := readOne ha h47 (by decide) 9 3 2 (by decide) rfl
    fit47 (fun q hq => Or.inr (span47 q hq))
    (by rw [r46 3,r45 3 (by decide) (by decide),r44 3,r43 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 2).symm) (u8At m (a.recipient+2)) ((b47.input he fit47 span47))
  have b48 : Bank m a 10 s48.mem.read8 := by rw [m47]; exact b47
  obtain ⟨s49,h49,p48,wr48,r48⟩ := publishByte ha h48 (by decide)
    (fit he b48.ready (off:=51) (n:=1) (by decide)) (output he b48.ready (by decide)) 9 8 51 rfl
    (by rw [r47 8 (by decide) (by decide),r46 8,r45 8 (by decide) (by decide),r44 8,r43 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 51).symm) (v:=u8At m (a.recipient+2)) (byteBound _ _) x47
  have b49 := record b48 he (by decide) wr48
  have fit49 : Fits (a.recipient+3) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span49 (q : Reference.Address) (hq : Within (a.recipient+3) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := readOne ha h49 (by decide) 9 3 3 (by decide) rfl
    fit49 (fun q hq => Or.inr (span49 q hq))
    (by rw [r48 3,r47 3 (by decide) (by decide),r46 3,r45 3 (by decide) (by decide),r44 3,r43 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 3).symm) (u8At m (a.recipient+3)) ((b49.input he fit49 span49))
  have b50 : Bank m a 11 s50.mem.read8 := by rw [m49]; exact b49
  obtain ⟨s51,h51,p50,wr50,r50⟩ := publishByte ha h50 (by decide)
    (fit he b50.ready (off:=52) (n:=1) (by decide)) (output he b50.ready (by decide)) 9 8 52 rfl
    (by rw [r49 8 (by decide) (by decide),r48 8,r47 8 (by decide) (by decide),r46 8,r45 8 (by decide) (by decide),r44 8,r43 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 52).symm) (v:=u8At m (a.recipient+3)) (byteBound _ _) x49
  have b51 := record b50 he (by decide) wr50
  exact ⟨_,
    h51,
    (((((((p43.join p44).join p45).join p46).join p47).join p48).join p49).join p50),
    b51,
    (by rw [r50 3, r49 3 (by decide) (by decide), r48 3, r47 3 (by decide) (by decide), r46 3, r45 3 (by decide) (by decide), r44 3, r43 3 (by decide) (by decide), g3]),
    (by rw [r50 4, r49 4 (by decide) (by decide), r48 4, r47 4 (by decide) (by decide), r46 4, r45 4 (by decide) (by decide), r44 4, r43 4 (by decide) (by decide), g4]),
    (by rw [r50 5, r49 5 (by decide) (by decide), r48 5, r47 5 (by decide) (by decide), r46 5, r45 5 (by decide) (by decide), r44 5, r43 5 (by decide) (by decide), g5]),
    (by rw [r50 8, r49 8 (by decide) (by decide), r48 8, r47 8 (by decide) (by decide), r46 8, r45 8 (by decide) (by decide), r44 8, r43 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
