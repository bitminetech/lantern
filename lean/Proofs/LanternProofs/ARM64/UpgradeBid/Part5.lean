import LanternProofs.UpgradeBid
import LanternProofs.ARM64.UpgradeBid.Basic

namespace Lantern.Proofs.ARM64.UpgradeBid

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.UpgradeBid hiding field
open Lantern.Proofs.UpgradeBid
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


def log5 (e : Env) (a : Args) := [
    ev e 40 (wr (a.bid+17*8) 8),
    ev e 41 (wr (a.bid+18*8) 8),
    ev e 42 (wr (a.bid+19*8) 8),
    ev e 43 (rd (header a + 424) 8),
    ev e 44 (wr (a.bid+20*8) 8),
    ev e 45,
    ev e 46 (wr (a.bid+21*8) 8)]

theorem run5 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 40 s) (bank : Copied m a 17 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 47 t ∧
      Segment e s t (log5 e a) ∧
      Copied m a 22 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s40 := s
  have h40 : Ready e 40 s40 := h
  have b40 : Copied m a 17 s40.mem.read8 := bank
  obtain ⟨s41,h41,p40,wr40,r40⟩ := publish ha h40 (by decide)
    (he.wordFits (d:=17*8) (by decide)) (output (a:=a) (j:=17) (by decide)) 31 2 136 rfl
    (by rw [g2];exact (BitVec.ofNat_add _ (136)).symm) (v:=0) (by decide) rfl
  have b41 := record b40 he (by decide) (by decide) wr40 (by rfl)
  obtain ⟨s42,h42,p41,wr41,r41⟩ := publish ha h41 (by decide)
    (he.wordFits (d:=18*8) (by decide)) (output (a:=a) (j:=18) (by decide)) 31 2 144 rfl
    (by rw [r40 2,g2];exact (BitVec.ofNat_add _ (144)).symm) (v:=0) (by decide) rfl
  have b42 := record b41 he (by decide) (by decide) wr41 (by rfl)
  obtain ⟨s43,h43,p42,wr42,r42⟩ := publish ha h42 (by decide)
    (he.wordFits (d:=19*8) (by decide)) (output (a:=a) (j:=19) (by decide)) 31 2 152 rfl
    (by rw [r41 2,r40 2,g2];exact (BitVec.ofNat_add _ (152)).symm) (v:=0) (by decide) rfl
  have b43 := record b42 he (by decide) (by decide) wr42 (by rfl)
  have span43 : Input a (header a + 424) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := readAt ha h43 (by decide) 3 1 424 (by decide) rfl
    (inRead ha h43 (span43.fit he) span43.read)
    (by rw [r42 1,r41 1,r40 1,g1];exact (BitVec.ofNat_add _ (424)).symm) (u64At m (header a + 424)) ((fromPre he span43 b43))
  have b44 : Copied m a 20 s44.mem.read8 := by rw [m43]; exact b43
  obtain ⟨s45,h45,p44,wr44,r44⟩ := publish ha h44 (by decide)
    (he.wordFits (d:=20*8) (by decide)) (output (a:=a) (j:=20) (by decide)) 3 2 160 rfl
    (by rw [r43 2 (by decide) (by decide),r42 2,r41 2,r40 2,g2];exact (BitVec.ofNat_add _ (160)).symm) (v:=u64At m (header a + 424)) (ComputeForkVersion.u64At_lt _ _) x43
  have b45 := record b44 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr44 (by rfl)
  have cpu45 : e.prog.evalInst (.moveWide .W64 .MOVN (r 3) 0 0) s45 = (put s45 3 (addr (18446744073709551615))).advancePC := by
    rfl
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op:=.moveWide .W64 .MOVN (r 3) 0 0) rfl rfl rfl 3 (by decide) _ cpu45 [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)
  have b46 : Copied m a 21 s46.mem.read8 := by rw [m45]; exact b45
  obtain ⟨s47,h47,p46,wr46,r46⟩ := publish ha h46 (by decide)
    (he.wordFits (d:=21*8) (by decide)) (output (a:=a) (j:=21) (by decide)) 3 2 168 rfl
    (by rw [r45 2 (by decide) (by decide),r44 2,r43 2 (by decide) (by decide),r42 2,r41 2,r40 2,g2];exact (BitVec.ofNat_add _ (168)).symm) (v:=18446744073709551615) (by decide) x45
  have b47 := record b46 he (by decide) (by decide) wr46 (by rfl)
  exact ⟨_,
    h47,
    ((((((p40.join p41).join p42).join p43).join p44).join p45).join p46),
    b47,
    (by rw [r46 0, r45 0 (by decide) (by decide), r44 0, r43 0 (by decide) (by decide), r42 0, r41 0, r40 0, g0]),
    (by rw [r46 2, r45 2 (by decide) (by decide), r44 2, r43 2 (by decide) (by decide), r42 2, r41 2, r40 2, g2]),
    (by rw [r46 1, r45 1 (by decide) (by decide), r44 1, r43 1 (by decide) (by decide), r42 1, r41 1, r40 1, g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
