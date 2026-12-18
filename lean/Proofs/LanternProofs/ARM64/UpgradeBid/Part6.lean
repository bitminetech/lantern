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


def log6 (e : Env) (a : Args) := [
    ev e 47 (rd (a.pre + 72) 8),
    ev e 48 (wr (a.bid+22*8) 8),
    ev e 49 (wr (a.bid+23*8) 8),
    ev e 50 (wr (a.bid+24*8) 8),
    ev e 51,
    ev e 52 (wr (a.bid+25*8) 8),
    ev e 53 (wr (a.bid+26*8) 8)]

theorem run6 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 47 s) (bank : Copied m a 22 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 54 t ∧
      Segment e s t (log6 e a) ∧
      Copied m a 27 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s47 := s
  have h47 : Ready e 47 s47 := h
  have b47 : Copied m a 22 s47.mem.read8 := bank
  have span47 : Input a (a.pre + 72) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := readAt ha h47 (by decide) 3 0 72 (by decide) rfl
    (inRead ha h47 (span47.fit he) span47.read)
    (by rw [g0];exact (BitVec.ofNat_add _ (72)).symm) (u64At m (a.pre + 72)) ((fromPre he span47 b47))
  have b48 : Copied m a 22 s48.mem.read8 := by rw [m47]; exact b47
  obtain ⟨s49,h49,p48,wr48,r48⟩ := publish ha h48 (by decide)
    (he.wordFits (d:=22*8) (by decide)) (output (a:=a) (j:=22) (by decide)) 3 2 176 rfl
    (by rw [r47 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (176)).symm) (v:=u64At m (a.pre + 72)) (ComputeForkVersion.u64At_lt _ _) x47
  have b49 := record b48 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr48 (by rfl)
  obtain ⟨s50,h50,p49,wr49,r49⟩ := publish ha h49 (by decide)
    (he.wordFits (d:=23*8) (by decide)) (output (a:=a) (j:=23) (by decide)) 31 2 184 rfl
    (by rw [r48 2,r47 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (184)).symm) (v:=0) (by decide) rfl
  have b50 := record b49 he (by decide) (by decide) wr49 (by rfl)
  obtain ⟨s51,h51,p50,wr50,r50⟩ := publish ha h50 (by decide)
    (he.wordFits (d:=24*8) (by decide)) (output (a:=a) (j:=24) (by decide)) 31 2 192 rfl
    (by rw [r49 2,r48 2,r47 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (192)).symm) (v:=0) (by decide) rfl
  have b51 := record b50 he (by decide) (by decide) wr50 (by rfl)
  have cpu51 : e.prog.evalInst (movZ 3 248) s51 = (put s51 3 (addr (248))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := register ha h51 (by decide)
    (op:=movZ 3 248) rfl rfl rfl 3 (by decide) _ cpu51 [] (Event.mk.injEq .. |>.mpr ⟨h51.pc,h51.sp,rfl,rfl⟩)
  have b52 : Copied m a 25 s52.mem.read8 := by rw [m51]; exact b51
  obtain ⟨s53,h53,p52,wr52,r52⟩ := publish ha h52 (by decide)
    (he.wordFits (d:=25*8) (by decide)) (output (a:=a) (j:=25) (by decide)) 3 2 200 rfl
    (by rw [r51 2 (by decide) (by decide),r50 2,r49 2,r48 2,r47 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (200)).symm) (v:=248) (by decide) x51
  have b53 := record b52 he (by decide) (by decide) wr52 (by rfl)
  obtain ⟨s54,h54,p53,wr53,r53⟩ := publish ha h53 (by decide)
    (he.wordFits (d:=26*8) (by decide)) (output (a:=a) (j:=26) (by decide)) 31 2 208 rfl
    (by rw [r52 2,r51 2 (by decide) (by decide),r50 2,r49 2,r48 2,r47 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (208)).symm) (v:=0) (by decide) rfl
  have b54 := record b53 he (by decide) (by decide) wr53 (by rfl)
  exact ⟨_,
    h54,
    ((((((p47.join p48).join p49).join p50).join p51).join p52).join p53),
    b54,
    (by rw [r53 0, r52 0, r51 0 (by decide) (by decide), r50 0, r49 0, r48 0, r47 0 (by decide) (by decide), g0]),
    (by rw [r53 2, r52 2, r51 2 (by decide) (by decide), r50 2, r49 2, r48 2, r47 2 (by decide) (by decide), g2]),
    (by rw [r53 1, r52 1, r51 1 (by decide) (by decide), r50 1, r49 1, r48 1, r47 1 (by decide) (by decide), g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
