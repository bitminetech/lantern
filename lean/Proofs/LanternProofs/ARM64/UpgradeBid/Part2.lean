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


def log2 (e : Env) (a : Args) := [
    ev e 15 (rd (a.pre + 88) 8),
    ev e 16 (wr (a.bid+5*8) 8),
    ev e 17 (rd (a.pre + 96) 8),
    ev e 18 (wr (a.bid+6*8) 8),
    ev e 19 (rd (a.pre + 104) 8),
    ev e 20 (wr (a.bid+7*8) 8),
    ev e 21 (rd (a.pre + 112) 8),
    ev e 22 (wr (a.bid+8*8) 8)]

theorem run2 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 15 s) (bank : Copied m a 5 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 23 t ∧
      Segment e s t (log2 e a) ∧
      Copied m a 9 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s15 := s
  have h15 : Ready e 15 s15 := h
  have b15 : Copied m a 5 s15.mem.read8 := bank
  have span15 : Input a (a.pre + 88) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := readAt ha h15 (by decide) 3 0 88 (by decide) rfl
    (inRead ha h15 (span15.fit he) span15.read)
    (by rw [g0];exact (BitVec.ofNat_add _ (88)).symm) (u64At m (a.pre + 88)) ((fromPre he span15 b15))
  have b16 : Copied m a 5 s16.mem.read8 := by rw [m15]; exact b15
  obtain ⟨s17,h17,p16,wr16,r16⟩ := publish ha h16 (by decide)
    (he.wordFits (d:=5*8) (by decide)) (output (a:=a) (j:=5) (by decide)) 3 2 40 rfl
    (by rw [r15 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (40)).symm) (v:=u64At m (a.pre + 88)) (ComputeForkVersion.u64At_lt _ _) x15
  have b17 := record b16 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr16 (by rfl)
  have span17 : Input a (a.pre + 96) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := readAt ha h17 (by decide) 3 0 96 (by decide) rfl
    (inRead ha h17 (span17.fit he) span17.read)
    (by rw [r16 0,r15 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ (96)).symm) (u64At m (a.pre + 96)) ((fromPre he span17 b17))
  have b18 : Copied m a 6 s18.mem.read8 := by rw [m17]; exact b17
  obtain ⟨s19,h19,p18,wr18,r18⟩ := publish ha h18 (by decide)
    (he.wordFits (d:=6*8) (by decide)) (output (a:=a) (j:=6) (by decide)) 3 2 48 rfl
    (by rw [r17 2 (by decide) (by decide),r16 2,r15 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (48)).symm) (v:=u64At m (a.pre + 96)) (ComputeForkVersion.u64At_lt _ _) x17
  have b19 := record b18 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr18 (by rfl)
  have span19 : Input a (a.pre + 104) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := readAt ha h19 (by decide) 3 0 104 (by decide) rfl
    (inRead ha h19 (span19.fit he) span19.read)
    (by rw [r18 0,r17 0 (by decide) (by decide),r16 0,r15 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ (104)).symm) (u64At m (a.pre + 104)) ((fromPre he span19 b19))
  have b20 : Copied m a 7 s20.mem.read8 := by rw [m19]; exact b19
  obtain ⟨s21,h21,p20,wr20,r20⟩ := publish ha h20 (by decide)
    (he.wordFits (d:=7*8) (by decide)) (output (a:=a) (j:=7) (by decide)) 3 2 56 rfl
    (by rw [r19 2 (by decide) (by decide),r18 2,r17 2 (by decide) (by decide),r16 2,r15 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (56)).symm) (v:=u64At m (a.pre + 104)) (ComputeForkVersion.u64At_lt _ _) x19
  have b21 := record b20 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr20 (by rfl)
  have span21 : Input a (a.pre + 112) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := readAt ha h21 (by decide) 3 0 112 (by decide) rfl
    (inRead ha h21 (span21.fit he) span21.read)
    (by rw [r20 0,r19 0 (by decide) (by decide),r18 0,r17 0 (by decide) (by decide),r16 0,r15 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add _ (112)).symm) (u64At m (a.pre + 112)) ((fromPre he span21 b21))
  have b22 : Copied m a 8 s22.mem.read8 := by rw [m21]; exact b21
  obtain ⟨s23,h23,p22,wr22,r22⟩ := publish ha h22 (by decide)
    (he.wordFits (d:=8*8) (by decide)) (output (a:=a) (j:=8) (by decide)) 3 2 64 rfl
    (by rw [r21 2 (by decide) (by decide),r20 2,r19 2 (by decide) (by decide),r18 2,r17 2 (by decide) (by decide),r16 2,r15 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (64)).symm) (v:=u64At m (a.pre + 112)) (ComputeForkVersion.u64At_lt _ _) x21
  have b23 := record b22 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr22 (by rfl)
  exact ⟨_,
    h23,
    (((((((p15.join p16).join p17).join p18).join p19).join p20).join p21).join p22),
    b23,
    (by rw [r22 0, r21 0 (by decide) (by decide), r20 0, r19 0 (by decide) (by decide), r18 0, r17 0 (by decide) (by decide), r16 0, r15 0 (by decide) (by decide), g0]),
    (by rw [r22 2, r21 2 (by decide) (by decide), r20 2, r19 2 (by decide) (by decide), r18 2, r17 2 (by decide) (by decide), r16 2, r15 2 (by decide) (by decide), g2]),
    (by rw [r22 1, r21 1 (by decide) (by decide), r20 1, r19 1 (by decide) (by decide), r18 1, r17 1 (by decide) (by decide), r16 1, r15 1 (by decide) (by decide), g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
