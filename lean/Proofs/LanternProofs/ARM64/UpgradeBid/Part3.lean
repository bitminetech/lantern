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


def log3 (e : Env) (a : Args) := [
    ev e 23 (rd (header a + 496) 8),
    ev e 24 (wr (a.bid+9*8) 8),
    ev e 25 (rd (header a + 504) 8),
    ev e 26 (wr (a.bid+10*8) 8),
    ev e 27 (rd (header a + 512) 8),
    ev e 28 (wr (a.bid+11*8) 8),
    ev e 29 (rd (header a + 520) 8),
    ev e 30 (wr (a.bid+12*8) 8)]

theorem run3 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 23 s) (bank : Copied m a 9 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 31 t ∧
      Segment e s t (log3 e a) ∧
      Copied m a 13 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s23 := s
  have h23 : Ready e 23 s23 := h
  have b23 : Copied m a 9 s23.mem.read8 := bank
  have span23 : Input a (header a + 496) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := readAt ha h23 (by decide) 3 1 496 (by decide) rfl
    (inRead ha h23 (span23.fit he) span23.read)
    (by rw [g1];exact (BitVec.ofNat_add _ (496)).symm) (u64At m (header a + 496)) ((fromPre he span23 b23))
  have b24 : Copied m a 9 s24.mem.read8 := by rw [m23]; exact b23
  obtain ⟨s25,h25,p24,wr24,r24⟩ := publish ha h24 (by decide)
    (he.wordFits (d:=9*8) (by decide)) (output (a:=a) (j:=9) (by decide)) 3 2 72 rfl
    (by rw [r23 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (72)).symm) (v:=u64At m (header a + 496)) (ComputeForkVersion.u64At_lt _ _) x23
  have b25 := record b24 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr24 (by rfl)
  have span25 : Input a (header a + 504) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := readAt ha h25 (by decide) 3 1 504 (by decide) rfl
    (inRead ha h25 (span25.fit he) span25.read)
    (by rw [r24 1,r23 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add _ (504)).symm) (u64At m (header a + 504)) ((fromPre he span25 b25))
  have b26 : Copied m a 10 s26.mem.read8 := by rw [m25]; exact b25
  obtain ⟨s27,h27,p26,wr26,r26⟩ := publish ha h26 (by decide)
    (he.wordFits (d:=10*8) (by decide)) (output (a:=a) (j:=10) (by decide)) 3 2 80 rfl
    (by rw [r25 2 (by decide) (by decide),r24 2,r23 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (80)).symm) (v:=u64At m (header a + 504)) (ComputeForkVersion.u64At_lt _ _) x25
  have b27 := record b26 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr26 (by rfl)
  have span27 : Input a (header a + 512) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s28,h28,p27,x27,r27,m27⟩ := readAt ha h27 (by decide) 3 1 512 (by decide) rfl
    (inRead ha h27 (span27.fit he) span27.read)
    (by rw [r26 1,r25 1 (by decide) (by decide),r24 1,r23 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add _ (512)).symm) (u64At m (header a + 512)) ((fromPre he span27 b27))
  have b28 : Copied m a 11 s28.mem.read8 := by rw [m27]; exact b27
  obtain ⟨s29,h29,p28,wr28,r28⟩ := publish ha h28 (by decide)
    (he.wordFits (d:=11*8) (by decide)) (output (a:=a) (j:=11) (by decide)) 3 2 88 rfl
    (by rw [r27 2 (by decide) (by decide),r26 2,r25 2 (by decide) (by decide),r24 2,r23 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (88)).symm) (v:=u64At m (header a + 512)) (ComputeForkVersion.u64At_lt _ _) x27
  have b29 := record b28 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr28 (by rfl)
  have span29 : Input a (header a + 520) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := readAt ha h29 (by decide) 3 1 520 (by decide) rfl
    (inRead ha h29 (span29.fit he) span29.read)
    (by rw [r28 1,r27 1 (by decide) (by decide),r26 1,r25 1 (by decide) (by decide),r24 1,r23 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add _ (520)).symm) (u64At m (header a + 520)) ((fromPre he span29 b29))
  have b30 : Copied m a 12 s30.mem.read8 := by rw [m29]; exact b29
  obtain ⟨s31,h31,p30,wr30,r30⟩ := publish ha h30 (by decide)
    (he.wordFits (d:=12*8) (by decide)) (output (a:=a) (j:=12) (by decide)) 3 2 96 rfl
    (by rw [r29 2 (by decide) (by decide),r28 2,r27 2 (by decide) (by decide),r26 2,r25 2 (by decide) (by decide),r24 2,r23 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (96)).symm) (v:=u64At m (header a + 520)) (ComputeForkVersion.u64At_lt _ _) x29
  have b31 := record b30 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr30 (by rfl)
  exact ⟨_,
    h31,
    (((((((p23.join p24).join p25).join p26).join p27).join p28).join p29).join p30),
    b31,
    (by rw [r30 0, r29 0 (by decide) (by decide), r28 0, r27 0 (by decide) (by decide), r26 0, r25 0 (by decide) (by decide), r24 0, r23 0 (by decide) (by decide), g0]),
    (by rw [r30 2, r29 2 (by decide) (by decide), r28 2, r27 2 (by decide) (by decide), r26 2, r25 2 (by decide) (by decide), r24 2, r23 2 (by decide) (by decide), g2]),
    (by rw [r30 1, r29 1 (by decide) (by decide), r28 1, r27 1 (by decide) (by decide), r26 1, r25 1 (by decide) (by decide), r24 1, r23 1 (by decide) (by decide), g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
