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


def log1 (e : Env) (a : Args) := [
    ev e 7 (rd (header a + 8) 8),
    ev e 8 (wr (a.bid+1*8) 8),
    ev e 9 (rd (header a + 16) 8),
    ev e 10 (wr (a.bid+2*8) 8),
    ev e 11 (rd (header a + 24) 8),
    ev e 12 (wr (a.bid+3*8) 8),
    ev e 13 (rd (header a + 32) 8),
    ev e 14 (wr (a.bid+4*8) 8)]

theorem run1 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 7 s) (bank : Copied m a 1 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 15 t ∧
      Segment e s t (log1 e a) ∧
      Copied m a 5 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s7 := s
  have h7 : Ready e 7 s7 := h
  have b7 : Copied m a 1 s7.mem.read8 := bank
  have span7 : Input a (header a + 8) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := readAt ha h7 (by decide) 3 1 8 (by decide) rfl
    (inRead ha h7 (span7.fit he) span7.read)
    (by rw [g1];exact (BitVec.ofNat_add _ (8)).symm) (u64At m (header a + 8)) ((fromPre he span7 b7))
  have b8 : Copied m a 1 s8.mem.read8 := by rw [m7]; exact b7
  obtain ⟨s9,h9,p8,wr8,r8⟩ := publish ha h8 (by decide)
    (he.wordFits (d:=1*8) (by decide)) (output (a:=a) (j:=1) (by decide)) 3 2 8 rfl
    (by rw [r7 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (8)).symm) (v:=u64At m (header a + 8)) (ComputeForkVersion.u64At_lt _ _) x7
  have b9 := record b8 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr8 (by rfl)
  have span9 : Input a (header a + 16) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := readAt ha h9 (by decide) 3 1 16 (by decide) rfl
    (inRead ha h9 (span9.fit he) span9.read)
    (by rw [r8 1,r7 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add _ (16)).symm) (u64At m (header a + 16)) ((fromPre he span9 b9))
  have b10 : Copied m a 2 s10.mem.read8 := by rw [m9]; exact b9
  obtain ⟨s11,h11,p10,wr10,r10⟩ := publish ha h10 (by decide)
    (he.wordFits (d:=2*8) (by decide)) (output (a:=a) (j:=2) (by decide)) 3 2 16 rfl
    (by rw [r9 2 (by decide) (by decide),r8 2,r7 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (16)).symm) (v:=u64At m (header a + 16)) (ComputeForkVersion.u64At_lt _ _) x9
  have b11 := record b10 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr10 (by rfl)
  have span11 : Input a (header a + 24) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := readAt ha h11 (by decide) 3 1 24 (by decide) rfl
    (inRead ha h11 (span11.fit he) span11.read)
    (by rw [r10 1,r9 1 (by decide) (by decide),r8 1,r7 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add _ (24)).symm) (u64At m (header a + 24)) ((fromPre he span11 b11))
  have b12 : Copied m a 3 s12.mem.read8 := by rw [m11]; exact b11
  obtain ⟨s13,h13,p12,wr12,r12⟩ := publish ha h12 (by decide)
    (he.wordFits (d:=3*8) (by decide)) (output (a:=a) (j:=3) (by decide)) 3 2 24 rfl
    (by rw [r11 2 (by decide) (by decide),r10 2,r9 2 (by decide) (by decide),r8 2,r7 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (24)).symm) (v:=u64At m (header a + 24)) (ComputeForkVersion.u64At_lt _ _) x11
  have b13 := record b12 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr12 (by rfl)
  have span13 : Input a (header a + 32) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s14,h14,p13,x13,r13,m13⟩ := readAt ha h13 (by decide) 3 1 32 (by decide) rfl
    (inRead ha h13 (span13.fit he) span13.read)
    (by rw [r12 1,r11 1 (by decide) (by decide),r10 1,r9 1 (by decide) (by decide),r8 1,r7 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add _ (32)).symm) (u64At m (header a + 32)) ((fromPre he span13 b13))
  have b14 : Copied m a 4 s14.mem.read8 := by rw [m13]; exact b13
  obtain ⟨s15,h15,p14,wr14,r14⟩ := publish ha h14 (by decide)
    (he.wordFits (d:=4*8) (by decide)) (output (a:=a) (j:=4) (by decide)) 3 2 32 rfl
    (by rw [r13 2 (by decide) (by decide),r12 2,r11 2 (by decide) (by decide),r10 2,r9 2 (by decide) (by decide),r8 2,r7 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (32)).symm) (v:=u64At m (header a + 32)) (ComputeForkVersion.u64At_lt _ _) x13
  have b15 := record b14 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr14 (by rfl)
  exact ⟨_,
    h15,
    (((((((p7.join p8).join p9).join p10).join p11).join p12).join p13).join p14),
    b15,
    (by rw [r14 0, r13 0 (by decide) (by decide), r12 0, r11 0 (by decide) (by decide), r10 0, r9 0 (by decide) (by decide), r8 0, r7 0 (by decide) (by decide), g0]),
    (by rw [r14 2, r13 2 (by decide) (by decide), r12 2, r11 2 (by decide) (by decide), r10 2, r9 2 (by decide) (by decide), r8 2, r7 2 (by decide) (by decide), g2]),
    (by rw [r14 1, r13 1 (by decide) (by decide), r12 1, r11 1 (by decide) (by decide), r10 1, r9 1 (by decide) (by decide), r8 1, r7 1 (by decide) (by decide), g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
