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


def log4 (e : Env) (a : Args) := [
    ev e 31,
    ev e 32 (rd (header a + 380 + 0) 8),
    ev e 33 (wr (a.bid+13*8) 8),
    ev e 34 (rd (header a + 380 + 8) 8),
    ev e 35 (wr (a.bid+14*8) 8),
    ev e 36 (rd (header a + 380 + 16) 8),
    ev e 37 (wr (a.bid+15*8) 8),
    ev e 38 (rd (header a + 380 + 24) 8),
    ev e 39 (wr (a.bid+16*8) 8)]

theorem run4 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 31 s) (bank : Copied m a 13 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 40 t ∧
      Segment e s t (log4 e a) ∧
      Copied m a 17 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s31 := s
  have h31 : Ready e 31 s31 := h
  have b31 : Copied m a 13 s31.mem.read8 := bank
  have cpu31 : e.prog.evalInst (.addSubImm .W64 .ADD (r 4) (r 1) 380 false) s31 = (put s31 4 (addr (header a + 380))).advancePC := by
    change e.prog.evalInst (immOp .ADD 4 1 380) s31 = _
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun z => (put s31 4 z).advancePC) (BitVec.ofNat_add _ 380).symm
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := register ha h31 (by decide)
    (op:=.addSubImm .W64 .ADD (r 4) (r 1) 380 false) rfl rfl rfl 4 (by decide) _ cpu31 [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  have b32 : Copied m a 13 s32.mem.read8 := by rw [m31]; exact b31
  have span32 : Input a (header a + 380 + 0) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := readAt ha h32 (by decide) 3 4 0 (by decide) rfl
    (inRead ha h32 (span32.fit he) span32.read)
    (by rw [x31];exact (BitVec.ofNat_add (header a + 380) 0).symm) (u64At m (header a + 380 + 0)) ((fromPre he span32 b32))
  have b33 : Copied m a 13 s33.mem.read8 := by rw [m32]; exact b32
  obtain ⟨s34,h34,p33,wr33,r33⟩ := publish ha h33 (by decide)
    (he.wordFits (d:=13*8) (by decide)) (output (a:=a) (j:=13) (by decide)) 3 2 104 rfl
    (by rw [r32 2 (by decide) (by decide),r31 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (104)).symm) (v:=u64At m (header a + 380 + 0)) (ComputeForkVersion.u64At_lt _ _) x32
  have b34 := record b33 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr33 (by rfl)
  have span34 : Input a (header a + 380 + 8) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := readAt ha h34 (by decide) 3 4 8 (by decide) rfl
    (inRead ha h34 (span34.fit he) span34.read)
    (by rw [r33 4,r32 4 (by decide) (by decide),x31];exact (BitVec.ofNat_add (header a + 380) 8).symm) (u64At m (header a + 380 + 8)) ((fromPre he span34 b34))
  have b35 : Copied m a 14 s35.mem.read8 := by rw [m34]; exact b34
  obtain ⟨s36,h36,p35,wr35,r35⟩ := publish ha h35 (by decide)
    (he.wordFits (d:=14*8) (by decide)) (output (a:=a) (j:=14) (by decide)) 3 2 112 rfl
    (by rw [r34 2 (by decide) (by decide),r33 2,r32 2 (by decide) (by decide),r31 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (112)).symm) (v:=u64At m (header a + 380 + 8)) (ComputeForkVersion.u64At_lt _ _) x34
  have b36 := record b35 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr35 (by rfl)
  have span36 : Input a (header a + 380 + 16) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := readAt ha h36 (by decide) 3 4 16 (by decide) rfl
    (inRead ha h36 (span36.fit he) span36.read)
    (by rw [r35 4,r34 4 (by decide) (by decide),r33 4,r32 4 (by decide) (by decide),x31];exact (BitVec.ofNat_add (header a + 380) 16).symm) (u64At m (header a + 380 + 16)) ((fromPre he span36 b36))
  have b37 : Copied m a 15 s37.mem.read8 := by rw [m36]; exact b36
  obtain ⟨s38,h38,p37,wr37,r37⟩ := publish ha h37 (by decide)
    (he.wordFits (d:=15*8) (by decide)) (output (a:=a) (j:=15) (by decide)) 3 2 120 rfl
    (by rw [r36 2 (by decide) (by decide),r35 2,r34 2 (by decide) (by decide),r33 2,r32 2 (by decide) (by decide),r31 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (120)).symm) (v:=u64At m (header a + 380 + 16)) (ComputeForkVersion.u64At_lt _ _) x36
  have b38 := record b37 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr37 (by rfl)
  have span38 : Input a (header a + 380 + 24) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> unfold header <;> omega
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := readAt ha h38 (by decide) 3 4 24 (by decide) rfl
    (inRead ha h38 (span38.fit he) span38.read)
    (by rw [r37 4,r36 4 (by decide) (by decide),r35 4,r34 4 (by decide) (by decide),r33 4,r32 4 (by decide) (by decide),x31];exact (BitVec.ofNat_add (header a + 380) 24).symm) (u64At m (header a + 380 + 24)) ((fromPre he span38 b38))
  have b39 : Copied m a 16 s39.mem.read8 := by rw [m38]; exact b38
  obtain ⟨s40,h40,p39,wr39,r39⟩ := publish ha h39 (by decide)
    (he.wordFits (d:=16*8) (by decide)) (output (a:=a) (j:=16) (by decide)) 3 2 128 rfl
    (by rw [r38 2 (by decide) (by decide),r37 2,r36 2 (by decide) (by decide),r35 2,r34 2 (by decide) (by decide),r33 2,r32 2 (by decide) (by decide),r31 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (128)).symm) (v:=u64At m (header a + 380 + 24)) (ComputeForkVersion.u64At_lt _ _) x38
  have b40 := record b39 he (by decide) (ComputeForkVersion.u64At_lt _ _) wr39 (by rfl)
  exact ⟨_,
    h40,
    ((((((((p31.join p32).join p33).join p34).join p35).join p36).join p37).join p38).join p39),
    b40,
    (by rw [r39 0, r38 0 (by decide) (by decide), r37 0, r36 0 (by decide) (by decide), r35 0, r34 0 (by decide) (by decide), r33 0, r32 0 (by decide) (by decide), r31 0 (by decide) (by decide), g0]),
    (by rw [r39 2, r38 2 (by decide) (by decide), r37 2, r36 2 (by decide) (by decide), r35 2, r34 2 (by decide) (by decide), r33 2, r32 2 (by decide) (by decide), r31 2 (by decide) (by decide), g2]),
    (by rw [r39 1, r38 1 (by decide) (by decide), r37 1, r36 1 (by decide) (by decide), r35 1, r34 1 (by decide) (by decide), r33 1, r32 1 (by decide) (by decide), r31 1 (by decide) (by decide), g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
