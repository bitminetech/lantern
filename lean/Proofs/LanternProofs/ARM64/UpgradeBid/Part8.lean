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


def log8 (e : Env) (a : Args) := [
    ev e 59,
    ev e 60,
    ev e 61,
    ev e 62,
    ev e 63 (wr (a.bid+28*8) 8)]

theorem run8 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 59 s) (bank : Copied m a 28 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 64 t ∧
      Segment e s t (log8 e a) ∧
      Copied m a 29 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s59 := s
  have h59 : Ready e 59 s59 := h
  have b59 : Copied m a 28 s59.mem.read8 := bank
  have cpu59 : e.prog.evalInst (movZ 3 22280) s59 = (put s59 3 (addr (22280))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s60,h60,p59,x59,r59,m59⟩ := register ha h59 (by decide)
    (op:=movZ 3 22280) rfl rfl rfl 3 (by decide) _ cpu59 [] (Event.mk.injEq .. |>.mpr ⟨h59.pc,h59.sp,rfl,rfl⟩)
  have b60 : Copied m a 28 s60.mem.read8 := by rw [m59]; exact b59
  have cpu60 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0xc4f7 16) s60 = (put s60 3 (addr (3304544008))).advancePC := by
    change (put s60 3 ((get s60 3 &&& ~~~((0xffff#64) <<< 16)) |||
      ((0xc4f7 : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x59];rfl
  obtain ⟨s61,h61,p60,x60,r60,m60⟩ := register ha h60 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0xc4f7 16) rfl rfl rfl 3 (by decide) _ cpu60 [] (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have b61 : Copied m a 28 s61.mem.read8 := by rw [m60]; exact b60
  have cpu61 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0x5eac 32) s61 = (put s61 3 (addr (104096131929864))).advancePC := by
    change (put s61 3 ((get s61 3 &&& ~~~((0xffff#64) <<< 32)) |||
      ((0x5eac : BitVec 16).zeroExtend 64 <<< 32))).advancePC = _
    rw [x60];rfl
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := register ha h61 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0x5eac 32) rfl rfl rfl 3 (by decide) _ cpu61 [] (Event.mk.injEq .. |>.mpr ⟨h61.pc,h61.sp,rfl,rfl⟩)
  have b62 : Copied m a 28 s62.mem.read8 := by rw [m61]; exact b61
  have cpu62 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0xce27 48) s62 = (put s62 3 (addr (14854945992036800264))).advancePC := by
    change (put s62 3 ((get s62 3 &&& ~~~((0xffff#64) <<< 48)) |||
      ((0xce27 : BitVec 16).zeroExtend 64 <<< 48))).advancePC = _
    rw [x61];rfl
  obtain ⟨s63,h63,p62,x62,r62,m62⟩ := register ha h62 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0xce27 48) rfl rfl rfl 3 (by decide) _ cpu62 [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  have b63 : Copied m a 28 s63.mem.read8 := by rw [m62]; exact b62
  obtain ⟨s64,h64,p63,wr63,r63⟩ := publish ha h63 (by decide)
    (he.wordFits (d:=28*8) (by decide)) (output (a:=a) (j:=28) (by decide)) 3 2 224 rfl
    (by rw [r62 2 (by decide) (by decide),r61 2 (by decide) (by decide),r60 2 (by decide) (by decide),r59 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (224)).symm) (v:=14854945992036800264) (by decide) x62
  have b64 := record b63 he (by decide) (by decide) wr63 (by rfl)
  exact ⟨_,
    h64,
    ((((p59.join p60).join p61).join p62).join p63),
    b64,
    (by rw [r63 0, r62 0 (by decide) (by decide), r61 0 (by decide) (by decide), r60 0 (by decide) (by decide), r59 0 (by decide) (by decide), g0]),
    (by rw [r63 2, r62 2 (by decide) (by decide), r61 2 (by decide) (by decide), r60 2 (by decide) (by decide), r59 2 (by decide) (by decide), g2]),
    (by rw [r63 1, r62 1 (by decide) (by decide), r61 1 (by decide) (by decide), r60 1 (by decide) (by decide), r59 1 (by decide) (by decide), g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
