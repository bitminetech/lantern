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


def log7 (e : Env) (a : Args) := [
    ev e 54,
    ev e 55,
    ev e 56,
    ev e 57,
    ev e 58 (wr (a.bid+27*8) 8)]

theorem run7 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 54 s) (bank : Copied m a 27 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 59 t ∧
      Segment e s t (log7 e a) ∧
      Copied m a 28 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s54 := s
  have h54 : Ready e 54 s54 := h
  have b54 : Copied m a 27 s54.mem.read8 := bank
  have cpu54 : e.prog.evalInst (movZ 3 46727) s54 = (put s54 3 (addr (46727))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := register ha h54 (by decide)
    (op:=movZ 3 46727) rfl rfl rfl 3 (by decide) _ cpu54 [] (Event.mk.injEq .. |>.mpr ⟨h54.pc,h54.sp,rfl,rfl⟩)
  have b55 : Copied m a 27 s55.mem.read8 := by rw [m54]; exact b54
  have cpu55 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0x309a 16) s55 = (put s55 3 (addr (815445639))).advancePC := by
    change (put s55 3 ((get s55 3 &&& ~~~((0xffff#64) <<< 16)) |||
      ((0x309a : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x54];rfl
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := register ha h55 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0x309a 16) rfl rfl rfl 3 (by decide) _ cpu55 [] (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  have b56 : Copied m a 27 s56.mem.read8 := by rw [m55]; exact b55
  have cpu56 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0x8e6c 32) s56 = (put s56 3 (addr (156595323057799))).advancePC := by
    change (put s56 3 ((get s56 3 &&& ~~~((0xffff#64) <<< 32)) |||
      ((0x8e6c : BitVec 16).zeroExtend 64 <<< 32))).advancePC = _
    rw [x55];rfl
  obtain ⟨s57,h57,p56,x56,r56,m56⟩ := register ha h56 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0x8e6c 32) rfl rfl rfl 3 (by decide) _ cpu56 [] (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have b57 : Copied m a 27 s57.mem.read8 := by rw [m56]; exact b56
  have cpu57 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0xd43 48) s57 = (put s57 3 (addr (955764141255734919))).advancePC := by
    change (put s57 3 ((get s57 3 &&& ~~~((0xffff#64) <<< 48)) |||
      ((0xd43 : BitVec 16).zeroExtend 64 <<< 48))).advancePC = _
    rw [x56];rfl
  obtain ⟨s58,h58,p57,x57,r57,m57⟩ := register ha h57 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0xd43 48) rfl rfl rfl 3 (by decide) _ cpu57 [] (Event.mk.injEq .. |>.mpr ⟨h57.pc,h57.sp,rfl,rfl⟩)
  have b58 : Copied m a 27 s58.mem.read8 := by rw [m57]; exact b57
  obtain ⟨s59,h59,p58,wr58,r58⟩ := publish ha h58 (by decide)
    (he.wordFits (d:=27*8) (by decide)) (output (a:=a) (j:=27) (by decide)) 3 2 216 rfl
    (by rw [r57 2 (by decide) (by decide),r56 2 (by decide) (by decide),r55 2 (by decide) (by decide),r54 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (216)).symm) (v:=955764141255734919) (by decide) x57
  have b59 := record b58 he (by decide) (by decide) wr58 (by rfl)
  exact ⟨_,
    h59,
    ((((p54.join p55).join p56).join p57).join p58),
    b59,
    (by rw [r58 0, r57 0 (by decide) (by decide), r56 0 (by decide) (by decide), r55 0 (by decide) (by decide), r54 0 (by decide) (by decide), g0]),
    (by rw [r58 2, r57 2 (by decide) (by decide), r56 2 (by decide) (by decide), r55 2 (by decide) (by decide), r54 2 (by decide) (by decide), g2]),
    (by rw [r58 1, r57 1 (by decide) (by decide), r56 1 (by decide) (by decide), r55 1 (by decide) (by decide), r54 1 (by decide) (by decide), g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
