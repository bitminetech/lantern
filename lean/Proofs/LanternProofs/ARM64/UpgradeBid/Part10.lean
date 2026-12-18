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


def log10 (e : Env) (a : Args) := [
    ev e 69,
    ev e 70,
    ev e 71,
    ev e 72,
    ev e 73 (wr (a.bid+30*8) 8),
    ev e 74]

theorem run10 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 69 s) (bank : Copied m a 30 s.mem.read8)
    (g2 : get s 2 = addr (a.bid)) :
    ∃ t, Ready e 75 t ∧
      Segment e s t (log10 e a) ∧
      Copied m a 31 t.mem.read8 ∧
      get t 0 = addr (0) := by
  let s69 := s
  have h69 : Ready e 69 s69 := h
  have b69 : Copied m a 30 s69.mem.read8 := bank
  have cpu69 : e.prog.evalInst (movZ 3 14583) s69 = (put s69 3 (addr (14583))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s70,h70,p69,x69,r69,m69⟩ := register ha h69 (by decide)
    (op:=movZ 3 14583) rfl rfl rfl 3 (by decide) _ cpu69 [] (Event.mk.injEq .. |>.mpr ⟨h69.pc,h69.sp,rfl,rfl⟩)
  have b70 : Copied m a 30 s70.mem.read8 := by rw [m69]; exact b69
  have cpu70 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0x5680 16) s70 = (put s70 3 (addr (1451243767))).advancePC := by
    change (put s70 3 ((get s70 3 &&& ~~~((0xffff#64) <<< 16)) |||
      ((0x5680 : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x69];rfl
  obtain ⟨s71,h71,p70,x70,r70,m70⟩ := register ha h70 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0x5680 16) rfl rfl rfl 3 (by decide) _ cpu70 [] (Event.mk.injEq .. |>.mpr ⟨h70.pc,h70.sp,rfl,rfl⟩)
  have b71 : Copied m a 30 s71.mem.read8 := by rw [m70]; exact b70
  have cpu71 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0xa7fe 32) s71 = (put s71 3 (addr (184710814775543))).advancePC := by
    change (put s71 3 ((get s71 3 &&& ~~~((0xffff#64) <<< 32)) |||
      ((0xa7fe : BitVec 16).zeroExtend 64 <<< 32))).advancePC = _
    rw [x70];rfl
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := register ha h71 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0xa7fe 32) rfl rfl rfl 3 (by decide) _ cpu71 [] (Event.mk.injEq .. |>.mpr ⟨h71.pc,h71.sp,rfl,rfl⟩)
  have b72 : Copied m a 30 s72.mem.read8 := by rw [m71]; exact b71
  have cpu72 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0x23a4 48) s72 = (put s72 3 (addr (2568362398322800887))).advancePC := by
    change (put s72 3 ((get s72 3 &&& ~~~((0xffff#64) <<< 48)) |||
      ((0x23a4 : BitVec 16).zeroExtend 64 <<< 48))).advancePC = _
    rw [x71];rfl
  obtain ⟨s73,h73,p72,x72,r72,m72⟩ := register ha h72 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0x23a4 48) rfl rfl rfl 3 (by decide) _ cpu72 [] (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have b73 : Copied m a 30 s73.mem.read8 := by rw [m72]; exact b72
  obtain ⟨s74,h74,p73,wr73,r73⟩ := publish ha h73 (by decide)
    (he.wordFits (d:=30*8) (by decide)) (output (a:=a) (j:=30) (by decide)) 3 2 240 rfl
    (by rw [r72 2 (by decide) (by decide),r71 2 (by decide) (by decide),r70 2 (by decide) (by decide),r69 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (240)).symm) (v:=2568362398322800887) (by decide) x72
  have b74 := record b73 he (by decide) (by decide) wr73 (by rfl)
  have cpu74 : e.prog.evalInst (movZ 0 0) s74 = (put s74 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s75,h75,p74,x74,r74,m74⟩ := register ha h74 (by decide)
    (op:=movZ 0 0) rfl rfl rfl 0 (by decide) _ cpu74 [] (Event.mk.injEq .. |>.mpr ⟨h74.pc,h74.sp,rfl,rfl⟩)
  have b75 : Copied m a 31 s75.mem.read8 := by rw [m74]; exact b74
  exact ⟨_,
    h75,
    (((((p69.join p70).join p71).join p72).join p73).join p74),
    b75,
    x74⟩

end Lantern.Proofs.ARM64.UpgradeBid
