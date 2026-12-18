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


def log9 (e : Env) (a : Args) := [
    ev e 64,
    ev e 65,
    ev e 66,
    ev e 67,
    ev e 68 (wr (a.bid+29*8) 8)]

theorem run9 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 64 s) (bank : Copied m a 29 s.mem.read8)
    (g0 : get s 0 = addr (a.pre))
    (g2 : get s 2 = addr (a.bid))
    (g1 : get s 1 = addr (header a)) :
    ∃ t, Ready e 69 t ∧
      Segment e s t (log9 e a) ∧
      Copied m a 30 t.mem.read8 ∧
      get t 0 = addr (a.pre) ∧
      get t 2 = addr (a.bid) ∧
      get t 1 = addr (header a) := by
  let s64 := s
  have h64 : Ready e 64 s64 := h
  have b64 : Copied m a 29 s64.mem.read8 := bank
  have cpu64 : e.prog.evalInst (movZ 3 64207) s64 = (put s64 3 (addr (64207))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := register ha h64 (by decide)
    (op:=movZ 3 64207) rfl rfl rfl 3 (by decide) _ cpu64 [] (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have b65 : Copied m a 29 s65.mem.read8 := by rw [m64]; exact b64
  have cpu65 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0x811 16) s65 = (put s65 3 (addr (135396047))).advancePC := by
    change (put s65 3 ((get s65 3 &&& ~~~((0xffff#64) <<< 16)) |||
      ((0x811 : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x64];rfl
  obtain ⟨s66,h66,p65,x65,r65,m65⟩ := register ha h65 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0x811 16) rfl rfl rfl 3 (by decide) _ cpu65 [] (Event.mk.injEq .. |>.mpr ⟨h65.pc,h65.sp,rfl,rfl⟩)
  have b66 : Copied m a 29 s66.mem.read8 := by rw [m65]; exact b65
  have cpu66 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0x3cd4 32) s66 = (put s66 3 (addr (66881366129359))).advancePC := by
    change (put s66 3 ((get s66 3 &&& ~~~((0xffff#64) <<< 32)) |||
      ((0x3cd4 : BitVec 16).zeroExtend 64 <<< 32))).advancePC = _
    rw [x65];rfl
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0x3cd4 32) rfl rfl rfl 3 (by decide) _ cpu66 [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  have b67 : Copied m a 29 s67.mem.read8 := by rw [m66]; exact b66
  have cpu67 : e.prog.evalInst (.moveWide .W64 .MOVK (r 3) 0x5d2e 48) s67 = (put s67 3 (addr (6714370975822117583))).advancePC := by
    change (put s67 3 ((get s67 3 &&& ~~~((0xffff#64) <<< 48)) |||
      ((0x5d2e : BitVec 16).zeroExtend 64 <<< 48))).advancePC = _
    rw [x66];rfl
  obtain ⟨s68,h68,p67,x67,r67,m67⟩ := register ha h67 (by decide)
    (op:=.moveWide .W64 .MOVK (r 3) 0x5d2e 48) rfl rfl rfl 3 (by decide) _ cpu67 [] (Event.mk.injEq .. |>.mpr ⟨h67.pc,h67.sp,rfl,rfl⟩)
  have b68 : Copied m a 29 s68.mem.read8 := by rw [m67]; exact b67
  obtain ⟨s69,h69,p68,wr68,r68⟩ := publish ha h68 (by decide)
    (he.wordFits (d:=29*8) (by decide)) (output (a:=a) (j:=29) (by decide)) 3 2 232 rfl
    (by rw [r67 2 (by decide) (by decide),r66 2 (by decide) (by decide),r65 2 (by decide) (by decide),r64 2 (by decide) (by decide),g2];exact (BitVec.ofNat_add _ (232)).symm) (v:=6714370975822117583) (by decide) x67
  have b69 := record b68 he (by decide) (by decide) wr68 (by rfl)
  exact ⟨_,
    h69,
    ((((p64.join p65).join p66).join p67).join p68),
    b69,
    (by rw [r68 0, r67 0 (by decide) (by decide), r66 0 (by decide) (by decide), r65 0 (by decide) (by decide), r64 0 (by decide) (by decide), g0]),
    (by rw [r68 2, r67 2 (by decide) (by decide), r66 2 (by decide) (by decide), r65 2 (by decide) (by decide), r64 2 (by decide) (by decide), g2]),
    (by rw [r68 1, r67 1 (by decide) (by decide), r66 1 (by decide) (by decide), r65 1 (by decide) (by decide), r64 1 (by decide) (by decide), g1])⟩

end Lantern.Proofs.ARM64.UpgradeBid
