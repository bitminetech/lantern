import LanternProofs.OnTickCalc
import LanternProofs.OnTick
import LanternProofs.ARM64.OnTick.Basic

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.OnTick Lantern.Proofs.OnTick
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


open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def badLog (e : Env) (a : Args) := [ev e 52, ev e 53 (wr (loc a 0) 8), ev e 54]

theorem runBad (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e 52 s) (bank : Bank m a s.mem.read8 (w))
    (g2 : get s 2 = addr a.verdict) :
    ∃ t, Ready e 55 t ∧
      Segment e s t (badLog e a) ∧
      Bank m a t.mem.read8 (set w 0 4) ∧
      Wrote s.mem.read8 t.mem.read8 a.verdict 8 4 ∧
      get t 0 = addr 0 := by
  let s52 := s
  have h52 : Ready e 52 s52 := h
  have b52 : Bank m a s52.mem.read8 (w) := bank
  have cpu52 : e.prog.evalInst (movZ 3 4) s52 = (put s52 3 (addr 4)).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := register ha h52 (by decide)
    (op:=movZ 3 4) rfl rfl rfl 3 (by decide) _ cpu52 [] (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have b53 : Bank m a s53.mem.read8 (w) := by rw [m52]; exact b52
  obtain ⟨s54,h54,p53,wr53,r53⟩ := publish ha h53 (by decide)
    (fit he (i:=0) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide)) 3 2 0 rfl
    (by rw [r52 2 (by decide) (by decide),g2];exact BitVec.add_zero _) (v:=4) (by decide) x52
  have b54 := b53.put he (i:=0) (by decide) wr53
  have cpu54 : e.prog.evalInst (movZ 0 0) s54 = (put s54 0 (addr 0)).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := register ha h54 (by decide)
    (op:=movZ 0 0) rfl rfl rfl 0 (by decide) _ cpu54 [] (Event.mk.injEq .. |>.mpr ⟨h54.pc,h54.sp,rfl,rfl⟩)
  have b55 : Bank m a s55.mem.read8 (set (w) 0 4) := by rw [m54]; exact b54
  exact ⟨_,
    h55,
    ((p52.join p53).join p54),
    b55,
    by rw [m54];rw [← m52];exact wr53,
    x54⟩

end Lantern.Proofs.ARM64.OnTick
