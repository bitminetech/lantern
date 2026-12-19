import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.ARM64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ProcessSlashings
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

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def rateLog (e : Env) (_a : Args) : List Event := [
    ev e 55,
    ev e 56,
    ev e 57]


theorem runRate (ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (_later : modern a.fork = true)
    (h : Ready e 55 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a))
    (g11 : get s 11 = addr (1000000000))
    (g6 : get s 6 = addr (adjusted a)) :
    ∃ t, Ready e 58 t ∧
      Segment e s t (rateLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 11 = addr (1000000000) ∧
      get t 6 = addr (adjusted a / (stake a / 1000000000)) ∧
      get t 7 = addr (0) := by
  let s55 := s
  have h55 : Ready e 55 s55 := h
  have b55 : s55.mem.read8 = s.mem.read8 := rfl
  have cpu55 : e.prog.evalInst (.dataProc2 .W64 .UDIV (r 4) (r 7) (r 11)) s55 = (put s55 4 (addr (stake a / 1000000000))).advancePC := by
    change (put s55 4 (if get s55 11 == 0#64 then 0#64 else get s55 7 / get s55 11)).advancePC = _
    rw [g7,g11,unitDiv (stakeLt ok) (show 1000000000 < 2^64 by decide) (by decide : (1000000000:Nat) ≠ 0)]
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := register ha h55 (by decide)
    (op:=.dataProc2 .W64 .UDIV (r 4) (r 7) (r 11)) rfl rfl rfl 4 (by decide) _ cpu55 [] (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55]
  have cpu56 : e.prog.evalInst (.dataProc2 .W64 .UDIV (r 6) (r 6) (r 4)) s56 = (put s56 6 (addr (adjusted a / (stake a / 1000000000)))).advancePC := by
    change (put s56 6 (if get s56 4 == 0#64 then 0#64 else get s56 6 / get s56 4)).advancePC = _
    rw [r55 6 (by decide) (by decide),g6,x55,unitDiv (capLt ok) (divUnitLt ok) (divUnitNz a)]
  obtain ⟨s57,h57,p56,x56,r56,m56⟩ := register ha h56 (by decide)
    (op:=.dataProc2 .W64 .UDIV (r 6) (r 6) (r 4)) rfl rfl rfl 6 (by decide) _ cpu56 [] (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  have cpu57 : e.prog.evalInst (movZ 7 0x0) s57 = (put s57 7 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s58,h58,p57,x57,r57,m57⟩ := register ha h57 (by decide)
    (op:=movZ 7 0x0) rfl rfl rfl 7 (by decide) _ cpu57 [] (Event.mk.injEq .. |>.mpr ⟨h57.pc,h57.sp,rfl,rfl⟩)
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57];exact b57
  exact ⟨_,
    h58,
    ((p55.join p56).join p57),
    b58,
    (by rw [r57 0 (by decide) (by decide), r56 0 (by decide) (by decide), r55 0 (by decide) (by decide), g0]),
    (by rw [r57 3 (by decide) (by decide), r56 3 (by decide) (by decide), r55 3 (by decide) (by decide), g3]),
    (by rw [r57 10 (by decide) (by decide), r56 10 (by decide) (by decide), r55 10 (by decide) (by decide), g10]),
    (by rw [r57 11 (by decide) (by decide), r56 11 (by decide) (by decide), r55 11 (by decide) (by decide), g11]),
    (by rw [r57 6 (by decide) (by decide), x56]),
    x57⟩

end Lantern.Proofs.ARM64.ProcessSlashings
