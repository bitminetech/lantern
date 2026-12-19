import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def invalidLog (e : Env) (a : Args) : List Event := [
    ev e 80,
    ev e 81 (wr (a.out) 8),
    ev e 82]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 80 s)
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 83 t ∧
      Segment e s t (invalidLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (4) ∧
      get t 0 = addr (0) := by
  let s80 := s
  have h80 : Ready e 80 s80 := h
  have b80 : s80.mem.read8 = s.mem.read8 := rfl
  have cpu80 : e.prog.evalInst (movZ 8 0x4) s80 = (put s80 8 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s81,h81,p80,x80,r80,m80⟩ := register ha h80 (by decide)
    (op:=movZ 8 0x4) rfl rfl rfl 8 (by decide) _ cpu80 [] (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have b81 : s81.mem.read8 = s.mem.read8 := by rw [m80]
  obtain ⟨s82,h82,p81,wr81,r81⟩ := publish ha h81 (by decide)
    (outSpan he).fit (outSpan he).wr 8 3 0 rfl
    (by rw [r80 3 (by decide) (by decide),g3];exact BitVec.add_zero _) (v:=4) (by decide) (by rw [ite_eq_right (by decide)];exact x80)
  rw [b81] at wr81
  have b82 := wr81
  have cpu82 : e.prog.evalInst (movZ 0 0x0) s82 = (put s82 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s83,h83,p82,x82,r82,m82⟩ := register ha h82 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu82 [] (Event.mk.injEq .. |>.mpr ⟨h82.pc,h82.sp,rfl,rfl⟩)
  have b83 : Wrote s.mem.read8 s83.mem.read8 (a.out) 8 (4) := by rw [m82];exact b82
  exact ⟨_,
    h83,
    ((p80.join p81).join p82),
    b83,
    x82⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
