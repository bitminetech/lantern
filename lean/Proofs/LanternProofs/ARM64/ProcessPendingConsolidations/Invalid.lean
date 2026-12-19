import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.ARM64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.ARM64.ProcessPendingConsolidations

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.ProcessPendingConsolidations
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

variable {xs : Array UInt64}
variable {j : Nat}
def invalidLog (e : Env) (a : Args) : List Event := [
    ev e 66,
    ev e 67 (wr (a.out) 8),
    ev e 68]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 66 s)
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 69 t ∧
      Segment e s t (invalidLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (4) ∧
      get t 0 = addr (0) := by
  let s66 := s
  have h66 : Ready e 66 s66 := h
  have b66 : s66.mem.read8 = s.mem.read8 := rfl
  have cpu66 : e.prog.evalInst (movZ 8 0x4) s66 = (put s66 8 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op:=movZ 8 0x4) rfl rfl rfl 8 (by decide) _ cpu66 [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  have b67 : s67.mem.read8 = s.mem.read8 := by rw [m66]
  obtain ⟨s68,h68,p67,wr67,r67⟩ := publish ha h67 (by decide)
    (outSpan he).fit (outSpan he).wr 8 3 0 rfl
    (by rw [r66 3 (by decide) (by decide),g3];exact BitVec.add_zero _) (v:=4) (by decide) (by rw [ite_eq_right (by decide)];exact x66)
  rw [b67] at wr67
  have b68 := wr67
  have cpu68 : e.prog.evalInst (movZ 0 0x0) s68 = (put s68 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s69,h69,p68,x68,r68,m68⟩ := register ha h68 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu68 [] (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have b69 : Wrote s.mem.read8 s69.mem.read8 (a.out) 8 (4) := by rw [m68];exact b68
  exact ⟨_,
    h69,
    ((p66.join p67).join p68),
    b69,
    x68⟩

end Lantern.Proofs.ARM64.ProcessPendingConsolidations
