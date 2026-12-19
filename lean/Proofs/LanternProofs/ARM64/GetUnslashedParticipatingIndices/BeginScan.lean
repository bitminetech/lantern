import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def beginscanLog (e : Env) (_a : Args) : List Event := [
    ev e 34,
    ev e 35]


theorem runBeginScan (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 34 s)
    (g0 : get s 0 = addr (source a 0))
    (g1 : get s 1 = addr (atFlag a 0))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators)) :
    ∃ t, Ready e 36 t ∧
      Segment e s t (beginscanLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a 0) ∧
      get t 1 = addr (atFlag a 0) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (0) ∧
      get t 7 = addr (0) := by
  let s34 := s
  have h34 : Ready e 34 s34 := h
  have b34 : s34.mem.read8 = s.mem.read8 := rfl
  have cpu34 : e.prog.evalInst (movZ 6 0x0) s34 = (put s34 6 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := register ha h34 (by decide)
    (op:=movZ 6 0x0) rfl rfl rfl 6 (by decide) _ cpu34 [] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34]
  have cpu35 : e.prog.evalInst (movZ 7 0x0) s35 = (put s35 7 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := register ha h35 (by decide)
    (op:=movZ 7 0x0) rfl rfl rfl 7 (by decide) _ cpu35 [] (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35
  exact ⟨_,
    h36,
    (p34.join p35),
    b36,
    (by rw [r35 0 (by decide) (by decide), r34 0 (by decide) (by decide), g0]),
    (by rw [r35 1 (by decide) (by decide), r34 1 (by decide) (by decide), g1]),
    (by rw [r35 2 (by decide) (by decide), r34 2 (by decide) (by decide), g2]),
    (by rw [r35 3 (by decide) (by decide), r34 3 (by decide) (by decide), g3]),
    (by rw [r35 4 (by decide) (by decide), r34 4 (by decide) (by decide), g4]),
    (by rw [r35 5 (by decide) (by decide), r34 5 (by decide) (by decide), g5]),
    (by rw [r35 6 (by decide) (by decide), x34]),
    x35⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
