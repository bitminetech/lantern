import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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

def failLog (e : Env) (_a : Args) : List Event := [
    ev e 92]


theorem runFail (ha : admitted e m a)
    (h : Ready e 92 s) (orig : s.mem.read8 = m) :
    ∃ t, Ready e 93 t ∧
      Segment e s t (failLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (1) := by
  let s92 := s
  have h92 : Ready e 92 s92 := h
  have b92 : s92.mem.read8 = m := orig
  have cpu92 : e.prog.evalInst (movZ 0 0x1) s92 = (put s92 0 (addr (1))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s93,h93,p92,x92,r92,m92⟩ := register ha h92 (by decide)
    (op:=movZ 0 0x1) rfl rfl rfl 0 (by decide) _ cpu92 [] (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have b93 : s93.mem.read8 = m := by rw [m92];exact b92
  exact ⟨_,
    h93,
    p92,
    b93,
    x92⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
