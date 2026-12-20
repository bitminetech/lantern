import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockSucceed (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).succeed s →
    ∃ t, (backend e m a).done 0 t ∧ (backend e m a).segment s t (ticksSucceed .arm64) ∧ (backend e m a).mem t = m := by
  intro s  hs
  let s916 := s
  obtain ⟨h916,mem⟩ := hs
  obtain ⟨s920,h920,p916,v916,k916,m916⟩ := register ha h916 (by decide) (show (ops e a)[229]! = movZ 0 0x0 from rfl) rfl rfl
    0 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h916.pc,h916.sp,rfl,rfl⟩)
  exact ⟨s920,⟨h920,
      v916⟩,
    p916, (congrArg (fun b : Arm64.Memory => b.read8) m916).trans mem⟩

end Lantern.ARM64.BlockRoom
