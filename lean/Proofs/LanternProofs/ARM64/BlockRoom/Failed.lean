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

theorem blockFailed (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s →
    ∃ t, (backend e m a).done 1 t ∧ (backend e m a).segment s t (ticksFailed .arm64) ∧ (backend e m a).mem t = m := by
  intro s  hs
  let s924 := s
  obtain ⟨h924,mem⟩ := hs
  obtain ⟨s928,h928,p924,v924,k924,m924⟩ := register ha h924 (by decide) (show (ops e a)[231]! = movZ 0 0x1 from rfl) rfl rfl
    0 (by decide) (addr 1) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h924.pc,h924.sp,rfl,rfl⟩)
  exact ⟨s928,⟨h928,
      v924⟩,
    p924, (congrArg (fun b : Arm64.Memory => b.read8) m924).trans mem⟩

end Lantern.ARM64.BlockRoom
