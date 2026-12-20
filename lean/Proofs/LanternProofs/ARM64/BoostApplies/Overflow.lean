import LanternProofs.BoostApplies.Backend
import LanternProofs.ARM64.BoostApplies.Frame

namespace Lantern.ARM64.BoostApplies

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BoostApplies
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

theorem blockOverflow (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).overflow s →
    ∃ t, (backend e m a).done .overflow t ∧ (backend e m a).segment s t (ticksOverflow .arm64) ∧ (backend e m a).mem t = m := by
  intro s  hs
  let s192 := s
  obtain ⟨h192,mem⟩ := hs
  obtain ⟨s196,h196,p192,v192,k192,m192⟩ := register ha h192 (by decide) (show (ops e a)[48]! = movZ 0 0x4 from rfl) rfl rfl
    0 (by decide) (addr 4) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  exact ⟨s196,⟨h196,
      v192⟩,
    p192,
    (congrArg (fun b : Arm64.Memory => b.read8) m192).trans mem⟩

end Lantern.ARM64.BoostApplies
