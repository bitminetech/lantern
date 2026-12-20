import LanternProofs.AttestationScore.Backend
import LanternProofs.ARM64.AttestationScore.Frame

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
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
    ∃ t, (backend e m a).done (.overflow) t ∧ (backend e m a).segment s t (ticksOverflow .arm64) ∧ (backend e m a).mem t = m := by
  intro s   hs
  let s316 := s
  obtain ⟨h316,mem⟩ := hs
  obtain ⟨s320,h320,p316,v316,k316,m316⟩ := register ha h316 (by decide) (show (ops e a)[79]! = movZ 0 0x4 from rfl) rfl rfl
    0 (by decide) (addr 4) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h316.pc,h316.sp,rfl,rfl⟩)
  exact ⟨s320,⟨h320,
      v316⟩,
    p316,
    (congrArg (fun b : Arm64.Memory => b.read8) m316).trans mem⟩

end Lantern.ARM64.AttestationScore
