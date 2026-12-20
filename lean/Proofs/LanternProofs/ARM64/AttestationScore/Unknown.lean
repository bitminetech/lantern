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

theorem blockUnknown (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).unknown s →
    ∃ t, (backend e m a).done (.unknown) t ∧ (backend e m a).segment s t (ticksUnknown .arm64) ∧ (backend e m a).mem t = m := by
  intro s   hs
  let s324 := s
  obtain ⟨h324,mem⟩ := hs
  obtain ⟨s328,h328,p324,v324,k324,m324⟩ := register ha h324 (by decide) (show (ops e a)[81]! = movZ 0 0x21 from rfl) rfl rfl
    0 (by decide) (addr 33) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h324.pc,h324.sp,rfl,rfl⟩)
  exact ⟨s328,⟨h328,
      v324⟩,
    p324,
    (congrArg (fun b : Arm64.Memory => b.read8) m324).trans mem⟩

end Lantern.ARM64.AttestationScore
