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

theorem blockFinish (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).finish s →
    ∃ t, (backend e m a).succeed t ∧ (backend e m a).segment s t (ticksFinish .arm64) := by
  intro s  hs
  let s772 := s
  obtain ⟨h772,mem⟩ := hs
  let s916 := s772.setPC (s772.pc+(144))
  have h916 : Ready e m a 229 s916 := h772.hop (144) (j:=229) rfl
  have p772 := one (t:=s916) ha h772 (by decide) (show (ops e a)[193]! = .b (144) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h772.pc,h772.sp,rfl,rfl⟩)
  have k772 : ∀ d, get s916 d = get s772 d := fun d => getPc s772 d _
  have m772 : s916.mem = s772.mem := memPC s772 _
  exact ⟨s916,⟨h916,
      (congrArg (fun b : Arm64.Memory => b.read8) m772).trans mem⟩,
    p772⟩

end Lantern.ARM64.BlockRoom
