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

theorem blockDeny (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).deny s →
    ∃ t, (backend e m a).done .suppress t ∧ (backend e m a).segment s t (ticksDeny a .arm64) ∧ HoldsU64 ((backend e m a).mem t) a.out 0 ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s  hs
  let s180 := s
  obtain ⟨h180,arg0,mem⟩ := hs
  obtain ⟨s184,h184,p180,v180,k180,m180⟩ := register ha h180 (by decide) (show (ops e a)[45]! = movZ 0 0x0 from rfl) rfl rfl
    0 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  obtain ⟨s188,h188,p184,k184,wr⟩ := writeAt ha h184 (by decide) 0 3 0 rfl he.outWord (by rw [((k180 3 (by decide) (by decide)).trans arg0)];exact BitVec.add_zero _) 0 (by decide) v180
  exact ⟨s188,⟨h188,
      ((k184 0).trans v180)⟩,
    (p180.join p184),
    wr,h188.outside⟩

end Lantern.ARM64.BoostApplies
