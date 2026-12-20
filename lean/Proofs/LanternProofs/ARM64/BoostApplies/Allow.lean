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

theorem blockAllow (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).allow s →
    ∃ t, (backend e m a).done .applyBoost t ∧ (backend e m a).segment s t (ticksAllow a .arm64) ∧ HoldsU64 ((backend e m a).mem t) a.out 1 ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s  hs
  let s164 := s
  obtain ⟨h164,arg0,mem⟩ := hs
  obtain ⟨s168,h168,p164,v164,k164,m164⟩ := register ha h164 (by decide) (show (ops e a)[41]! = movZ 11 0x1 from rfl) rfl rfl
    11 (by decide) (addr 1) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  obtain ⟨s172,h172,p168,k168,wr⟩ := writeAt ha h168 (by decide) 11 3 0 rfl he.outWord (by rw [((k164 3 (by decide) (by decide)).trans arg0)];exact BitVec.add_zero _) 1 (by decide) v164
  obtain ⟨s176,h176,p172,v172,k172,m172⟩ := register ha h172 (by decide) (show (ops e a)[43]! = movZ 0 0x0 from rfl) rfl rfl
    0 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  exact ⟨s176,⟨h176,
      v172⟩,
    (p164.join (p168.join p172)),
    (by rw [← m172] at wr;exact wr),h176.outside⟩

end Lantern.ARM64.BoostApplies
