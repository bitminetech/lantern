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

theorem blockPublish (ha : admitted e m a) (he : Entry m a) :
    ∀ {s w}, w < cap → (backend e m a).publish w s →
    ∃ t, (backend e m a).done (.ok w) t ∧ (backend e m a).segment s t (ticksPublish a .arm64) ∧ HoldsU64 ((backend e m a).mem t) a.out w ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s w hw hs
  let s304 := s
  obtain ⟨h304,arg0,arg1,mem⟩ := hs
  obtain ⟨s308,h308,p304,k304,wr⟩ := writeAt ha h304 (by decide) 11 2 0 rfl he.outWord (by rw [arg0];exact BitVec.add_zero _) w hw arg1
  obtain ⟨s312,h312,p308,v308,k308,m308⟩ := register ha h308 (by decide) (show (ops e a)[77]! = movZ 0 0x0 from rfl) rfl rfl
    0 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h308.pc,h308.sp,rfl,rfl⟩)
  exact ⟨s312,⟨h312,
      v308⟩,
    (p304.join p308),
    (by rw [← m308] at wr;exact wr),h312.outside⟩

end Lantern.ARM64.AttestationScore
