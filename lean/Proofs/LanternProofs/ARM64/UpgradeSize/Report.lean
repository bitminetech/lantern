import LanternProofs.ARM64.UpgradeSize.Tail

namespace Lantern.ARM64.UpgradeSize

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {s pos}, pos < cap → (backend e m a).publishAt pos s →
    ∃ t, (backend e m a).done Status.OK t ∧ Output m a pos ((backend e m a).mem t) ∧ (backend e m a).segment s t (success .arm64 a) := by
  intro s pos hp hs
  let s168 := s
  obtain ⟨h168,r2,r4,mem⟩ := hs
  obtain ⟨s172,h172,w168,k168,stored⟩ := writeAt ha h168 (by decide) 4 2 0 rfl
    he.sizeWord (by rw [show get s168 2 = addr a.size from r2];exact BitVec.add_zero _)
    pos hp (r4)
  obtain ⟨s176,h176,w172,v172,k172,m172⟩ := register ha h172 (by decide) (show (ops e a)[69]! = movZ 0 0 from rfl) rfl rfl
    0 (by decide) (addr 0) (by exact movZStep ..)
    .none (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have published : HoldsU64 s176.mem.read8 a.size pos := by rw [m172];exact stored
  have out : Output m a pos s176.mem.read8 := by rw [Output,ite_eq_left hp];exact ⟨published,h176.outside⟩
  exact ⟨s176,⟨h176,
    v172⟩,
    out,w168.join w172⟩

theorem blockError (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s → ∃ t, (backend e m a).done Status.INVALID_OVERFLOW t ∧ (backend e m a).mem t = m ∧ (backend e m a).segment s t (overflow .arm64) := by
  intro s hs
  let s180 := s
  obtain ⟨h180,mem⟩ := hs
  obtain ⟨s184,h184,w180,v180,k180,m180⟩ := register ha h180 (by decide) (show (ops e a)[71]! = movZ 0 4 from rfl) rfl rfl
    0 (by decide) (addr 4) (by exact movZStep ..)
    .none (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  exact ⟨s184,⟨h184,
    v180⟩,
    (congrArg (fun b : Arm64.Memory => b.read8) m180).trans mem,w180⟩

end Lantern.ARM64.UpgradeSize
