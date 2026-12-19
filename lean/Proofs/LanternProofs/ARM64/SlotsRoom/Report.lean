import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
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
    ∀ {s}, (backend e m a).publishAt s →
    ∃ t, (backend e m a).done Status.OK t ∧ Output m a ((backend e m a).mem t) ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.report a .arm64) := by
  intro s hs
  have hp := he.epochsLt
  let s280 := s
  obtain ⟨h280,r2,r4,mem⟩ := hs
  obtain ⟨s284,h284,w280,k280,stored⟩ := writeAt ha h280 (by decide) 6 4 0 rfl
    he.outWord (by rw [show get s280 4 = addr a.out from r2];exact BitVec.add_zero _)
    a.epochs hp (r4)
  obtain ⟨s288,h288,w284,v284,k284,m284⟩ := register ha h284 (by decide) (show (ops e a)[71]! = movZ 0 0 from rfl) rfl rfl
    0 (by decide) (addr 0) (by exact movZStep ..)
    .none (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  have published : HoldsU64 s288.mem.read8 a.out a.epochs := by rw [m284];exact stored
  have out : Output m a s288.mem.read8 := by unfold Output;exact ⟨published,h288.outside⟩
  exact ⟨s288,⟨h288,
    v284⟩,
    out,w280.join w284⟩

theorem blockError (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s →
    ∃ t, (backend e m a).done Status.BUFFER_TOO_SMALL t ∧ (backend e m a).mem t = m ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.fail .arm64) := by
  intro s hs
  let s292 := s
  obtain ⟨h292,mem⟩ := hs
  obtain ⟨s296,h296,w292,v292,k292,m292⟩ := register ha h292 (by decide) (show (ops e a)[73]! = movZ 0 1 from rfl) rfl rfl
    0 (by decide) (addr 1) (by exact movZStep ..)
    .none (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  exact ⟨s296,⟨h296,
    v292⟩,
    (congrArg (fun b : Arm64.Memory => b.read8) m292).trans mem,w292⟩

end Lantern.ARM64.SlotsRoom
