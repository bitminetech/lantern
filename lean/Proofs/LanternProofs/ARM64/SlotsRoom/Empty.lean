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

theorem blockEmpty (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s p left}, (backend e m a).scanning p 0 left s →
    ∃ t, (backend e m a).publishAt t ∧ (backend e m a).segment s t (scanTest .arm64) := by
  intro s p left hs
  let s248 := s
  obtain ⟨h248,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  let s280 := s248.setPC (s248.pc+(32))
  have h280 : Ready e m a 70 s280 := h248.hop (32) (j:=70) rfl
  have p248 := one (t:=s280) ha h248 (by decide) (show (ops e a)[62]! = .cbz .W64 false (r 2) (32) from rfl) rfl rfl
    (by rw [cbz,ite_eq_left (by rw [arg3];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
  have k248 : ∀ d, get s280 d = get s248 d := fun d => getPc s248 d _
  have m248 : s280.mem = s248.mem := memPC s248 _
  exact ⟨s280,⟨h280,
      ((k248 4).trans arg0),
      ((k248 6).trans arg1),
      (congrArg (fun b : Arm64.Memory => b.read8) m248).trans mem⟩,
    p248⟩

end Lantern.ARM64.SlotsRoom
