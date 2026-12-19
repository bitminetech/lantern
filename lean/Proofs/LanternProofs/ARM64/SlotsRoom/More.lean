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

theorem blockMore (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → (backend e m a).scanning p (n::ns).length left s →
    ∃ t, (backend e m a).probe p (n::ns).length left t ∧ (backend e m a).segment s t (scanTest .arm64) := by
  intro s p n ns left w hs
  let s248 := s
  obtain ⟨h248,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  let s252 := s248.advancePC
  have h252 : Ready e m a 63 s252 := h248.inc
  have p248 := one (t:=s252) ha h248 (by decide) (show (ops e a)[62]! = .cbz .W64 false (r 2) (32) from rfl) rfl rfl
    (by rw [cbz,ite_eq_right (by rw [arg3];exact notZero (by simp) (w.len he))]) .none (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
  have k248 : ∀ d, get s252 d = get s248 d := fun d => getPc s248 d _
  have m248 : s252.mem = s248.mem := memPC s248 _
  exact ⟨s252,⟨h252,
      ((k248 4).trans arg0),
      ((k248 6).trans arg1),
      ((k248 1).trans arg2),
      ((k248 2).trans arg3),
      ((k248 9).trans arg4),
      (congrArg (fun b : Arm64.Memory => b.read8) m248).trans mem⟩,
    p248⟩

end Lantern.ARM64.SlotsRoom
