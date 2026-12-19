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

theorem blockField (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).row h steps s →
    ∃ t, (backend e m a).atLimit h steps z t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.fetch a h .arm64) := by
  intro s h steps z rs cur hs
  let s76 := s
  obtain ⟨h76,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s80,h80,p76,v76,k76,m76⟩ := readAt ha he h76 (by decide) 7 5 0 (by decide) rfl
    (cur.firstWord he) (by rw [arg2];exact BitVec.add_zero _) (z.row.field) (cur.loaded.field)
  let s84 := s80.advancePC
  have h84 : Ready e m a 21 s84 := h80.inc
  have p80 := one (t:=s84) ha h80 (by decide) (show (ops e a)[20]! = .cbz .W64 false (r 7) (84) from rfl) rfl rfl
    (by rw [cbz,ite_eq_right (by rw [v76];exact notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m _))]) .none (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
  have k80 : ∀ d, get s84 d = get s80 d := fun d => getPc s80 d _
  have m80 : s84.mem = s80.mem := memPC s80 _
  exact ⟨s84,⟨h84,
      ((k80 0).trans ((k76 0 (by decide) (by decide)).trans arg0)),
      ((k80 4).trans ((k76 4 (by decide) (by decide)).trans arg1)),
      ((k80 5).trans ((k76 5 (by decide) (by decide)).trans arg2)),
      ((k80 9).trans ((k76 9 (by decide) (by decide)).trans arg3)),
      ((k80 6).trans ((k76 6 (by decide) (by decide)).trans arg4)),
      ((k80 1).trans ((k76 1 (by decide) (by decide)).trans arg5)),
      ((k80 7).trans v76),
      (congrArg (fun b : Arm64.Memory => b.read8) (m80.trans m76)).trans mem⟩,
    (p76.join p80)⟩

end Lantern.ARM64.SlotsRoom
