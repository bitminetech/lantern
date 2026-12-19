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

theorem blockEndOfPart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).atEnd h steps z s →
    ∃ t, (backend e m a).atUsed h steps z t ∧ (backend e m a).segment s t (checkEnd a h z .arm64) := by
  intro s h steps z rs cur hs
  let s96 := s
  obtain ⟨h96,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨s100,h100,p96,v96,k96,m96⟩ := readAt ha he h96 (by decide) 8 5 8 (by decide) rfl
    (cur.tableWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 8) (z.row.following) (cur.loaded.following)
  obtain ⟨s104,h104,p100,v100,k100,m100⟩ := register ha h100 (by decide) (show (ops e a)[25]! = regOp .ADD (r 8) (r 0) (r 8) from rfl) rfl rfl
    8 (by decide) (addr (a.state+z.row.following)) (by rw [addRegStep,((k96 0 (by decide) (by decide)).trans arg0),v96,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  obtain ⟨s108,h108,p104,v104,k104,m104⟩ := readAt ha he h104 (by decide) 8 8 0 (by decide) rfl
    (cur.followingWord he) (by rw [v100];exact BitVec.add_zero _) (z.last) (cur.valid.lastEq)
  exact ⟨s108,⟨h108,
      ((k104 0 (by decide) (by decide)).trans ((k100 0 (by decide) (by decide)).trans ((k96 0 (by decide) (by decide)).trans arg0))),
      ((k104 4 (by decide) (by decide)).trans ((k100 4 (by decide) (by decide)).trans ((k96 4 (by decide) (by decide)).trans arg1))),
      ((k104 5 (by decide) (by decide)).trans ((k100 5 (by decide) (by decide)).trans ((k96 5 (by decide) (by decide)).trans arg2))),
      ((k104 9 (by decide) (by decide)).trans ((k100 9 (by decide) (by decide)).trans ((k96 9 (by decide) (by decide)).trans arg3))),
      ((k104 6 (by decide) (by decide)).trans ((k100 6 (by decide) (by decide)).trans ((k96 6 (by decide) (by decide)).trans arg4))),
      ((k104 1 (by decide) (by decide)).trans ((k100 1 (by decide) (by decide)).trans ((k96 1 (by decide) (by decide)).trans arg5))),
      ((k104 7 (by decide) (by decide)).trans ((k100 7 (by decide) (by decide)).trans ((k96 7 (by decide) (by decide)).trans arg6))),
      v104,
      (congrArg (fun b : Arm64.Memory => b.read8) (m104.trans (m100.trans m96))).trans mem⟩,
    (p96.join (p100.join p104))⟩

end Lantern.ARM64.SlotsRoom
