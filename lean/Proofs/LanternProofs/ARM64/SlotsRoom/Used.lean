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

theorem blockUsed (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).atUsed h steps z s →
    ∃ t, (backend e m a).atNeed h steps z t ∧ (backend e m a).segment s t (checkUsed a h z .arm64) := by
  intro s h steps z rs cur hs
  let s108 := s
  obtain ⟨h108,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  have room := cur.valid.room
  obtain ⟨s112,h112,p108,v108,k108,m108⟩ := register ha h108 (by decide) (show (ops e a)[27]! = regOp .ADD (r 7) (r 0) (r 7) from rfl) rfl rfl
    7 (by decide) (addr (a.state+z.row.field)) (by rw [addRegStep,arg0,arg6,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h108.pc,h108.sp,rfl,rfl⟩)
  obtain ⟨s116,h116,p112,v112,k112,m112⟩ := readAt ha he h112 (by decide) 10 7 0 (by decide) rfl
    (cur.offsetWord he) (by rw [v108];exact BitVec.add_zero _) (z.first) (cur.valid.firstEq)
  obtain ⟨s120,h120,p116,v116,k116,m116⟩ := register ha h116 (by decide) (show (ops e a)[29]! = regOp .SUB (r 8) (r 8) (r 10) from rfl) rfl rfl
    8 (by decide) (addr (z.last-z.first)) (by rw [subRegStep,((k112 8 (by decide) (by decide)).trans ((k108 8 (by decide) (by decide)).trans arg7)),v112,addrMinus (show z.first ≤ z.last by omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  obtain ⟨s124,h124,p120,v120,k120,m120⟩ := readAt ha he h120 (by decide) 10 7 8 (by decide) rfl
    (cur.countWord he) (by rw [((k116 7 (by decide) (by decide)).trans ((k112 7 (by decide) (by decide)).trans v108))];exact addrPlus _ 8) (z.count) (cur.valid.countEq)
  obtain ⟨s128,h128,p124,v124,k124,m124⟩ := readAt ha he h124 (by decide) 11 5 16 (by decide) rfl
    (cur.tableWord he (by decide) (by decide)) (by rw [((k120 5 (by decide) (by decide)).trans ((k116 5 (by decide) (by decide)).trans ((k112 5 (by decide) (by decide)).trans ((k108 5 (by decide) (by decide)).trans arg2))))];exact addrPlus _ 16) (z.row.stride) (cur.loaded.stride)
  obtain ⟨s132,h132,p128,v128,k128,m128⟩ := register ha h128 (by decide) (show (ops e a)[32]! = .dataProc3 .W64 .MADD (r 10) (r 10) (r 11) .xzr from rfl) rfl rfl
    10 (by decide) (addr (z.used)) (by rw [product,((k124 10 (by decide) (by decide)).trans v120),v124,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  obtain ⟨s136,h136,p132,v132,k132,m132⟩ := register ha h132 (by decide) (show (ops e a)[33]! = regOp .SUB (r 8) (r 8) (r 10) from rfl) rfl rfl
    8 (by decide) (addr (z.free)) (by rw [subRegStep,((k128 8 (by decide) (by decide)).trans ((k124 8 (by decide) (by decide)).trans ((k120 8 (by decide) (by decide)).trans v116))),v128,addrMinus (show z.used ≤ z.last-z.first by omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  exact ⟨s136,⟨h136,
      ((k132 0 (by decide) (by decide)).trans ((k128 0 (by decide) (by decide)).trans ((k124 0 (by decide) (by decide)).trans ((k120 0 (by decide) (by decide)).trans ((k116 0 (by decide) (by decide)).trans ((k112 0 (by decide) (by decide)).trans ((k108 0 (by decide) (by decide)).trans arg0))))))),
      ((k132 4 (by decide) (by decide)).trans ((k128 4 (by decide) (by decide)).trans ((k124 4 (by decide) (by decide)).trans ((k120 4 (by decide) (by decide)).trans ((k116 4 (by decide) (by decide)).trans ((k112 4 (by decide) (by decide)).trans ((k108 4 (by decide) (by decide)).trans arg1))))))),
      ((k132 5 (by decide) (by decide)).trans ((k128 5 (by decide) (by decide)).trans ((k124 5 (by decide) (by decide)).trans ((k120 5 (by decide) (by decide)).trans ((k116 5 (by decide) (by decide)).trans ((k112 5 (by decide) (by decide)).trans ((k108 5 (by decide) (by decide)).trans arg2))))))),
      ((k132 9 (by decide) (by decide)).trans ((k128 9 (by decide) (by decide)).trans ((k124 9 (by decide) (by decide)).trans ((k120 9 (by decide) (by decide)).trans ((k116 9 (by decide) (by decide)).trans ((k112 9 (by decide) (by decide)).trans ((k108 9 (by decide) (by decide)).trans arg3))))))),
      ((k132 6 (by decide) (by decide)).trans ((k128 6 (by decide) (by decide)).trans ((k124 6 (by decide) (by decide)).trans ((k120 6 (by decide) (by decide)).trans ((k116 6 (by decide) (by decide)).trans ((k112 6 (by decide) (by decide)).trans ((k108 6 (by decide) (by decide)).trans arg4))))))),
      ((k132 1 (by decide) (by decide)).trans ((k128 1 (by decide) (by decide)).trans ((k124 1 (by decide) (by decide)).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans ((k112 1 (by decide) (by decide)).trans ((k108 1 (by decide) (by decide)).trans arg5))))))),
      v132,
      (congrArg (fun b : Arm64.Memory => b.read8) (m132.trans (m128.trans (m124.trans (m120.trans (m116.trans (m112.trans m108))))))).trans mem⟩,
    (p108.join (p112.join (p116.join (p120.join (p124.join (p128.join p132))))))⟩

end Lantern.ARM64.SlotsRoom
