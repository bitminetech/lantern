import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Delta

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

theorem blockEpochs (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).floorOk s → ∃ t, (backend e m a).crossed t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.epochs a .arm64) := by
  intro s  hs
  let s24 := s
  obtain ⟨h24,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨s28,h28,p24,v24,k24,m24⟩ := readAt ha he h24 (by decide) 1 1 0 (by decide) rfl
    (he.slotWord) (by rw [arg4];exact BitVec.add_zero _) (a.target) (he.targetEq)
  obtain ⟨s32,h32,p28,v28,k28,m28⟩ := readAt ha he h28 (by decide) 2 0 48 (by decide) rfl
    (he.nowWord) (by rw [((k24 0 (by decide) (by decide)).trans arg0)];exact addrPlus _ 48) (a.now) (he.nowEq)
  obtain ⟨s36,h36,p32,v32,k32,m32⟩ := readAt ha he h32 (by decide) 3 5 0 (by decide) rfl
    (show Grant a false a.table from he.shiftWord 0 (by decide)) (by rw [((k28 5 (by decide) (by decide)).trans ((k24 5 (by decide) (by decide)).trans arg2))];exact BitVec.add_zero _) (epochShift a.preset) (he.epochEq)
  obtain ⟨s40,h40,p36,v36,k36,m36⟩ := register ha h36 (by decide) (show (ops e a)[9]! = .dataProc2 .W64 .LSRV (r 6) (r 1) (r 3) from rfl) rfl rfl
    6 (by decide) (addr (a.target/2^(epochShift a.preset))) (by change (put s36 6 (get s36 1 >>> ((get s36 3).toNat % 64))).advancePC = _;rw [((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans v24)),v32,show (addr (epochShift a.preset)).toNat % 64 = epochShift a.preset from by cases a.preset <;> rfl,rightShift _ _ he.targetLt]) .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  obtain ⟨s44,h44,p40,v40,k40,m40⟩ := register ha h40 (by decide) (show (ops e a)[10]! = .dataProc2 .W64 .LSRV (r 7) (r 2) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.now/2^(epochShift a.preset))) (by change (put s40 7 (get s40 2 >>> ((get s40 3).toNat % 64))).advancePC = _;rw [((k36 2 (by decide) (by decide)).trans ((k32 2 (by decide) (by decide)).trans v28)),((k36 3 (by decide) (by decide)).trans v32),show (addr (epochShift a.preset)).toNat % 64 = epochShift a.preset from by cases a.preset <;> rfl,rightShift _ _ he.nowLt]) .none (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have hx : a.target/2^(epochShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.targetLt
  have hy : a.now/2^(epochShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.nowLt
  obtain ⟨s52,h52,p44,v44,k44,m44⟩ := deltaStep ha h44 (by decide) 6 7 (by decide) rfl rfl hx hy ((k40 6 (by decide) (by decide)).trans v36) v40
  rw [← epochSteps he] at v44
  exact ⟨s52,⟨h52,
      ((k44 0 (by decide) (by decide)).trans ((k40 0 (by decide) (by decide)).trans ((k36 0 (by decide) (by decide)).trans ((k32 0 (by decide) (by decide)).trans ((k28 0 (by decide) (by decide)).trans ((k24 0 (by decide) (by decide)).trans arg0)))))),
      ((k44 4 (by decide) (by decide)).trans ((k40 4 (by decide) (by decide)).trans ((k36 4 (by decide) (by decide)).trans ((k32 4 (by decide) (by decide)).trans ((k28 4 (by decide) (by decide)).trans ((k24 4 (by decide) (by decide)).trans arg1)))))),
      ((k44 5 (by decide) (by decide)).trans ((k40 5 (by decide) (by decide)).trans ((k36 5 (by decide) (by decide)).trans ((k32 5 (by decide) (by decide)).trans ((k28 5 (by decide) (by decide)).trans ((k24 5 (by decide) (by decide)).trans arg2)))))),
      ((k44 9 (by decide) (by decide)).trans ((k40 9 (by decide) (by decide)).trans ((k36 9 (by decide) (by decide)).trans ((k32 9 (by decide) (by decide)).trans ((k28 9 (by decide) (by decide)).trans ((k24 9 (by decide) (by decide)).trans arg3)))))),
      v44,
      ((k44 1 (by decide) (by decide)).trans ((k40 1 (by decide) (by decide)).trans ((k36 1 (by decide) (by decide)).trans ((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans v24))))),
      ((k44 2 (by decide) (by decide)).trans ((k40 2 (by decide) (by decide)).trans ((k36 2 (by decide) (by decide)).trans ((k32 2 (by decide) (by decide)).trans v28)))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m44.trans (m40.trans (m36.trans (m32.trans (m28.trans m24)))))).trans mem⟩,
    (p24.join (p28.join (p32.join (p36.join (p40.join p44)))))⟩

end Lantern.ARM64.SlotsRoom
