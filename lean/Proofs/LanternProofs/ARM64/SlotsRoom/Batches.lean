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

theorem blockBatches (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).crossed s → ∃ t, (backend e m a).row 16 a.batches t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.batches a .arm64) := by
  intro s  hs
  let s52 := s
  obtain ⟨h52,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨s56,h56,p52,v52,k52,m52⟩ := readAt ha he h52 (by decide) 3 5 8 (by decide) rfl
    (he.shiftWord 8 (by decide)) (by rw [arg2];exact addrPlus _ 8) (batchShift a.preset) (he.batchEq)
  obtain ⟨s60,h60,p56,v56,k56,m56⟩ := register ha h56 (by decide) (show (ops e a)[14]! = .dataProc2 .W64 .LSRV (r 1) (r 1) (r 3) from rfl) rfl rfl
    1 (by decide) (addr (a.target/2^(batchShift a.preset))) (by change (put s56 1 (get s56 1 >>> ((get s56 3).toNat % 64))).advancePC = _;rw [((k52 1 (by decide) (by decide)).trans arg5),v52,show (addr (batchShift a.preset)).toNat % 64 = batchShift a.preset from by cases a.preset <;> rfl,rightShift _ _ he.targetLt]) .none (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  obtain ⟨s64,h64,p60,v60,k60,m60⟩ := register ha h60 (by decide) (show (ops e a)[15]! = .dataProc2 .W64 .LSRV (r 2) (r 2) (r 3) from rfl) rfl rfl
    2 (by decide) (addr (a.now/2^(batchShift a.preset))) (by change (put s60 2 (get s60 2 >>> ((get s60 3).toNat % 64))).advancePC = _;rw [((k56 2 (by decide) (by decide)).trans ((k52 2 (by decide) (by decide)).trans arg6)),((k56 3 (by decide) (by decide)).trans v52),show (addr (batchShift a.preset)).toNat % 64 = batchShift a.preset from by cases a.preset <;> rfl,rightShift _ _ he.nowLt]) .none (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have hx : a.target/2^(batchShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.targetLt
  have hy : a.now/2^(batchShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.nowLt
  obtain ⟨s72,h72,p64,v64,k64,m64⟩ := deltaStep ha h64 (by decide) 1 2 (by decide) rfl rfl hx hy ((k60 1 (by decide) (by decide)).trans v56) v60
  rw [← batchSteps a] at v64
  obtain ⟨s76,h76,p72,v72,k72,m72⟩ := register ha h72 (by decide) (show (ops e a)[18]! = immOp .ADD 5 5 0x10 from rfl) rfl rfl
    5 (by decide) (addr (a.table+16)) (by rw [addImm,((k64 5 (by decide) (by decide)).trans ((k60 5 (by decide) (by decide)).trans ((k56 5 (by decide) (by decide)).trans ((k52 5 (by decide) (by decide)).trans arg2))))];exact congrArg (fun x => (put s72 5 x).advancePC) (addrPlus _ 16)) .none (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  exact ⟨s76,⟨h76,
      ((k72 0 (by decide) (by decide)).trans ((k64 0 (by decide) (by decide)).trans ((k60 0 (by decide) (by decide)).trans ((k56 0 (by decide) (by decide)).trans ((k52 0 (by decide) (by decide)).trans arg0))))),
      ((k72 4 (by decide) (by decide)).trans ((k64 4 (by decide) (by decide)).trans ((k60 4 (by decide) (by decide)).trans ((k56 4 (by decide) (by decide)).trans ((k52 4 (by decide) (by decide)).trans arg1))))),
      v72,
      ((k72 9 (by decide) (by decide)).trans ((k64 9 (by decide) (by decide)).trans ((k60 9 (by decide) (by decide)).trans ((k56 9 (by decide) (by decide)).trans ((k52 9 (by decide) (by decide)).trans arg3))))),
      ((k72 6 (by decide) (by decide)).trans ((k64 6 (by decide) (by decide)).trans ((k60 6 (by decide) (by decide)).trans ((k56 6 (by decide) (by decide)).trans ((k52 6 (by decide) (by decide)).trans arg4))))),
      ((k72 1 (by decide) (by decide)).trans v64),
      (congrArg (fun b : Arm64.Memory => b.read8) (m72.trans (m64.trans (m60.trans (m56.trans m52))))).trans mem⟩,
    (p52.join (p56.join (p60.join (p64.join p72))))⟩

end Lantern.ARM64.SlotsRoom
