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

theorem blockInitRows (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).initRows s →
    ∃ t, (backend e m a).initSum t ∧ (backend e m a).segment s t (ticksInitRows a .arm64) := by
  intro s   hs
  let s20 := s
  obtain ⟨h20,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨s24,h24,p20,v20,k20,m20⟩ := readAt ha he h20 (by decide) 3 0 280 (by decide) rfl
    (he.headerWord (by decide) (by decide)) (by rw [arg0];exact addrPlus _ 280) (a.valOffset) (he.vals)
  obtain ⟨s28,h28,p24,v24,k24,m24⟩ := register ha h24 (by decide) (show (ops e a)[6]! = regOp .ADD (r 3) (r 3) (r 0) from rfl) rfl rfl
    3 (by decide) (addr (member a 0)) (by rw [addRegStep,v20,((k20 0 (by decide) (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  obtain ⟨s32,h32,p28,v28,k28,m28⟩ := readAt ha he h28 (by decide) 10 0 288 (by decide) rfl
    (he.headerWord (by decide) (by decide)) (by rw [((k24 0 (by decide) (by decide)).trans ((k20 0 (by decide) (by decide)).trans arg0))];exact addrPlus _ 288) (a.validators) (he.size)
  obtain ⟨s36,h36,p32,v32,k32,m32⟩ := register ha h32 (by decide) (show (ops e a)[8]! = regOp .ADD (r 10) (r 10) (r 10) from rfl) rfl rfl
    10 (by decide) (addr (packed a.validators 0)) (by rw [addRegStep,v28,addrPlus,show a.validators+a.validators = packed a.validators 0 by simp [packed,cap,Nat.mul_two]] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  exact ⟨s36,⟨h36,
      ((k32 1 (by decide) (by decide)).trans ((k28 1 (by decide) (by decide)).trans ((k24 1 (by decide) (by decide)).trans ((k20 1 (by decide) (by decide)).trans arg1)))),
      ((k32 2 (by decide) (by decide)).trans ((k28 2 (by decide) (by decide)).trans ((k24 2 (by decide) (by decide)).trans ((k20 2 (by decide) (by decide)).trans arg2)))),
      ((k32 3 (by decide) (by decide)).trans ((k28 3 (by decide) (by decide)).trans v24)),
      ((k32 8 (by decide) (by decide)).trans ((k28 8 (by decide) (by decide)).trans ((k24 8 (by decide) (by decide)).trans ((k20 8 (by decide) (by decide)).trans arg3)))),
      ((k32 9 (by decide) (by decide)).trans ((k28 9 (by decide) (by decide)).trans ((k24 9 (by decide) (by decide)).trans ((k20 9 (by decide) (by decide)).trans arg4)))),
      v32,
      (congrArg (fun b : Arm64.Memory => b.read8) (m32.trans (m28.trans (m24.trans m20)))).trans mem⟩,
    (p20.join (p24.join (p28.join p32)))⟩

end Lantern.ARM64.AttestationScore
