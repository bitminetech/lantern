import LanternProofs.BoostApplies.Backend
import LanternProofs.ARM64.BoostApplies.Frame

namespace Lantern.ARM64.BoostApplies

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BoostApplies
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

theorem blockWeak (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).weak s →
    ∃ t, (backend e m a).btest 0 a.nodes t ∧ (backend e m a).segment s t (ticksWeak a .arm64) := by
  intro s  hs
  let s84 := s
  obtain ⟨h84,arg0,arg1,arg2,mem⟩ := hs
  obtain ⟨s88,h88,p84,v84,k84,m84⟩ := readAt ha he h84 (by decide) 2 1 64 (by decide) rfl
    (he.parentWord (Or.inl rfl)) (by rw [arg1];exact addrPlus _ 64) (slot m a.parent) (rfl)
  obtain ⟨s92,h92,p88,v88,k88,m88⟩ := readAt ha he h88 (by decide) 8 1 72 (by decide) rfl
    (he.parentWord (Or.inr (Or.inl rfl))) (by rw [((k84 1 (by decide) (by decide)).trans arg1)];exact addrPlus _ 72) (proposer m a.parent) (rfl)
  obtain ⟨s96,h96,p92,v92,k92,m92⟩ := readAt ha he h92 (by decide) 9 0 264 (by decide) rfl
    (he.headerWord (by decide) (by decide)) (by rw [((k88 0 (by decide) (by decide)).trans ((k84 0 (by decide) (by decide)).trans arg0))];exact addrPlus _ 264) (Ancestor.start) (he.blocks)
  obtain ⟨s100,h100,p96,v96,k96,m96⟩ := register ha h96 (by decide) (show (ops e a)[24]! = regOp .ADD (r 9) (r 9) (r 0) from rfl) rfl rfl
    9 (by decide) (addr (node a 0)) (by rw [addRegStep,v92,((k92 0 (by decide) (by decide)).trans ((k88 0 (by decide) (by decide)).trans ((k84 0 (by decide) (by decide)).trans arg0))),BitVec.add_comm,addrPlus,show node a 0 = a.store + Ancestor.start by simp [node]] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  obtain ⟨s104,h104,p100,v100,k100,m100⟩ := readAt ha he h100 (by decide) 10 0 272 (by decide) rfl
    (he.headerWord (by decide) (by decide)) (by rw [((k96 0 (by decide) (by decide)).trans ((k92 0 (by decide) (by decide)).trans ((k88 0 (by decide) (by decide)).trans ((k84 0 (by decide) (by decide)).trans arg0))))];exact addrPlus _ 272) (a.nodes) (he.count)
  exact ⟨s104,⟨h104,
      ((k100 1 (by decide) (by decide)).trans ((k96 1 (by decide) (by decide)).trans ((k92 1 (by decide) (by decide)).trans ((k88 1 (by decide) (by decide)).trans ((k84 1 (by decide) (by decide)).trans arg1))))),
      ((k100 2 (by decide) (by decide)).trans ((k96 2 (by decide) (by decide)).trans ((k92 2 (by decide) (by decide)).trans ((k88 2 (by decide) (by decide)).trans v84)))),
      ((k100 3 (by decide) (by decide)).trans ((k96 3 (by decide) (by decide)).trans ((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans arg2))))),
      ((k100 8 (by decide) (by decide)).trans ((k96 8 (by decide) (by decide)).trans ((k92 8 (by decide) (by decide)).trans v88))),
      ((k100 9 (by decide) (by decide)).trans v96),
      v100,
      (congrArg (fun b : Arm64.Memory => b.read8) (m100.trans (m96.trans (m92.trans (m88.trans m84))))).trans mem⟩,
    (p84.join (p88.join (p92.join (p96.join p100))))⟩

end Lantern.ARM64.BoostApplies
