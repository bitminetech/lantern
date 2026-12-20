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

theorem blockStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).vtest 0 a.validators (score m a) t ∧ (backend e m a).segment s t (ticksStart a .arm64) := by
  intro s  hs
  let s0 := s
  obtain ⟨h0,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨s4,h4,p0,v0,k0,m0⟩ := readAt ha he h0 (by decide) 8 2 8 (by decide) rfl
    (he.scoreWord (Or.inr rfl)) (by rw [arg2];exact addrPlus _ 8) (score m a) (rfl)
  obtain ⟨s8,h8,p4,v4,k4,m4⟩ := readAt ha he h4 (by decide) 9 0 280 (by decide) rfl
    (he.headerWord (by decide) (by decide)) (by rw [((k0 0 (by decide) (by decide)).trans arg0)];exact addrPlus _ 280) (a.valOffset) (he.vals)
  obtain ⟨s12,h12,p8,v8,k8,m8⟩ := register ha h8 (by decide) (show (ops e a)[2]! = regOp .ADD (r 9) (r 9) (r 0) from rfl) rfl rfl
    9 (by decide) (addr (member a 0)) (by rw [addRegStep,v4,((k4 0 (by decide) (by decide)).trans ((k0 0 (by decide) (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  obtain ⟨s16,h16,p12,v12,k12,m12⟩ := readAt ha he h12 (by decide) 10 0 288 (by decide) rfl
    (he.headerWord (by decide) (by decide)) (by rw [((k8 0 (by decide) (by decide)).trans ((k4 0 (by decide) (by decide)).trans ((k0 0 (by decide) (by decide)).trans arg0)))];exact addrPlus _ 288) (a.validators) (he.size)
  obtain ⟨s20,h20,p16,v16,k16,m16⟩ := register ha h16 (by decide) (show (ops e a)[4]! = movZ 12 0x16 from rfl) rfl rfl
    12 (by decide) (addr 22) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  exact ⟨s20,⟨h20,
      ((k16 0 (by decide) (by decide)).trans ((k12 0 (by decide) (by decide)).trans ((k8 0 (by decide) (by decide)).trans ((k4 0 (by decide) (by decide)).trans ((k0 0 (by decide) (by decide)).trans arg0))))),
      ((k16 1 (by decide) (by decide)).trans ((k12 1 (by decide) (by decide)).trans ((k8 1 (by decide) (by decide)).trans ((k4 1 (by decide) (by decide)).trans ((k0 1 (by decide) (by decide)).trans arg1))))),
      ((k16 2 (by decide) (by decide)).trans ((k12 2 (by decide) (by decide)).trans ((k8 2 (by decide) (by decide)).trans ((k4 2 (by decide) (by decide)).trans ((k0 2 (by decide) (by decide)).trans arg2))))),
      ((k16 3 (by decide) (by decide)).trans ((k12 3 (by decide) (by decide)).trans ((k8 3 (by decide) (by decide)).trans ((k4 3 (by decide) (by decide)).trans ((k0 3 (by decide) (by decide)).trans arg3))))),
      ((k16 8 (by decide) (by decide)).trans ((k12 8 (by decide) (by decide)).trans ((k8 8 (by decide) (by decide)).trans ((k4 8 (by decide) (by decide)).trans v0)))),
      ((k16 9 (by decide) (by decide)).trans ((k12 9 (by decide) (by decide)).trans v8)),
      ((k16 10 (by decide) (by decide)).trans v12),
      v16,
      (congrArg (fun b : Arm64.Memory => b.read8) (m16.trans (m12.trans (m8.trans (m4.trans m0))))).trans mem⟩,
    (p0.join (p4.join (p8.join (p12.join p16))))⟩

end Lantern.ARM64.BoostApplies
