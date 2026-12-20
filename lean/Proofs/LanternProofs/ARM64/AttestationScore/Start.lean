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

theorem blockStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).initRows t ∧ (backend e m a).segment s t (ticksStart a .arm64) := by
  intro s   hs
  let s0 := s
  obtain ⟨h0,arg0,arg1,arg2,mem⟩ := hs
  obtain ⟨s4,h4,p0,v0,k0,m0⟩ := readAt ha he h0 (by decide) 8 0 264 (by decide) rfl
    (he.headerWord (by decide) (by decide)) (by rw [arg0];exact addrPlus _ 264) (Ancestor.start) (he.blocks)
  obtain ⟨s8,h8,p4,v4,k4,m4⟩ := register ha h4 (by decide) (show (ops e a)[1]! = regOp .ADD (r 8) (r 8) (r 0) from rfl) rfl rfl
    8 (by decide) (addr (base a)) (by rw [addRegStep,v0,((k0 0 (by decide) (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  obtain ⟨s12,h12,p8,v8,k8,m8⟩ := readAt ha he h8 (by decide) 9 1 0 (by decide) rfl
    (he.queryWord (i:=0) (by simp)) (by rw [((k4 1 (by decide) (by decide)).trans ((k0 1 (by decide) (by decide)).trans arg1))];exact BitVec.add_zero _) (offset a a.target) (he.requested)
  obtain ⟨s16,h16,p12,v12,k12,m12⟩ := register ha h12 (by decide) (show (ops e a)[3]! = regOp .ADD (r 9) (r 9) (r 8) from rfl) rfl rfl
    9 (by decide) (addr (node a a.target)) (by rw [addRegStep,v8,((k8 8 (by decide) (by decide)).trans v4),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  obtain ⟨s20,h20,p16,v16,k16,m16⟩ := readAt ha he h16 (by decide) 9 9 64 (by decide) rfl
    (he.nodeWord he.live (by simp)) (by rw [v12];exact addrPlus _ 64) (targetSlot m a) (rfl)
  exact ⟨s20,⟨h20,
      ((k16 0 (by decide) (by decide)).trans ((k12 0 (by decide) (by decide)).trans ((k8 0 (by decide) (by decide)).trans ((k4 0 (by decide) (by decide)).trans ((k0 0 (by decide) (by decide)).trans arg0))))),
      ((k16 1 (by decide) (by decide)).trans ((k12 1 (by decide) (by decide)).trans ((k8 1 (by decide) (by decide)).trans ((k4 1 (by decide) (by decide)).trans ((k0 1 (by decide) (by decide)).trans arg1))))),
      ((k16 2 (by decide) (by decide)).trans ((k12 2 (by decide) (by decide)).trans ((k8 2 (by decide) (by decide)).trans ((k4 2 (by decide) (by decide)).trans ((k0 2 (by decide) (by decide)).trans arg2))))),
      ((k16 8 (by decide) (by decide)).trans ((k12 8 (by decide) (by decide)).trans ((k8 8 (by decide) (by decide)).trans v4))),
      v16,
      (congrArg (fun b : Arm64.Memory => b.read8) (m16.trans (m12.trans (m8.trans (m4.trans m0))))).trans mem⟩,
    (p0.join (p4.join (p8.join (p12.join p16))))⟩

end Lantern.ARM64.AttestationScore
