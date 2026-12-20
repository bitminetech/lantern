import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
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

theorem blockBuilders (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).builders s →
    ∃ t, (if a.fork = .gloas then (backend e m a).builderRows t else (backend e m a).succeed t) ∧ (backend e m a).segment s t (ticksBuilders a .arm64) := by
  intro s  hs
  let s548 := s
  obtain ⟨h548,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨s552,h552,p548,v548,k548,m548⟩ := readAt ha he h548 (by decide) 4 5 88 (by decide) rfl
    (he.tableWord 88 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 88) (a.field 88) (he.layout 88 (by decide) (by decide))
  by_cases ok : a.fork = .gloas
  · simp only [ite_eq_left ok]
    let s556 := s552.advancePC
    have h556 : Ready e m a 139 s556 := h552.inc
    have p552 := one (t:=s556) ha h552 (by decide) (show (ops e a)[138]! = .cbz .W64 false (r 4) (364) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v548];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero88 a).mp eq ok)) (show a.field 88 < cap by rw [← he.layout 88 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _))]) .none (Event.mk.injEq .. |>.mpr ⟨h552.pc,h552.sp,rfl,rfl⟩)
    have k552 : ∀ d, get s556 d = get s552 d := fun d => getPc s552 d _
    have m552 : s556.mem = s552.mem := memPC s552 _
    exact ⟨s556,⟨h556,
        ((k552 0).trans ((k548 0 (by decide) (by decide)).trans arg0)),
        ((k552 1).trans ((k548 1 (by decide) (by decide)).trans arg1)),
        ((k552 5).trans ((k548 5 (by decide) (by decide)).trans arg2)),
        ((k552 2).trans ((k548 2 (by decide) (by decide)).trans arg3)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m552.trans m548)).trans mem⟩,
      (p548.join p552)⟩
  · simp only [ite_eq_right ok]
    let s916 := s552.setPC (s552.pc+(364))
    have h916 : Ready e m a 229 s916 := h552.hop (364) (j:=229) rfl
    have p552 := one (t:=s916) ha h552 (by decide) (show (ops e a)[138]! = .cbz .W64 false (r 4) (364) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v548,(zero88 a).mpr ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h552.pc,h552.sp,rfl,rfl⟩)
    have k552 : ∀ d, get s916 d = get s552 d := fun d => getPc s552 d _
    have m552 : s916.mem = s552.mem := memPC s552 _
    exact ⟨s916,⟨h916,
        (congrArg (fun b : Arm64.Memory => b.read8) (m552.trans m548)).trans mem⟩,
      (p548.join p552)⟩

end Lantern.ARM64.BlockRoom
