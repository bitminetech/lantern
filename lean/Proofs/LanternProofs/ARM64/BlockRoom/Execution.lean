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

theorem blockExecution (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).execution s →
    ∃ t, (if a.execution then (backend e m a).deposits t else (backend e m a).succeed t) ∧ (backend e m a).segment s t (ticksExecution a .arm64) := by
  intro s  hs
  let s336 := s
  obtain ⟨h336,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨s340,h340,p336,v336,k336,m336⟩ := readAt ha he h336 (by decide) 2 5 56 (by decide) rfl
    (he.tableWord 56 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 56) (a.field 56) (he.layout 56 (by decide) (by decide))
  by_cases ok : a.execution
  · simp only [ite_eq_left ok]
    let s344 := s340.advancePC
    have h344 : Ready e m a 86 s344 := h340.inc
    have p340 := one (t:=s344) ha h340 (by decide) (show (ops e a)[85]! = .cbz .W64 false (r 2) (576) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v336];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero56 a).mp eq ok)) (show a.field 56 < cap by rw [← he.layout 56 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _))]) .none (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
    have k340 : ∀ d, get s344 d = get s340 d := fun d => getPc s340 d _
    have m340 : s344.mem = s340.mem := memPC s340 _
    exact ⟨s344,⟨h344,
        ((k340 0).trans ((k336 0 (by decide) (by decide)).trans arg0)),
        ((k340 1).trans ((k336 1 (by decide) (by decide)).trans arg1)),
        ((k340 5).trans ((k336 5 (by decide) (by decide)).trans arg2)),
        ((k340 3).trans ((k336 3 (by decide) (by decide)).trans arg3)),
        ((k340 2).trans v336),
        (congrArg (fun b : Arm64.Memory => b.read8) (m340.trans m336)).trans mem⟩,
      (p336.join p340)⟩
  · simp only [ite_eq_right ok]
    let s916 := s340.setPC (s340.pc+(576))
    have h916 : Ready e m a 229 s916 := h340.hop (576) (j:=229) rfl
    have p340 := one (t:=s916) ha h340 (by decide) (show (ops e a)[85]! = .cbz .W64 false (r 2) (576) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v336,(zero56 a).mpr ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
    have k340 : ∀ d, get s916 d = get s340 d := fun d => getPc s340 d _
    have m340 : s916.mem = s340.mem := memPC s340 _
    exact ⟨s916,⟨h916,
        (congrArg (fun b : Arm64.Memory => b.read8) (m340.trans m336)).trans mem⟩,
      (p336.join p340)⟩

end Lantern.ARM64.BlockRoom
