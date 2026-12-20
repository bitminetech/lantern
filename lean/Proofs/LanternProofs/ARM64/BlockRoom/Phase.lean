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

theorem blockPhase (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).phase s →
    ∃ t, (if a.fork = .phase0 then (backend e m a).attStart t else (backend e m a).previousFlags t) ∧ (backend e m a).segment s t (ticksPhase a .arm64) := by
  intro s hl hs
  let s188 := s
  obtain ⟨h188,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨s192,h192,p188,v188,k188,m188⟩ := readAt ha he h188 (by decide) 4 5 40 (by decide) rfl
    (he.tableWord 40 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 40) (a.field 40) (he.layout 40 (by decide) (by decide))
  by_cases ok : a.fork = .phase0
  · simp only [ite_eq_left ok]
    let s776 := s192.setPC (s192.pc+(584))
    have h776 : Ready e m a 194 s776 := h192.hop (584) (j:=194) rfl
    have p192 := one (t:=s776) ha h192 (by decide) (show (ops e a)[48]! = .cbz .W64 false (r 4) (584) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v188,(zero40 a hl).mpr ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
    have k192 : ∀ d, get s776 d = get s192 d := fun d => getPc s192 d _
    have m192 : s776.mem = s192.mem := memPC s192 _
    exact ⟨s776,⟨h776,
        ((k192 0).trans ((k188 0 (by decide) (by decide)).trans arg0)),
        ((k192 1).trans ((k188 1 (by decide) (by decide)).trans arg1)),
        ((k192 5).trans ((k188 5 (by decide) (by decide)).trans arg2)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m192.trans m188)).trans mem⟩,
      (p188.join p192)⟩
  · simp only [ite_eq_right ok]
    let s196 := s192.advancePC
    have h196 : Ready e m a 49 s196 := h192.inc
    have p192 := one (t:=s196) ha h192 (by decide) (show (ops e a)[48]! = .cbz .W64 false (r 4) (584) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v188];exact notZero (Nat.pos_of_ne_zero (fun eq => ok ((zero40 a hl).mp eq))) (show a.field 40 < cap by rw [← he.layout 40 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _))]) .none (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
    have k192 : ∀ d, get s196 d = get s192 d := fun d => getPc s192 d _
    have m192 : s196.mem = s192.mem := memPC s192 _
    exact ⟨s196,⟨h196,
        ((k192 0).trans ((k188 0 (by decide) (by decide)).trans arg0)),
        ((k192 1).trans ((k188 1 (by decide) (by decide)).trans arg1)),
        ((k192 5).trans ((k188 5 (by decide) (by decide)).trans arg2)),
        ((k192 3).trans ((k188 3 (by decide) (by decide)).trans arg3)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m192.trans m188)).trans mem⟩,
      (p188.join p192)⟩

end Lantern.ARM64.BlockRoom
