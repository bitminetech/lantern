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

theorem blockOldTest (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s n p left}, n < cap → (backend e m a).oldTest p n left s →
    ∃ t, (if n = 0 then (backend e m a).oldEnough left t else (backend e m a).oldItem p (n-1) left t) ∧ (backend e m a).segment s t (ticksOldTest .arm64) := by
  intro s n p left hl hs
  let s824 := s
  obtain ⟨h824,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    let s848 := s824.setPC (s824.pc+(24))
    have h848 : Ready e m a 212 s848 := h824.hop (24) (j:=212) rfl
    have p824 := one (t:=s848) ha h824 (by decide) (show (ops e a)[206]! = .cbz .W64 false (r 8) (24) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [arg4,ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h824.pc,h824.sp,rfl,rfl⟩)
    have k824 : ∀ d, get s848 d = get s824 d := fun d => getPc s824 d _
    have m824 : s848.mem = s824.mem := memPC s824 _
    exact ⟨s848,⟨h848,
        ((k824 0).trans arg0),
        ((k824 5).trans arg1),
        ((k824 3).trans arg2),
        ((k824 6).trans arg5),
        (congrArg (fun b : Arm64.Memory => b.read8) m824).trans mem⟩,
      p824⟩
  · simp only [ite_eq_right ok]
    let s828 := s824.advancePC
    have h828 : Ready e m a 207 s828 := h824.inc
    have p824 := one (t:=s828) ha h824 (by decide) (show (ops e a)[206]! = .cbz .W64 false (r 8) (24) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [arg4];exact notZero (Nat.pos_of_ne_zero ok) hl)]) .none (Event.mk.injEq .. |>.mpr ⟨h824.pc,h824.sp,rfl,rfl⟩)
    have k824 : ∀ d, get s828 d = get s824 d := fun d => getPc s824 d _
    have m824 : s828.mem = s824.mem := memPC s824 _
    exact ⟨s828,⟨h828,
        ((k824 0).trans arg0),
        ((k824 5).trans arg1),
        ((k824 3).trans arg2),
        ((k824 7).trans arg3),
        (((k824 8).trans arg4).trans (congrArg addr (show n = n-1+1 by omega))),
        ((k824 6).trans arg5),
        (congrArg (fun b : Arm64.Memory => b.read8) m824).trans mem⟩,
      p824⟩

end Lantern.ARM64.BlockRoom
