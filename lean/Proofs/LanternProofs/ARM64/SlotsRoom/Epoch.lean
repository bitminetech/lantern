import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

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

theorem blockEpoch (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, (backend e m a).epochAt h s →
    ∃ t, (if a.epochs = 0 then (backend e m a).publishAt t else (backend e m a).pendingAt h t) ∧ (backend e m a).segment s t (epochTest .arm64) := by
  intro s h hs
  let s212 := s
  obtain ⟨h212,arg0,arg1,arg2,arg3,mem⟩ := hs

  by_cases ok : a.epochs = 0
  · simp only [ite_eq_left ok]
    let s280 := s212.setPC (s212.pc+(68))
    have h280 : Ready e m a 70 s280 := h212.hop (68) (j:=70) rfl
    have p212 := one (t:=s280) ha h212 (by decide) (show (ops e a)[53]! = .cbz .W64 false (r 6) (68) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [arg2,ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
    have k212 : ∀ d, get s280 d = get s212 d := fun d => getPc s212 d _
    have m212 : s280.mem = s212.mem := memPC s212 _
    exact ⟨s280,⟨h280,
        ((k212 4).trans arg3),
        ((k212 6).trans arg2),
        (congrArg (fun b : Arm64.Memory => b.read8) m212).trans mem⟩,
      p212⟩
  · simp only [ite_eq_right ok]
    let s216 := s212.advancePC
    have h216 : Ready e m a 54 s216 := h212.inc
    have p212 := one (t:=s216) ha h212 (by decide) (show (ops e a)[53]! = .cbz .W64 false (r 6) (68) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [arg2];exact notZero (Nat.pos_of_ne_zero ok) (he.epochsLt))]) .none (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
    have k212 : ∀ d, get s216 d = get s212 d := fun d => getPc s212 d _
    have m212 : s216.mem = s212.mem := memPC s212 _
    exact ⟨s216,⟨h216,
        ((k212 0).trans arg0),
        ((k212 5).trans arg1),
        ((k212 6).trans arg2),
        ((k212 4).trans arg3),
        (congrArg (fun b : Arm64.Memory => b.read8) m212).trans mem⟩,
      p212⟩

end Lantern.ARM64.SlotsRoom
