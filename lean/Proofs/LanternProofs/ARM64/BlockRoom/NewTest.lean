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

theorem blockNewTest (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s n p left}, n < cap → (backend e m a).newTest p n left s →
    ∃ t, (if n = 0 then (backend e m a).newEnough left t else (backend e m a).newItem p (n-1) left t) ∧ (backend e m a).segment s t (ticksNewTest .arm64) := by
  intro s n p left hl hs
  let s884 := s
  obtain ⟨h884,arg0,arg1,arg2,arg3,mem⟩ := hs
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    let s908 := s884.setPC (s884.pc+(24))
    have h908 : Ready e m a 227 s908 := h884.hop (24) (j:=227) rfl
    have p884 := one (t:=s908) ha h884 (by decide) (show (ops e a)[221]! = .cbz .W64 false (r 8) (24) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [arg2,ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h884.pc,h884.sp,rfl,rfl⟩)
    have k884 : ∀ d, get s908 d = get s884 d := fun d => getPc s884 d _
    have m884 : s908.mem = s884.mem := memPC s884 _
    exact ⟨s908,⟨h908,
        ((k884 3).trans arg0),
        ((k884 6).trans arg3),
        (congrArg (fun b : Arm64.Memory => b.read8) m884).trans mem⟩,
      p884⟩
  · simp only [ite_eq_right ok]
    let s888 := s884.advancePC
    have h888 : Ready e m a 222 s888 := h884.inc
    have p884 := one (t:=s888) ha h884 (by decide) (show (ops e a)[221]! = .cbz .W64 false (r 8) (24) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [arg2];exact notZero (Nat.pos_of_ne_zero ok) hl)]) .none (Event.mk.injEq .. |>.mpr ⟨h884.pc,h884.sp,rfl,rfl⟩)
    have k884 : ∀ d, get s888 d = get s884 d := fun d => getPc s884 d _
    have m884 : s888.mem = s884.mem := memPC s884 _
    exact ⟨s888,⟨h888,
        ((k884 3).trans arg0),
        ((k884 7).trans arg1),
        (((k884 8).trans arg2).trans (congrArg addr (show n = n-1+1 by omega))),
        ((k884 6).trans arg3),
        (congrArg (fun b : Arm64.Memory => b.read8) m884).trans mem⟩,
      p884⟩

end Lantern.ARM64.BlockRoom
