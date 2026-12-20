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

theorem blockVtest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n = a.validators → w < cap → (backend e m a).vtest i n w s →
    ∃ t, (if n = 0 then (backend e m a).thresholdTest w t else (backend e m a).select i (n-1) w t) ∧ (backend e m a).segment s t (ticksVtest .arm64) := by
  intro s i n w hi hw hs
  let s20 := s
  obtain ⟨h20,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  have lt : n < cap := by have := SeenSize.u64At_lt m (a.store+288); rw [he.size] at this;unfold cap;omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    let s72 := s20.setPC (s20.pc+(52))
    have h72 : Ready e m a 18 s72 := h20.hop (52) (j:=18) rfl
    have p20 := one (t:=s72) ha h20 (by decide) (show (ops e a)[5]! = .cbz .W64 false (r 10) (52) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [arg6,ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
    have k20 : ∀ d, get s72 d = get s20 d := fun d => getPc s20 d _
    have m20 : s72.mem = s20.mem := memPC s20 _
    exact ⟨s72,⟨h72,
        ((k20 0).trans arg0),
        ((k20 1).trans arg1),
        ((k20 2).trans arg2),
        ((k20 3).trans arg3),
        ((k20 8).trans arg4),
        (congrArg (fun b : Arm64.Memory => b.read8) m20).trans mem⟩,
      p20⟩
  · simp only [ite_eq_right ok]
    let s24 := s20.advancePC
    have h24 : Ready e m a 6 s24 := h20.inc
    have p20 := one (t:=s24) ha h20 (by decide) (show (ops e a)[5]! = .cbz .W64 false (r 10) (52) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [arg6];exact notZero (Nat.pos_of_ne_zero ok) lt)]) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
    have k20 : ∀ d, get s24 d = get s20 d := fun d => getPc s20 d _
    have m20 : s24.mem = s20.mem := memPC s20 _
    exact ⟨s24,⟨h24,
        ((k20 0).trans arg0),
        ((k20 1).trans arg1),
        ((k20 2).trans arg2),
        ((k20 3).trans arg3),
        ((k20 8).trans arg4),
        ((k20 9).trans arg5),
        (((k20 10).trans arg6).trans (congrArg addr (show n = n-1+1 by omega))),
        ((k20 12).trans arg7),
        (congrArg (fun b : Arm64.Memory => b.read8) m20).trans mem⟩,
      p20⟩

end Lantern.ARM64.BoostApplies
