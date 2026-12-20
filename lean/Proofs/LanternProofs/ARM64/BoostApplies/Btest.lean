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

theorem blockBtest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n = a.nodes → (backend e m a).btest i n s →
    ∃ t, (if n = 0 then (backend e m a).allow t else (backend e m a).parentTest i (n-1) t) ∧ (backend e m a).segment s t (ticksBtest .arm64) := by
  intro s i n hi hs
  let s104 := s
  obtain ⟨h104,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  have lt : n < cap := by have := SeenSize.u64At_lt m (a.store+272); rw [he.count] at this;unfold cap;omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    let s164 := s104.setPC (s104.pc+(60))
    have h164 : Ready e m a 41 s164 := h104.hop (60) (j:=41) rfl
    have p104 := one (t:=s164) ha h104 (by decide) (show (ops e a)[26]! = .cbz .W64 false (r 10) (60) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [arg5,ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
    have k104 : ∀ d, get s164 d = get s104 d := fun d => getPc s104 d _
    have m104 : s164.mem = s104.mem := memPC s104 _
    exact ⟨s164,⟨h164,
        ((k104 3).trans arg2),
        (congrArg (fun b : Arm64.Memory => b.read8) m104).trans mem⟩,
      p104⟩
  · simp only [ite_eq_right ok]
    let s108 := s104.advancePC
    have h108 : Ready e m a 27 s108 := h104.inc
    have p104 := one (t:=s108) ha h104 (by decide) (show (ops e a)[26]! = .cbz .W64 false (r 10) (60) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [arg5];exact notZero (Nat.pos_of_ne_zero ok) lt)]) .none (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
    have k104 : ∀ d, get s108 d = get s104 d := fun d => getPc s104 d _
    have m104 : s108.mem = s104.mem := memPC s104 _
    exact ⟨s108,⟨h108,
        ((k104 1).trans arg0),
        ((k104 2).trans arg1),
        ((k104 3).trans arg2),
        ((k104 8).trans arg3),
        ((k104 9).trans arg4),
        (((k104 10).trans arg5).trans (congrArg addr (show n = n-1+1 by omega))),
        (congrArg (fun b : Arm64.Memory => b.read8) m104).trans mem⟩,
      p104⟩

end Lantern.ARM64.BoostApplies
