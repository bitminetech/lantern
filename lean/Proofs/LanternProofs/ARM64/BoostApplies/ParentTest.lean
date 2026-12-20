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

theorem blockParentTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).parentTest i n s →
    ∃ t, (if node a i = a.parent then (backend e m a).nextB i n t else (backend e m a).timeTest i n t) ∧ (backend e m a).segment s t (ticksParentTest .arm64) := by
  intro s i n hi hs
  let s108 := s
  obtain ⟨h108,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj
  let s112 := flags s108 (addr (node a i)) (addr (a.parent))
  have h112 : Ready e m a 28 s112 := h108.flags _ _
  have p108 := one (t:=s112) ha h108 (by decide) (show (ops e a)[27]! = regOp .SUBS .xzr (r 9) (r 1) from rfl) rfl rfl
    (by rw [cmpStep,arg4,arg0] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h108.pc,h108.sp,rfl,rfl⟩)
  have hx : node a i < cap := smallNode i (by omega)
  have hy : a.parent < cap := smallParent
  have hh : addr (node a i) = addr (a.parent) ↔ node a i = a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : node a i = a.parent
  · simp only [ite_eq_left ok]
    have same : addr (node a i) = addr (a.parent) := hh.mpr ok
    let s152 := s112.setPC (s112.pc+(40))
    have h152 : Ready e m a 38 s152 := h112.hop (40) (j:=38) rfl
    have p112 := one (t:=s152) ha h112 (by decide) (show (ops e a)[28]! = .bCond .EQ (40) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s112.pstate = true by change ((AddWithCarry64 (addr (node a i)) (~~~addr (a.parent)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
    have k112 : ∀ d, get s152 d = get s112 d := fun d => getPc s112 d _
    have m112 : s152.mem = s112.mem := memPC s112 _
    exact ⟨s152,⟨h152,
        ((k112 1).trans arg0),
        ((k112 2).trans arg1),
        ((k112 3).trans arg2),
        ((k112 8).trans arg3),
        ((k112 9).trans arg4),
        ((k112 10).trans arg5),
        (congrArg (fun b : Arm64.Memory => b.read8) m112).trans mem⟩,
      (p108.join p112)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (node a i) = addr (a.parent) := fun eq => ok (hh.mp eq)
    let s116 := s112.advancePC
    have h116 : Ready e m a 29 s116 := h112.inc
    have p112 := one (t:=s116) ha h112 (by decide) (show (ops e a)[28]! = .bCond .EQ (40) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s112.pstate = false by change ((AddWithCarry64 (addr (node a i)) (~~~addr (a.parent)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
    have k112 : ∀ d, get s116 d = get s112 d := fun d => getPc s112 d _
    have m112 : s116.mem = s112.mem := memPC s112 _
    exact ⟨s116,⟨h116,
        ((k112 1).trans arg0),
        ((k112 2).trans arg1),
        ((k112 3).trans arg2),
        ((k112 8).trans arg3),
        ((k112 9).trans arg4),
        ((k112 10).trans arg5),
        (congrArg (fun b : Arm64.Memory => b.read8) m112).trans mem⟩,
      (p108.join p112)⟩

end Lantern.ARM64.BoostApplies
