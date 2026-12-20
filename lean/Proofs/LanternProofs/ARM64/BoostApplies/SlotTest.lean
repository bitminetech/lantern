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

theorem blockSlotTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).slotTest i n s →
    ∃ t, (if slot m (node a i) = slot m a.parent then (backend e m a).deny t else (backend e m a).nextB i n t) ∧ (backend e m a).segment s t (ticksSlotTest a i .arm64) := by
  intro s i n hi hs
  let s140 := s
  obtain ⟨h140,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj
  obtain ⟨s144,h144,p140,v140,k140,m140⟩ := readAt ha he h140 (by decide) 11 9 64 (by decide) rfl
    (he.nodeWord (by omega) (Or.inl rfl)) (by rw [arg4];exact addrPlus _ 64) (slot m (node a i)) (rfl)
  let s148 := flags s144 (addr (slot m (node a i))) (addr (slot m a.parent))
  have h148 : Ready e m a 37 s148 := h144.flags _ _
  have p144 := one (t:=s148) ha h144 (by decide) (show (ops e a)[36]! = regOp .SUBS .xzr (r 11) (r 2) from rfl) rfl rfl
    (by rw [cmpStep,v140,((k140 2 (by decide) (by decide)).trans arg1)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  have hx : slot m (node a i) < cap := SeenSize.u64At_lt ..
  have hy : slot m a.parent < cap := SeenSize.u64At_lt ..
  have hh : addr (slot m (node a i)) = addr (slot m a.parent) ↔ slot m (node a i) = slot m a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : slot m (node a i) = slot m a.parent
  · simp only [ite_eq_left ok]
    have same : addr (slot m (node a i)) = addr (slot m a.parent) := hh.mpr ok
    let s180 := s148.setPC (s148.pc+(32))
    have h180 : Ready e m a 45 s180 := h148.hop (32) (j:=45) rfl
    have p148 := one (t:=s180) ha h148 (by decide) (show (ops e a)[37]! = .bCond .EQ (32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s148.pstate = true by change ((AddWithCarry64 (addr (slot m (node a i))) (~~~addr (slot m a.parent)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
    have k148 : ∀ d, get s180 d = get s148 d := fun d => getPc s148 d _
    have m148 : s180.mem = s148.mem := memPC s148 _
    exact ⟨s180,⟨h180,
        ((k148 3).trans ((k140 3 (by decide) (by decide)).trans arg2)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m148.trans m140)).trans mem⟩,
      (p140.join (p144.join p148))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (slot m (node a i)) = addr (slot m a.parent) := fun eq => ok (hh.mp eq)
    let s152 := s148.advancePC
    have h152 : Ready e m a 38 s152 := h148.inc
    have p148 := one (t:=s152) ha h148 (by decide) (show (ops e a)[37]! = .bCond .EQ (32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s148.pstate = false by change ((AddWithCarry64 (addr (slot m (node a i))) (~~~addr (slot m a.parent)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
    have k148 : ∀ d, get s152 d = get s148 d := fun d => getPc s148 d _
    have m148 : s152.mem = s148.mem := memPC s148 _
    exact ⟨s152,⟨h152,
        ((k148 1).trans ((k140 1 (by decide) (by decide)).trans arg0)),
        ((k148 2).trans ((k140 2 (by decide) (by decide)).trans arg1)),
        ((k148 3).trans ((k140 3 (by decide) (by decide)).trans arg2)),
        ((k148 8).trans ((k140 8 (by decide) (by decide)).trans arg3)),
        ((k148 9).trans ((k140 9 (by decide) (by decide)).trans arg4)),
        ((k148 10).trans ((k140 10 (by decide) (by decide)).trans arg5)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m148.trans m140)).trans mem⟩,
      (p140.join (p144.join p148))⟩

end Lantern.ARM64.BoostApplies
