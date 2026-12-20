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

theorem blockAuthorTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).authorTest i n s →
    ∃ t, (if proposer m (node a i) = proposer m a.parent then (backend e m a).slotTest i n t else (backend e m a).nextB i n t) ∧ (backend e m a).segment s t (ticksAuthorTest a i .arm64) := by
  intro s i n hi hs
  let s128 := s
  obtain ⟨h128,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj
  obtain ⟨s132,h132,p128,v128,k128,m128⟩ := readAt ha he h128 (by decide) 11 9 72 (by decide) rfl
    (he.nodeWord (by omega) (Or.inr (Or.inl rfl))) (by rw [arg4];exact addrPlus _ 72) (proposer m (node a i)) (rfl)
  let s136 := flags s132 (addr (proposer m (node a i))) (addr (proposer m a.parent))
  have h136 : Ready e m a 34 s136 := h132.flags _ _
  have p132 := one (t:=s136) ha h132 (by decide) (show (ops e a)[33]! = regOp .SUBS .xzr (r 11) (r 8) from rfl) rfl rfl
    (by rw [cmpStep,v128,((k128 8 (by decide) (by decide)).trans arg3)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have hx : proposer m (node a i) < cap := SeenSize.u64At_lt ..
  have hy : proposer m a.parent < cap := SeenSize.u64At_lt ..
  have hh : addr (proposer m (node a i)) = addr (proposer m a.parent) ↔ proposer m (node a i) = proposer m a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : proposer m (node a i) = proposer m a.parent
  · simp only [ite_eq_left ok]
    have same : addr (proposer m (node a i)) = addr (proposer m a.parent) := hh.mpr ok
    let s140 := s136.advancePC
    have h140 : Ready e m a 35 s140 := h136.inc
    have p136 := one (t:=s140) ha h136 (by decide) (show (ops e a)[34]! = .bCond .NE (16) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .NE s136.pstate = false by change (!(AddWithCarry64 (addr (proposer m (node a i))) (~~~addr (proposer m a.parent)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
    have k136 : ∀ d, get s140 d = get s136 d := fun d => getPc s136 d _
    have m136 : s140.mem = s136.mem := memPC s136 _
    exact ⟨s140,⟨h140,
        ((k136 1).trans ((k128 1 (by decide) (by decide)).trans arg0)),
        ((k136 2).trans ((k128 2 (by decide) (by decide)).trans arg1)),
        ((k136 3).trans ((k128 3 (by decide) (by decide)).trans arg2)),
        ((k136 8).trans ((k128 8 (by decide) (by decide)).trans arg3)),
        ((k136 9).trans ((k128 9 (by decide) (by decide)).trans arg4)),
        ((k136 10).trans ((k128 10 (by decide) (by decide)).trans arg5)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m136.trans m128)).trans mem⟩,
      (p128.join (p132.join p136))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (proposer m (node a i)) = addr (proposer m a.parent) := fun eq => ok (hh.mp eq)
    let s152 := s136.setPC (s136.pc+(16))
    have h152 : Ready e m a 38 s152 := h136.hop (16) (j:=38) rfl
    have p136 := one (t:=s152) ha h136 (by decide) (show (ops e a)[34]! = .bCond .NE (16) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .NE s136.pstate = true by change (!(AddWithCarry64 (addr (proposer m (node a i))) (~~~addr (proposer m a.parent)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
    have k136 : ∀ d, get s152 d = get s136 d := fun d => getPc s136 d _
    have m136 : s152.mem = s136.mem := memPC s136 _
    exact ⟨s152,⟨h152,
        ((k136 1).trans ((k128 1 (by decide) (by decide)).trans arg0)),
        ((k136 2).trans ((k128 2 (by decide) (by decide)).trans arg1)),
        ((k136 3).trans ((k128 3 (by decide) (by decide)).trans arg2)),
        ((k136 8).trans ((k128 8 (by decide) (by decide)).trans arg3)),
        ((k136 9).trans ((k128 9 (by decide) (by decide)).trans arg4)),
        ((k136 10).trans ((k128 10 (by decide) (by decide)).trans arg5)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m136.trans m128)).trans mem⟩,
      (p128.join (p132.join p136))⟩

end Lantern.ARM64.BoostApplies
