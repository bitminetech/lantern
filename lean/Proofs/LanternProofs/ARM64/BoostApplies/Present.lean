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

theorem blockPresent (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).present i n w s →
    ∃ t, (if Lantern.Reference.BoostApplies.flags m a i = 22 then (backend e m a).addWeight i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksPresent .arm64) := by
  intro s i n w hi hw hs
  let s40 := s
  obtain ⟨h40,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  let s44 := flags s40 (addr (Lantern.Reference.BoostApplies.flags m a i)) (addr (22))
  have h44 : Ready e m a 11 s44 := h40.flags _ _
  have p40 := one (t:=s44) ha h40 (by decide) (show (ops e a)[10]! = .addSubImm .W64 .SUBS .xzr (r 11) 0x16 false from rfl) rfl rfl
    (by rw [cmpCount,arg8] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have hx : Lantern.Reference.BoostApplies.flags m a i < cap := by unfold Lantern.Reference.BoostApplies.flags;exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 22 < cap := by decide
  have hh : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) ↔ Lantern.Reference.BoostApplies.flags m a i = 22 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : Lantern.Reference.BoostApplies.flags m a i = 22
  · simp only [ite_eq_left ok]
    have same : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) := hh.mpr ok
    let s48 := s44.advancePC
    have h48 : Ready e m a 12 s48 := h44.inc
    have p44 := one (t:=s48) ha h44 (by decide) (show (ops e a)[11]! = .bCond .NE (16) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .NE s44.pstate = false by change (!(AddWithCarry64 (addr (Lantern.Reference.BoostApplies.flags m a i)) (~~~addr (22)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
    have k44 : ∀ d, get s48 d = get s44 d := fun d => getPc s44 d _
    have m44 : s48.mem = s44.mem := memPC s44 _
    exact ⟨s48,⟨h48,
        ((k44 0).trans arg0),
        ((k44 1).trans arg1),
        ((k44 2).trans arg2),
        ((k44 3).trans arg3),
        ((k44 8).trans arg4),
        ((k44 9).trans arg5),
        ((k44 10).trans arg6),
        ((k44 12).trans arg7),
        (congrArg (fun b : Arm64.Memory => b.read8) m44).trans mem⟩,
      (p40.join p44)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (Lantern.Reference.BoostApplies.flags m a i) = addr (22) := fun eq => ok (hh.mp eq)
    let s60 := s44.setPC (s44.pc+(16))
    have h60 : Ready e m a 15 s60 := h44.hop (16) (j:=15) rfl
    have p44 := one (t:=s60) ha h44 (by decide) (show (ops e a)[11]! = .bCond .NE (16) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .NE s44.pstate = true by change (!(AddWithCarry64 (addr (Lantern.Reference.BoostApplies.flags m a i)) (~~~addr (22)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
    have k44 : ∀ d, get s60 d = get s44 d := fun d => getPc s44 d _
    have m44 : s60.mem = s44.mem := memPC s44 _
    exact ⟨s60,⟨h60,
        ((k44 0).trans arg0),
        ((k44 1).trans arg1),
        ((k44 2).trans arg2),
        ((k44 3).trans arg3),
        ((k44 8).trans arg4),
        ((k44 9).trans arg5),
        ((k44 10).trans arg6),
        ((k44 12).trans arg7),
        (congrArg (fun b : Arm64.Memory => b.read8) m44).trans mem⟩,
      (p40.join p44)⟩

end Lantern.ARM64.BoostApplies
