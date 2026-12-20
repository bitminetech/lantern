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

theorem blockSelect (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).select i n w s →
    ∃ t, (if Lantern.Reference.BoostApplies.flags m a i = 18 then (backend e m a).invalid t else (backend e m a).present i n w t) ∧ (backend e m a).segment s t (ticksSelect a i .arm64) := by
  intro s i n w hi hw hs
  let s24 := s
  obtain ⟨h24,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 22 = addr (Lantern.Reference.BoostApplies.flags m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨s28,h28,p24,v24,k24,m24⟩ := readAt ha he h24 (by decide) 11 9 24 (by decide) rfl
    (he.memberWord (by omega) (Or.inr rfl)) (by rw [arg5];exact addrPlus _ 24) (u64At m (member a i+24)) (rfl)
  obtain ⟨s32,h32,p28,v28,k28,m28⟩ := register ha h28 (by decide) (show (ops e a)[7]! = .logicalShift .W64 .AND (r 11) (r 11) (r 12) .LSL 0 from rfl) rfl rfl
    11 (by decide) (addr (Lantern.Reference.BoostApplies.flags m a i)) (by rw [← bits,← v24,← ((k24 12 (by decide) (by decide)).trans arg7)];simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  let s36 := flags s32 (addr (Lantern.Reference.BoostApplies.flags m a i)) (addr (18))
  have h36 : Ready e m a 9 s36 := h32.flags _ _
  have p32 := one (t:=s36) ha h32 (by decide) (show (ops e a)[8]! = .addSubImm .W64 .SUBS .xzr (r 11) 0x12 false from rfl) rfl rfl
    (by rw [cmpCount,v28] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have hx : Lantern.Reference.BoostApplies.flags m a i < cap := by unfold Lantern.Reference.BoostApplies.flags;exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 18 < cap := by decide
  have hh : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) ↔ Lantern.Reference.BoostApplies.flags m a i = 18 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : Lantern.Reference.BoostApplies.flags m a i = 18
  · simp only [ite_eq_left ok]
    have same : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) := hh.mpr ok
    let s200 := s36.setPC (s36.pc+(164))
    have h200 : Ready e m a 50 s200 := h36.hop (164) (j:=50) rfl
    have p36 := one (t:=s200) ha h36 (by decide) (show (ops e a)[9]! = .bCond .EQ (164) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s36.pstate = true by change ((AddWithCarry64 (addr (Lantern.Reference.BoostApplies.flags m a i)) (~~~addr (18)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
    have k36 : ∀ d, get s200 d = get s36 d := fun d => getPc s36 d _
    have m36 : s200.mem = s36.mem := memPC s36 _
    exact ⟨s200,⟨h200,
        (congrArg (fun b : Arm64.Memory => b.read8) (m36.trans (m28.trans m24))).trans mem⟩,
      (p24.join (p28.join (p32.join p36)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) := fun eq => ok (hh.mp eq)
    let s40 := s36.advancePC
    have h40 : Ready e m a 10 s40 := h36.inc
    have p36 := one (t:=s40) ha h36 (by decide) (show (ops e a)[9]! = .bCond .EQ (164) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s36.pstate = false by change ((AddWithCarry64 (addr (Lantern.Reference.BoostApplies.flags m a i)) (~~~addr (18)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
    have k36 : ∀ d, get s40 d = get s36 d := fun d => getPc s36 d _
    have m36 : s40.mem = s36.mem := memPC s36 _
    exact ⟨s40,⟨h40,
        ((k36 0).trans ((k28 0 (by decide) (by decide)).trans ((k24 0 (by decide) (by decide)).trans arg0))),
        ((k36 1).trans ((k28 1 (by decide) (by decide)).trans ((k24 1 (by decide) (by decide)).trans arg1))),
        ((k36 2).trans ((k28 2 (by decide) (by decide)).trans ((k24 2 (by decide) (by decide)).trans arg2))),
        ((k36 3).trans ((k28 3 (by decide) (by decide)).trans ((k24 3 (by decide) (by decide)).trans arg3))),
        ((k36 8).trans ((k28 8 (by decide) (by decide)).trans ((k24 8 (by decide) (by decide)).trans arg4))),
        ((k36 9).trans ((k28 9 (by decide) (by decide)).trans ((k24 9 (by decide) (by decide)).trans arg5))),
        ((k36 10).trans ((k28 10 (by decide) (by decide)).trans ((k24 10 (by decide) (by decide)).trans arg6))),
        ((k36 12).trans ((k28 12 (by decide) (by decide)).trans ((k24 12 (by decide) (by decide)).trans arg7))),
        ((k36 11).trans v28),
        (congrArg (fun b : Arm64.Memory => b.read8) (m36.trans (m28.trans m24))).trans mem⟩,
      (p24.join (p28.join (p32.join p36)))⟩

end Lantern.ARM64.BoostApplies
