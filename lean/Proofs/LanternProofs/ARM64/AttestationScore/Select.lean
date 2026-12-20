import LanternProofs.AttestationScore.Backend
import LanternProofs.ARM64.AttestationScore.Frame

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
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
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).select i n w s →
    ∃ t, (if active m a i = 1 then (backend e m a).latestTest i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksSelect a i .arm64) := by
  intro s i n w hi hs
  let s56 := s
  obtain ⟨h56,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 3 = addr (active m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨s60,h60,p56,v56,k56,m56⟩ := readAt ha he h56 (by decide) 4 3 24 (by decide) rfl
    (he.memberWord (k:=24) (by omega) (by simp)) (by rw [arg2];exact addrPlus _ 24) (u64At m (member a i+24)) (rfl)
  obtain ⟨s64,h64,p60,v60,k60,m60⟩ := register ha h60 (by decide) (show (ops e a)[15]! = .logicalImm .W64 .AND (r 4) (r 4) 0x3 from rfl) rfl rfl
    4 (by decide) (addr (active m a i)) (by rw [← bits,← v56];simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  let s68 := flags s64 (addr (active m a i)) (addr (1))
  have h68 : Ready e m a 17 s68 := h64.flags _ _
  have p64 := one (t:=s68) ha h64 (by decide) (show (ops e a)[16]! = .addSubImm .W64 .SUBS .xzr (r 4) 0x1 false from rfl) rfl rfl
    (by rw [cmpCount4,v60] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have hx : active m a i < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 1 < cap := by decide
  have hh : addr (active m a i) = addr (1) ↔ active m a i = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : active m a i = 1
  · simp only [ite_eq_left ok]
    have same : addr (active m a i) = addr (1) := hh.mpr ok
    let s72 := s68.advancePC
    have h72 : Ready e m a 18 s72 := h68.inc
    have p68 := one (t:=s72) ha h68 (by decide) (show (ops e a)[17]! = .bCond .NE (220) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .NE s68.pstate = false by change (!(AddWithCarry64 (addr (active m a i)) (~~~addr (1)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
    have k68 : ∀ d, get s72 d = get s68 d := fun d => getPc s68 d _
    have m68 : s72.mem = s68.mem := memPC s68 _
    exact ⟨s72,⟨h72,
        ((k68 1).trans ((k60 1 (by decide) (by decide)).trans ((k56 1 (by decide) (by decide)).trans arg0))),
        ((k68 2).trans ((k60 2 (by decide) (by decide)).trans ((k56 2 (by decide) (by decide)).trans arg1))),
        ((k68 3).trans ((k60 3 (by decide) (by decide)).trans ((k56 3 (by decide) (by decide)).trans arg2))),
        ((k68 8).trans ((k60 8 (by decide) (by decide)).trans ((k56 8 (by decide) (by decide)).trans arg3))),
        ((k68 9).trans ((k60 9 (by decide) (by decide)).trans ((k56 9 (by decide) (by decide)).trans arg4))),
        ((k68 10).trans ((k60 10 (by decide) (by decide)).trans ((k56 10 (by decide) (by decide)).trans arg5))),
        ((k68 11).trans ((k60 11 (by decide) (by decide)).trans ((k56 11 (by decide) (by decide)).trans arg6))),
        ((k68 12).trans ((k60 12 (by decide) (by decide)).trans ((k56 12 (by decide) (by decide)).trans arg7))),
        ((k68 13).trans ((k60 13 (by decide) (by decide)).trans ((k56 13 (by decide) (by decide)).trans arg8))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m68.trans (m60.trans m56))).trans mem⟩,
      (p56.join (p60.join (p64.join p68)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (active m a i) = addr (1) := fun eq => ok (hh.mp eq)
    let s288 := s68.setPC (s68.pc+(220))
    have h288 : Ready e m a 72 s288 := h68.hop (220) (j:=72) rfl
    have p68 := one (t:=s288) ha h68 (by decide) (show (ops e a)[17]! = .bCond .NE (220) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .NE s68.pstate = true by change (!(AddWithCarry64 (addr (active m a i)) (~~~addr (1)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
    have k68 : ∀ d, get s288 d = get s68 d := fun d => getPc s68 d _
    have m68 : s288.mem = s68.mem := memPC s68 _
    exact ⟨s288,⟨h288,
        ((k68 1).trans ((k60 1 (by decide) (by decide)).trans ((k56 1 (by decide) (by decide)).trans arg0))),
        ((k68 2).trans ((k60 2 (by decide) (by decide)).trans ((k56 2 (by decide) (by decide)).trans arg1))),
        ((k68 3).trans ((k60 3 (by decide) (by decide)).trans ((k56 3 (by decide) (by decide)).trans arg2))),
        ((k68 8).trans ((k60 8 (by decide) (by decide)).trans ((k56 8 (by decide) (by decide)).trans arg3))),
        ((k68 9).trans ((k60 9 (by decide) (by decide)).trans ((k56 9 (by decide) (by decide)).trans arg4))),
        ((k68 10).trans ((k60 10 (by decide) (by decide)).trans ((k56 10 (by decide) (by decide)).trans arg5))),
        ((k68 11).trans ((k60 11 (by decide) (by decide)).trans ((k56 11 (by decide) (by decide)).trans arg6))),
        ((k68 12).trans ((k60 12 (by decide) (by decide)).trans ((k56 12 (by decide) (by decide)).trans arg7))),
        ((k68 13).trans ((k60 13 (by decide) (by decide)).trans ((k56 13 (by decide) (by decide)).trans arg8))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m68.trans (m60.trans m56))).trans mem⟩,
      (p56.join (p60.join (p64.join p68)))⟩

end Lantern.ARM64.AttestationScore
