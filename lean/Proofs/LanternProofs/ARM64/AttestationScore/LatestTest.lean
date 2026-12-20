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

theorem blockLatestTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).latestTest i n w s →
    ∃ t, (if latest m a i = missing then (backend e m a).nextV i n w t else (backend e m a).modeTest i n w (latest m a i) t) ∧ (backend e m a).segment s t (ticksLatestTest a i .arm64) := by
  intro s i n w hi hs
  let s72 := s
  obtain ⟨h72,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  obtain ⟨s76,h76,p72,v72,k72,m72⟩ := readAt ha he h72 (by decide) 4 3 8 (by decide) rfl
    (he.memberWord (k:=8) (by omega) (by simp)) (by rw [arg2];exact addrPlus _ 8) (latest m a i) (rfl)
  let s80 := flags s76 (addr (latest m a i)) (addr (missing))
  have h80 : Ready e m a 20 s80 := h76.flags _ _
  have p76 := one (t:=s80) ha h76 (by decide) (show (ops e a)[19]! = regOp .SUBS .xzr (r 4) (r 13) from rfl) rfl rfl
    (by rw [cmpStep,v72,((k72 13 (by decide) (by decide)).trans arg8)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have hx : latest m a i < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (latest m a i) = addr (missing) ↔ latest m a i = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : latest m a i = missing
  · simp only [ite_eq_left ok]
    have same : addr (latest m a i) = addr (missing) := hh.mpr ok
    let s288 := s80.setPC (s80.pc+(208))
    have h288 : Ready e m a 72 s288 := h80.hop (208) (j:=72) rfl
    have p80 := one (t:=s288) ha h80 (by decide) (show (ops e a)[20]! = .bCond .EQ (208) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s80.pstate = true by change ((AddWithCarry64 (addr (latest m a i)) (~~~addr (missing)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
    have k80 : ∀ d, get s288 d = get s80 d := fun d => getPc s80 d _
    have m80 : s288.mem = s80.mem := memPC s80 _
    exact ⟨s288,⟨h288,
        ((k80 1).trans ((k72 1 (by decide) (by decide)).trans arg0)),
        ((k80 2).trans ((k72 2 (by decide) (by decide)).trans arg1)),
        ((k80 3).trans ((k72 3 (by decide) (by decide)).trans arg2)),
        ((k80 8).trans ((k72 8 (by decide) (by decide)).trans arg3)),
        ((k80 9).trans ((k72 9 (by decide) (by decide)).trans arg4)),
        ((k80 10).trans ((k72 10 (by decide) (by decide)).trans arg5)),
        ((k80 11).trans ((k72 11 (by decide) (by decide)).trans arg6)),
        ((k80 12).trans ((k72 12 (by decide) (by decide)).trans arg7)),
        ((k80 13).trans ((k72 13 (by decide) (by decide)).trans arg8)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m80.trans m72)).trans mem⟩,
      (p72.join (p76.join p80))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (latest m a i) = addr (missing) := fun eq => ok (hh.mp eq)
    let s84 := s80.advancePC
    have h84 : Ready e m a 21 s84 := h80.inc
    have p80 := one (t:=s84) ha h80 (by decide) (show (ops e a)[20]! = .bCond .EQ (208) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s80.pstate = false by change ((AddWithCarry64 (addr (latest m a i)) (~~~addr (missing)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
    have k80 : ∀ d, get s84 d = get s80 d := fun d => getPc s80 d _
    have m80 : s84.mem = s80.mem := memPC s80 _
    exact ⟨s84,⟨h84,
        ((k80 1).trans ((k72 1 (by decide) (by decide)).trans arg0)),
        ((k80 2).trans ((k72 2 (by decide) (by decide)).trans arg1)),
        ((k80 3).trans ((k72 3 (by decide) (by decide)).trans arg2)),
        ((k80 8).trans ((k72 8 (by decide) (by decide)).trans arg3)),
        ((k80 9).trans ((k72 9 (by decide) (by decide)).trans arg4)),
        ((k80 10).trans ((k72 10 (by decide) (by decide)).trans arg5)),
        ((k80 11).trans ((k72 11 (by decide) (by decide)).trans arg6)),
        ((k80 12).trans ((k72 12 (by decide) (by decide)).trans arg7)),
        ((k80 13).trans ((k72 13 (by decide) (by decide)).trans arg8)),
        ((k80 4).trans v72),
        (congrArg (fun b : Arm64.Memory => b.read8) (m80.trans m72)).trans mem⟩,
      (p72.join (p76.join p80))⟩

end Lantern.ARM64.AttestationScore
