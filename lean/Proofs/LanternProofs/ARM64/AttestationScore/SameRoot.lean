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

theorem blockSameRoot (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).sameRoot i n w j p s →
    ∃ t, (if j = a.target then (backend e m a).pendingTest i n w p t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksSameRoot a .arm64) := by
  intro s i n w j p hi hj hp hs
  let s236 := s
  obtain ⟨h236,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s240,h240,p236,v236,k236,m236⟩ := register ha h236 (by decide) (show (ops e a)[59]! = regOp .SUB (r 4) (r 4) (r 8) from rfl) rfl rfl
    4 (by decide) (addr (offset a j)) (by rw [subRegStep,arg9,arg3,show node a j = base a + offset a j from rfl,← addrPlus,show ∀ a b : BitVec 64, a+b-a=b from by intros;bv_omega] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  obtain ⟨s244,h244,p240,v240,k240,m240⟩ := readAt ha he h240 (by decide) 6 1 0 (by decide) rfl
    (he.queryWord (i:=0) (by simp)) (by rw [((k236 1 (by decide) (by decide)).trans arg0)];exact BitVec.add_zero _) (offset a a.target) (he.requested)
  let s248 := flags s244 (addr (offset a j)) (addr (offset a a.target))
  have h248 : Ready e m a 62 s248 := h244.flags _ _
  have p244 := one (t:=s248) ha h244 (by decide) (show (ops e a)[61]! = regOp .SUBS .xzr (r 4) (r 6) from rfl) rfl rfl
    (by rw [cmpStep,((k240 4 (by decide) (by decide)).trans v236),v240] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  have hx : offset a j < cap := he.offsetFit hj
  have hy : offset a a.target < cap := he.offsetFit he.live
  have hh : addr (offset a j) = addr (offset a a.target) ↔ offset a j = offset a a.target := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  rw [offsetEq] at hh
  by_cases ok : j = a.target
  · simp only [ite_eq_left ok]
    have same : addr (offset a j) = addr (offset a a.target) := hh.mpr ok
    let s252 := s248.advancePC
    have h252 : Ready e m a 63 s252 := h248.inc
    have p248 := one (t:=s252) ha h248 (by decide) (show (ops e a)[62]! = .bCond .NE (40) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .NE s248.pstate = false by change (!(AddWithCarry64 (addr (offset a j)) (~~~addr (offset a a.target)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
    have k248 : ∀ d, get s252 d = get s248 d := fun d => getPc s248 d _
    have m248 : s252.mem = s248.mem := memPC s248 _
    exact ⟨s252,⟨h252,
        ((k248 1).trans ((k240 1 (by decide) (by decide)).trans ((k236 1 (by decide) (by decide)).trans arg0))),
        ((k248 2).trans ((k240 2 (by decide) (by decide)).trans ((k236 2 (by decide) (by decide)).trans arg1))),
        ((k248 3).trans ((k240 3 (by decide) (by decide)).trans ((k236 3 (by decide) (by decide)).trans arg2))),
        ((k248 8).trans ((k240 8 (by decide) (by decide)).trans ((k236 8 (by decide) (by decide)).trans arg3))),
        ((k248 9).trans ((k240 9 (by decide) (by decide)).trans ((k236 9 (by decide) (by decide)).trans arg4))),
        ((k248 10).trans ((k240 10 (by decide) (by decide)).trans ((k236 10 (by decide) (by decide)).trans arg5))),
        ((k248 11).trans ((k240 11 (by decide) (by decide)).trans ((k236 11 (by decide) (by decide)).trans arg6))),
        ((k248 12).trans ((k240 12 (by decide) (by decide)).trans ((k236 12 (by decide) (by decide)).trans arg7))),
        ((k248 13).trans ((k240 13 (by decide) (by decide)).trans ((k236 13 (by decide) (by decide)).trans arg8))),
        ((k248 5).trans ((k240 5 (by decide) (by decide)).trans ((k236 5 (by decide) (by decide)).trans arg10))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m248.trans (m240.trans m236))).trans mem⟩,
      (p236.join (p240.join (p244.join p248)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (offset a j) = addr (offset a a.target) := fun eq => ok (hh.mp eq)
    let s288 := s248.setPC (s248.pc+(40))
    have h288 : Ready e m a 72 s288 := h248.hop (40) (j:=72) rfl
    have p248 := one (t:=s288) ha h248 (by decide) (show (ops e a)[62]! = .bCond .NE (40) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .NE s248.pstate = true by change (!(AddWithCarry64 (addr (offset a j)) (~~~addr (offset a a.target)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
    have k248 : ∀ d, get s288 d = get s248 d := fun d => getPc s248 d _
    have m248 : s288.mem = s248.mem := memPC s248 _
    exact ⟨s288,⟨h288,
        ((k248 1).trans ((k240 1 (by decide) (by decide)).trans ((k236 1 (by decide) (by decide)).trans arg0))),
        ((k248 2).trans ((k240 2 (by decide) (by decide)).trans ((k236 2 (by decide) (by decide)).trans arg1))),
        ((k248 3).trans ((k240 3 (by decide) (by decide)).trans ((k236 3 (by decide) (by decide)).trans arg2))),
        ((k248 8).trans ((k240 8 (by decide) (by decide)).trans ((k236 8 (by decide) (by decide)).trans arg3))),
        ((k248 9).trans ((k240 9 (by decide) (by decide)).trans ((k236 9 (by decide) (by decide)).trans arg4))),
        ((k248 10).trans ((k240 10 (by decide) (by decide)).trans ((k236 10 (by decide) (by decide)).trans arg5))),
        ((k248 11).trans ((k240 11 (by decide) (by decide)).trans ((k236 11 (by decide) (by decide)).trans arg6))),
        ((k248 12).trans ((k240 12 (by decide) (by decide)).trans ((k236 12 (by decide) (by decide)).trans arg7))),
        ((k248 13).trans ((k240 13 (by decide) (by decide)).trans ((k236 13 (by decide) (by decide)).trans arg8))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m248.trans (m240.trans m236))).trans mem⟩,
      (p236.join (p240.join (p244.join p248)))⟩

end Lantern.ARM64.AttestationScore
