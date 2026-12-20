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

theorem blockStepUp (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).stepUp i n w j s →
    ∃ t, (if parent m a j = missing then (backend e m a).unknown t else (backend e m a).follow i n w (parent m a j) (inherited m a j) t) ∧ (backend e m a).segment s t (ticksStepUp a j .arm64) := by
  intro s i n w j hi hj hs
  let s208 := s
  obtain ⟨h208,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s212,h212,p208,v208,k208,m208⟩ := readAt ha he h208 (by decide) 5 4 256 (by decide) rfl
    (he.nodeWord hj (by simp)) (by rw [arg9];exact addrPlus _ 256) (inherited m a j) (rfl)
  obtain ⟨s216,h216,p212,v212,k212,m212⟩ := readAt ha he h212 (by decide) 4 4 80 (by decide) rfl
    (he.nodeWord hj (by simp)) (by rw [((k208 4 (by decide) (by decide)).trans arg9)];exact addrPlus _ 80) (parent m a j) (rfl)
  let s220 := flags s216 (addr (parent m a j)) (addr (missing))
  have h220 : Ready e m a 55 s220 := h216.flags _ _
  have p216 := one (t:=s220) ha h216 (by decide) (show (ops e a)[54]! = regOp .SUBS .xzr (r 4) (r 13) from rfl) rfl rfl
    (by rw [cmpStep,v212,((k212 13 (by decide) (by decide)).trans ((k208 13 (by decide) (by decide)).trans arg8))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  have hx : parent m a j < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (parent m a j) = addr (missing) ↔ parent m a j = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : parent m a j = missing
  · simp only [ite_eq_left ok]
    have same : addr (parent m a j) = addr (missing) := hh.mpr ok
    let s324 := s220.setPC (s220.pc+(104))
    have h324 : Ready e m a 81 s324 := h220.hop (104) (j:=81) rfl
    have p220 := one (t:=s324) ha h220 (by decide) (show (ops e a)[55]! = .bCond .EQ (104) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s220.pstate = true by change ((AddWithCarry64 (addr (parent m a j)) (~~~addr (missing)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
    have k220 : ∀ d, get s324 d = get s220 d := fun d => getPc s220 d _
    have m220 : s324.mem = s220.mem := memPC s220 _
    exact ⟨s324,⟨h324,
        (congrArg (fun b : Arm64.Memory => b.read8) (m220.trans (m212.trans m208))).trans mem⟩,
      (p208.join (p212.join (p216.join p220)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (parent m a j) = addr (missing) := fun eq => ok (hh.mp eq)
    let s224 := s220.advancePC
    have h224 : Ready e m a 56 s224 := h220.inc
    have p220 := one (t:=s224) ha h220 (by decide) (show (ops e a)[55]! = .bCond .EQ (104) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s220.pstate = false by change ((AddWithCarry64 (addr (parent m a j)) (~~~addr (missing)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
    have k220 : ∀ d, get s224 d = get s220 d := fun d => getPc s220 d _
    have m220 : s224.mem = s220.mem := memPC s220 _
    exact ⟨s224,⟨h224,
        ((k220 1).trans ((k212 1 (by decide) (by decide)).trans ((k208 1 (by decide) (by decide)).trans arg0))),
        ((k220 2).trans ((k212 2 (by decide) (by decide)).trans ((k208 2 (by decide) (by decide)).trans arg1))),
        ((k220 3).trans ((k212 3 (by decide) (by decide)).trans ((k208 3 (by decide) (by decide)).trans arg2))),
        ((k220 8).trans ((k212 8 (by decide) (by decide)).trans ((k208 8 (by decide) (by decide)).trans arg3))),
        ((k220 9).trans ((k212 9 (by decide) (by decide)).trans ((k208 9 (by decide) (by decide)).trans arg4))),
        ((k220 10).trans ((k212 10 (by decide) (by decide)).trans ((k208 10 (by decide) (by decide)).trans arg5))),
        ((k220 11).trans ((k212 11 (by decide) (by decide)).trans ((k208 11 (by decide) (by decide)).trans arg6))),
        ((k220 12).trans ((k212 12 (by decide) (by decide)).trans ((k208 12 (by decide) (by decide)).trans arg7))),
        ((k220 13).trans ((k212 13 (by decide) (by decide)).trans ((k208 13 (by decide) (by decide)).trans arg8))),
        ((k220 4).trans v212),
        ((k220 5).trans ((k212 5 (by decide) (by decide)).trans v208)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m220.trans (m212.trans m208))).trans mem⟩,
      (p208.join (p212.join (p216.join p220)))⟩

end Lantern.ARM64.AttestationScore
