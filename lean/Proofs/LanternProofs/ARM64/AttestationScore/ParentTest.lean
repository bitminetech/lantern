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

theorem blockParentTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).parentTest i n w j s →
    ∃ t, (if payloadParent m a j = missing then (backend e m a).slotTest i n w j t else (backend e m a).parentStatus i n w j (payloadParent m a j) t) ∧ (backend e m a).segment s t (ticksParentTest a j .arm64) := by
  intro s i n w j hi hj hs
  let s104 := s
  obtain ⟨h104,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s108,h108,p104,v104,k104,m104⟩ := readAt ha he h104 (by decide) 5 4 264 (by decide) rfl
    (he.nodeWord hj (by simp)) (by rw [arg9];exact addrPlus _ 264) (payloadParent m a j) (rfl)
  let s112 := flags s108 (addr (payloadParent m a j)) (addr (missing))
  have h112 : Ready e m a 28 s112 := h108.flags _ _
  have p108 := one (t:=s112) ha h108 (by decide) (show (ops e a)[27]! = regOp .SUBS .xzr (r 5) (r 13) from rfl) rfl rfl
    (by rw [cmpStep,v104,((k104 13 (by decide) (by decide)).trans arg8)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h108.pc,h108.sp,rfl,rfl⟩)
  have hx : payloadParent m a j < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (payloadParent m a j) = addr (missing) ↔ payloadParent m a j = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : payloadParent m a j = missing
  · simp only [ite_eq_left ok]
    have same : addr (payloadParent m a j) = addr (missing) := hh.mpr ok
    let s136 := s112.setPC (s112.pc+(24))
    have h136 : Ready e m a 34 s136 := h112.hop (24) (j:=34) rfl
    have p112 := one (t:=s136) ha h112 (by decide) (show (ops e a)[28]! = .bCond .EQ (24) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s112.pstate = true by change ((AddWithCarry64 (addr (payloadParent m a j)) (~~~addr (missing)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
    have k112 : ∀ d, get s136 d = get s112 d := fun d => getPc s112 d _
    have m112 : s136.mem = s112.mem := memPC s112 _
    exact ⟨s136,⟨h136,
        ((k112 1).trans ((k104 1 (by decide) (by decide)).trans arg0)),
        ((k112 2).trans ((k104 2 (by decide) (by decide)).trans arg1)),
        ((k112 3).trans ((k104 3 (by decide) (by decide)).trans arg2)),
        ((k112 8).trans ((k104 8 (by decide) (by decide)).trans arg3)),
        ((k112 9).trans ((k104 9 (by decide) (by decide)).trans arg4)),
        ((k112 10).trans ((k104 10 (by decide) (by decide)).trans arg5)),
        ((k112 11).trans ((k104 11 (by decide) (by decide)).trans arg6)),
        ((k112 12).trans ((k104 12 (by decide) (by decide)).trans arg7)),
        ((k112 13).trans ((k104 13 (by decide) (by decide)).trans arg8)),
        ((k112 4).trans ((k104 4 (by decide) (by decide)).trans arg9)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m112.trans m104)).trans mem⟩,
      (p104.join (p108.join p112))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (payloadParent m a j) = addr (missing) := fun eq => ok (hh.mp eq)
    let s116 := s112.advancePC
    have h116 : Ready e m a 29 s116 := h112.inc
    have p112 := one (t:=s116) ha h112 (by decide) (show (ops e a)[28]! = .bCond .EQ (24) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s112.pstate = false by change ((AddWithCarry64 (addr (payloadParent m a j)) (~~~addr (missing)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
    have k112 : ∀ d, get s116 d = get s112 d := fun d => getPc s112 d _
    have m112 : s116.mem = s112.mem := memPC s112 _
    exact ⟨s116,⟨h116,
        ((k112 1).trans ((k104 1 (by decide) (by decide)).trans arg0)),
        ((k112 2).trans ((k104 2 (by decide) (by decide)).trans arg1)),
        ((k112 3).trans ((k104 3 (by decide) (by decide)).trans arg2)),
        ((k112 8).trans ((k104 8 (by decide) (by decide)).trans arg3)),
        ((k112 9).trans ((k104 9 (by decide) (by decide)).trans arg4)),
        ((k112 10).trans ((k104 10 (by decide) (by decide)).trans arg5)),
        ((k112 11).trans ((k104 11 (by decide) (by decide)).trans arg6)),
        ((k112 12).trans ((k104 12 (by decide) (by decide)).trans arg7)),
        ((k112 13).trans ((k104 13 (by decide) (by decide)).trans arg8)),
        ((k112 4).trans ((k104 4 (by decide) (by decide)).trans arg9)),
        ((k112 5).trans v104),
        (congrArg (fun b : Arm64.Memory => b.read8) (m112.trans m104)).trans mem⟩,
      (p104.join (p108.join p112))⟩

end Lantern.ARM64.AttestationScore
