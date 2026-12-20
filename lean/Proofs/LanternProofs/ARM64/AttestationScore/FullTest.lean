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

theorem blockFullTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).fullTest i n w j s →
    ∃ t, (if invalid m a j = 1 then (backend e m a).nextV i n w t else (backend e m a).setFull i n w j t) ∧ (backend e m a).segment s t (ticksFullTest a j .arm64) := by
  intro s i n w j hi hj hs
  let s164 := s
  obtain ⟨h164,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s168,h168,p164,v164,k164,m164⟩ := readAt ha he h164 (by decide) 5 4 208 (by decide) rfl
    (he.nodeWord hj (by simp)) (by rw [arg9];exact addrPlus _ 208) (invalid m a j) (rfl)
  let s172 := flags s168 (addr (invalid m a j)) (addr (1))
  have h172 : Ready e m a 43 s172 := h168.flags _ _
  have p168 := one (t:=s172) ha h168 (by decide) (show (ops e a)[42]! = .addSubImm .W64 .SUBS .xzr (r 5) 0x1 false from rfl) rfl rfl
    (by rw [cmpCount5,v164] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have hx : invalid m a j < cap := SeenSize.u64At_lt ..
  have hy : 1 < cap := by decide
  have hh : addr (invalid m a j) = addr (1) ↔ invalid m a j = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : invalid m a j = 1
  · simp only [ite_eq_left ok]
    have same : addr (invalid m a j) = addr (1) := hh.mpr ok
    let s288 := s172.setPC (s172.pc+(116))
    have h288 : Ready e m a 72 s288 := h172.hop (116) (j:=72) rfl
    have p172 := one (t:=s288) ha h172 (by decide) (show (ops e a)[43]! = .bCond .EQ (116) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s172.pstate = true by change ((AddWithCarry64 (addr (invalid m a j)) (~~~addr (1)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
    have k172 : ∀ d, get s288 d = get s172 d := fun d => getPc s172 d _
    have m172 : s288.mem = s172.mem := memPC s172 _
    exact ⟨s288,⟨h288,
        ((k172 1).trans ((k164 1 (by decide) (by decide)).trans arg0)),
        ((k172 2).trans ((k164 2 (by decide) (by decide)).trans arg1)),
        ((k172 3).trans ((k164 3 (by decide) (by decide)).trans arg2)),
        ((k172 8).trans ((k164 8 (by decide) (by decide)).trans arg3)),
        ((k172 9).trans ((k164 9 (by decide) (by decide)).trans arg4)),
        ((k172 10).trans ((k164 10 (by decide) (by decide)).trans arg5)),
        ((k172 11).trans ((k164 11 (by decide) (by decide)).trans arg6)),
        ((k172 12).trans ((k164 12 (by decide) (by decide)).trans arg7)),
        ((k172 13).trans ((k164 13 (by decide) (by decide)).trans arg8)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m172.trans m164)).trans mem⟩,
      (p164.join (p168.join p172))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (invalid m a j) = addr (1) := fun eq => ok (hh.mp eq)
    let s176 := s172.advancePC
    have h176 : Ready e m a 44 s176 := h172.inc
    have p172 := one (t:=s176) ha h172 (by decide) (show (ops e a)[43]! = .bCond .EQ (116) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s172.pstate = false by change ((AddWithCarry64 (addr (invalid m a j)) (~~~addr (1)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
    have k172 : ∀ d, get s176 d = get s172 d := fun d => getPc s172 d _
    have m172 : s176.mem = s172.mem := memPC s172 _
    exact ⟨s176,⟨h176,
        ((k172 1).trans ((k164 1 (by decide) (by decide)).trans arg0)),
        ((k172 2).trans ((k164 2 (by decide) (by decide)).trans arg1)),
        ((k172 3).trans ((k164 3 (by decide) (by decide)).trans arg2)),
        ((k172 8).trans ((k164 8 (by decide) (by decide)).trans arg3)),
        ((k172 9).trans ((k164 9 (by decide) (by decide)).trans arg4)),
        ((k172 10).trans ((k164 10 (by decide) (by decide)).trans arg5)),
        ((k172 11).trans ((k164 11 (by decide) (by decide)).trans arg6)),
        ((k172 12).trans ((k164 12 (by decide) (by decide)).trans arg7)),
        ((k172 13).trans ((k164 13 (by decide) (by decide)).trans arg8)),
        ((k172 4).trans ((k164 4 (by decide) (by decide)).trans arg9)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m172.trans m164)).trans mem⟩,
      (p164.join (p168.join p172))⟩

end Lantern.ARM64.AttestationScore
