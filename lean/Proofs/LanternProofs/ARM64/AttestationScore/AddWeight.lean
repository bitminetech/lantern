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

theorem blockAddWeight (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).addWeight i n w s →
    ∃ t, (if subtotal w + balance m a i < cap then (backend e m a).nextV i n (w+balance m a i) t else (backend e m a).carry i n w t) ∧ (backend e m a).segment s t (ticksAddWeight a i .arm64) := by
  intro s i n w hi hs
  let s272 := s
  obtain ⟨h272,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs

  have hy : balance m a i < cap := SeenSize.u64At_lt ..
  have hw : subtotal w < cap := Nat.mod_lt _ (by decide)
  have sumEq : addr (subtotal w + balance m a i) = addr (subtotal (w+balance m a i)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr,BitVec.toNat_ofNat,subtotal,cap,Nat.mod_mod,Nat.mod_add_mod]
  have same (ok : subtotal w + balance m a i < cap) :
      packed (n+1) w = packed (n+1) (w+balance m a i) := by
    unfold packed
    by_cases h : w < cap
    · rw [show subtotal w = w from Nat.mod_eq_of_lt h] at ok
      rw [ite_eq_left h,ite_eq_left ok]
    · rw [ite_eq_right h,ite_eq_right (by omega)]
  obtain ⟨s276,h276,p272,v272,k272,m272⟩ := readAt ha he h272 (by decide) 4 3 16 (by decide) rfl
    (he.memberWord (k:=16) (by omega) (by simp)) (by rw [arg2];exact addrPlus _ 16) (balance m a i) (rfl)
  let s280 := adds s276 11 (addr (subtotal w)) (addr (balance m a i))
  have h280 : Ready e m a 70 s280 := h276.adds _ (by decide) _ _
  have p276 := one (t:=s280) ha h276 (by decide)
    (show (ops e a)[69]! = regOp .ADDS (r 11) (r 11) (r 4) from rfl) rfl rfl
    (by rw [addsReg,((k272 11 (by decide) (by decide)).trans arg6),v272]) .none (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have v276 : get s280 11 = addr (subtotal w+balance m a i) := by
    change get (put s276 11 (addr (subtotal w) + addr (balance m a i))) 11 = _
    rw [getPutSame _ _ _ (by decide),addrPlus]
  have k276 : ∀ b, b < 31 → b ≠ 11 → get s280 b = get s276 b := by
    intro b lo ne
    change get (put s276 11 _) b = _
    rw [getPutOther _ _ _ _ (by
      intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega)]
  have m276 : s280.mem = s276.mem := rfl
  by_cases ok : subtotal w + balance m a i < cap
  · simp only [ite_eq_left ok]
    let s288 := s280.setPC (s280.pc+(8))
    have h288 : Ready e m a 72 s288 := h280.hop (8) (j:=72) rfl
    have p280 := one (t:=s288) ha h280 (by decide) (show (ops e a)[70]! = .bCond .CC (8) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s280.pstate = true by change (!ConditionHolds .CS (adds s276 11 (addr (subtotal w)) (addr (balance m a i))).pstate) = _;rw [carry _ _ _ _ hw hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
    have k280 : ∀ d, get s288 d = get s280 d := fun d => getPc s280 d _
    have m280 : s288.mem = s280.mem := memPC s280 _
    exact ⟨s288,⟨h288,
        ((k280 1).trans ((k276 1 (by decide) (by decide)).trans ((k272 1 (by decide) (by decide)).trans arg0))),
        ((k280 2).trans ((k276 2 (by decide) (by decide)).trans ((k272 2 (by decide) (by decide)).trans arg1))),
        ((k280 3).trans ((k276 3 (by decide) (by decide)).trans ((k272 3 (by decide) (by decide)).trans arg2))),
        ((k280 8).trans ((k276 8 (by decide) (by decide)).trans ((k272 8 (by decide) (by decide)).trans arg3))),
        ((k280 9).trans ((k276 9 (by decide) (by decide)).trans ((k272 9 (by decide) (by decide)).trans arg4))),
        (((k280 10).trans ((k276 10 (by decide) (by decide)).trans ((k272 10 (by decide) (by decide)).trans arg5))).trans (congrArg addr (same ok))),
        (((k280 11).trans v276).trans sumEq),
        ((k280 12).trans ((k276 12 (by decide) (by decide)).trans ((k272 12 (by decide) (by decide)).trans arg7))),
        ((k280 13).trans ((k276 13 (by decide) (by decide)).trans ((k272 13 (by decide) (by decide)).trans arg8))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m280.trans (m276.trans m272))).trans mem⟩,
      (p272.join (p276.join p280))⟩
  · simp only [ite_eq_right ok]
    let s284 := s280.advancePC
    have h284 : Ready e m a 71 s284 := h280.inc
    have p280 := one (t:=s284) ha h280 (by decide) (show (ops e a)[70]! = .bCond .CC (8) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s280.pstate = false by change (!ConditionHolds .CS (adds s276 11 (addr (subtotal w)) (addr (balance m a i))).pstate) = _;rw [carry _ _ _ _ hw hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
    have k280 : ∀ d, get s284 d = get s280 d := fun d => getPc s280 d _
    have m280 : s284.mem = s280.mem := memPC s280 _
    exact ⟨s284,⟨h284,
        ((k280 1).trans ((k276 1 (by decide) (by decide)).trans ((k272 1 (by decide) (by decide)).trans arg0))),
        ((k280 2).trans ((k276 2 (by decide) (by decide)).trans ((k272 2 (by decide) (by decide)).trans arg1))),
        ((k280 3).trans ((k276 3 (by decide) (by decide)).trans ((k272 3 (by decide) (by decide)).trans arg2))),
        ((k280 8).trans ((k276 8 (by decide) (by decide)).trans ((k272 8 (by decide) (by decide)).trans arg3))),
        ((k280 9).trans ((k276 9 (by decide) (by decide)).trans ((k272 9 (by decide) (by decide)).trans arg4))),
        ((k280 10).trans ((k276 10 (by decide) (by decide)).trans ((k272 10 (by decide) (by decide)).trans arg5))),
        (((k280 11).trans v276).trans sumEq),
        ((k280 12).trans ((k276 12 (by decide) (by decide)).trans ((k272 12 (by decide) (by decide)).trans arg7))),
        ((k280 13).trans ((k276 13 (by decide) (by decide)).trans ((k272 13 (by decide) (by decide)).trans arg8))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m280.trans (m276.trans m272))).trans mem⟩,
      (p272.join (p276.join p280))⟩

end Lantern.ARM64.AttestationScore
