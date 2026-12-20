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

theorem blockPendingTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w p}, i+n+1 = a.validators → p < cap → (backend e m a).pendingTest i n w p s →
    ∃ t, (if 2 ≤ selector m a then (backend e m a).addWeight i n w t else (backend e m a).matchStatus i n w p t) ∧ (backend e m a).segment s t (ticksPendingTest a .arm64) := by
  intro s i n w p hi hp hs
  let s252 := s
  obtain ⟨h252,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s256,h256,p252,v252,k252,m252⟩ := readAt ha he h252 (by decide) 4 1 8 (by decide) rfl
    (he.queryWord (i:=8) (by simp)) (by rw [arg0];exact addrPlus _ 8) (selector m a) (rfl)
  let s260 := flags s256 (addr (selector m a)) (addr (2))
  have h260 : Ready e m a 65 s260 := h256.flags _ _
  have p256 := one (t:=s260) ha h256 (by decide) (show (ops e a)[64]! = .addSubImm .W64 .SUBS .xzr (r 4) 0x2 false from rfl) rfl rfl
    (by rw [cmpCount4,v252] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h256.pc,h256.sp,rfl,rfl⟩)
  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : 2 < cap := by decide
  by_cases ok : 2 ≤ selector m a
  · simp only [ite_eq_left ok]
    let s272 := s260.setPC (s260.pc+(12))
    have h272 : Ready e m a 68 s272 := h260.hop (12) (j:=68) rfl
    have p260 := one (t:=s272) ha h260 (by decide) (show (ops e a)[65]! = .bCond .CS (12) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CS s260.pstate = true by change ((AddWithCarry64 (addr (selector m a)) (~~~addr (2)) true).2.c) = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
    have k260 : ∀ d, get s272 d = get s260 d := fun d => getPc s260 d _
    have m260 : s272.mem = s260.mem := memPC s260 _
    exact ⟨s272,⟨h272,
        ((k260 1).trans ((k252 1 (by decide) (by decide)).trans arg0)),
        ((k260 2).trans ((k252 2 (by decide) (by decide)).trans arg1)),
        ((k260 3).trans ((k252 3 (by decide) (by decide)).trans arg2)),
        ((k260 8).trans ((k252 8 (by decide) (by decide)).trans arg3)),
        ((k260 9).trans ((k252 9 (by decide) (by decide)).trans arg4)),
        ((k260 10).trans ((k252 10 (by decide) (by decide)).trans arg5)),
        ((k260 11).trans ((k252 11 (by decide) (by decide)).trans arg6)),
        ((k260 12).trans ((k252 12 (by decide) (by decide)).trans arg7)),
        ((k260 13).trans ((k252 13 (by decide) (by decide)).trans arg8)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m260.trans m252)).trans mem⟩,
      (p252.join (p256.join p260))⟩
  · simp only [ite_eq_right ok]
    let s264 := s260.advancePC
    have h264 : Ready e m a 66 s264 := h260.inc
    have p260 := one (t:=s264) ha h260 (by decide) (show (ops e a)[65]! = .bCond .CS (12) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CS s260.pstate = false by change ((AddWithCarry64 (addr (selector m a)) (~~~addr (2)) true).2.c) = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
    have k260 : ∀ d, get s264 d = get s260 d := fun d => getPc s260 d _
    have m260 : s264.mem = s260.mem := memPC s260 _
    exact ⟨s264,⟨h264,
        ((k260 1).trans ((k252 1 (by decide) (by decide)).trans arg0)),
        ((k260 2).trans ((k252 2 (by decide) (by decide)).trans arg1)),
        ((k260 3).trans ((k252 3 (by decide) (by decide)).trans arg2)),
        ((k260 8).trans ((k252 8 (by decide) (by decide)).trans arg3)),
        ((k260 9).trans ((k252 9 (by decide) (by decide)).trans arg4)),
        ((k260 10).trans ((k252 10 (by decide) (by decide)).trans arg5)),
        ((k260 11).trans ((k252 11 (by decide) (by decide)).trans arg6)),
        ((k260 12).trans ((k252 12 (by decide) (by decide)).trans arg7)),
        ((k260 13).trans ((k252 13 (by decide) (by decide)).trans arg8)),
        ((k260 4).trans v252),
        ((k260 5).trans ((k252 5 (by decide) (by decide)).trans arg9)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m260.trans m252)).trans mem⟩,
      (p252.join (p256.join p260))⟩

end Lantern.ARM64.AttestationScore
