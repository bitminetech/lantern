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

theorem blockAddWeight (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).addWeight i n w s →
    ∃ t, (if w + balance m a i < cap then (backend e m a).nextV i n (w+balance m a i) t else (backend e m a).overflow t) ∧ (backend e m a).segment s t (ticksAddWeight a i .arm64) := by
  intro s i n w hi hw hs
  let s48 := s
  obtain ⟨h48,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  have hy : balance m a i < cap := SeenSize.u64At_lt ..
  obtain ⟨s52,h52,p48,v48,k48,m48⟩ := readAt ha he h48 (by decide) 11 9 16 (by decide) rfl
    (he.memberWord (by omega) (Or.inl rfl)) (by rw [arg5];exact addrPlus _ 16) (balance m a i) (rfl)
  let s56 := adds s52 8 (addr w) (addr (balance m a i))
  have h56 : Ready e m a 14 s56 := h52.adds _ (by decide) _ _
  have p52 := one (t:=s56) ha h52 (by decide)
    (show (ops e a)[13]! = regOp .ADDS (r 8) (r 8) (r 11) from rfl) rfl rfl
    (by rw [addsReg,((k48 8 (by decide) (by decide)).trans arg4),v48]) .none (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have v52 : get s56 8 = addr (w+balance m a i) := by
    change get (put s52 8 (addr w + addr (balance m a i))) 8 = _
    rw [getPutSame _ _ _ (by decide),addrPlus]
  have k52 : ∀ b, b < 31 → b ≠ 8 → get s56 b = get s52 b := by
    intro b lo ne
    change get (put s52 8 _) b = _
    rw [getPutOther _ _ _ _ (by
      intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega)]
  have m52 : s56.mem = s52.mem := rfl
  by_cases ok : w + balance m a i < cap
  · simp only [ite_eq_left ok]
    let s60 := s56.advancePC
    have h60 : Ready e m a 15 s60 := h56.inc
    have p56 := one (t:=s60) ha h56 (by decide) (show (ops e a)[14]! = .bCond .CS (136) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CS s56.pstate = false by rw [show s56 = adds s52 8 (addr w) (addr (balance m a i)) from rfl,carry _ _ _ _ hw hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
    have k56 : ∀ d, get s60 d = get s56 d := fun d => getPc s56 d _
    have m56 : s60.mem = s56.mem := memPC s56 _
    exact ⟨s60,⟨h60,
        ((k56 0).trans ((k52 0 (by decide) (by decide)).trans ((k48 0 (by decide) (by decide)).trans arg0))),
        ((k56 1).trans ((k52 1 (by decide) (by decide)).trans ((k48 1 (by decide) (by decide)).trans arg1))),
        ((k56 2).trans ((k52 2 (by decide) (by decide)).trans ((k48 2 (by decide) (by decide)).trans arg2))),
        ((k56 3).trans ((k52 3 (by decide) (by decide)).trans ((k48 3 (by decide) (by decide)).trans arg3))),
        ((k56 8).trans v52),
        ((k56 9).trans ((k52 9 (by decide) (by decide)).trans ((k48 9 (by decide) (by decide)).trans arg5))),
        ((k56 10).trans ((k52 10 (by decide) (by decide)).trans ((k48 10 (by decide) (by decide)).trans arg6))),
        ((k56 12).trans ((k52 12 (by decide) (by decide)).trans ((k48 12 (by decide) (by decide)).trans arg7))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m56.trans (m52.trans m48))).trans mem⟩,
      (p48.join (p52.join p56))⟩
  · simp only [ite_eq_right ok]
    let s192 := s56.setPC (s56.pc+(136))
    have h192 : Ready e m a 48 s192 := h56.hop (136) (j:=48) rfl
    have p56 := one (t:=s192) ha h56 (by decide) (show (ops e a)[14]! = .bCond .CS (136) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CS s56.pstate = true by rw [show s56 = adds s52 8 (addr w) (addr (balance m a i)) from rfl,carry _ _ _ _ hw hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
    have k56 : ∀ d, get s192 d = get s56 d := fun d => getPc s56 d _
    have m56 : s192.mem = s56.mem := memPC s56 _
    exact ⟨s192,⟨h192,
        (congrArg (fun b : Arm64.Memory => b.read8) (m56.trans (m52.trans m48))).trans mem⟩,
      (p48.join (p52.join p56))⟩

end Lantern.ARM64.BoostApplies
