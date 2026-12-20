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

theorem blockThresholdTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s w}, w < cap → (backend e m a).thresholdTest w s →
    ∃ t, (if w < threshold m a then (backend e m a).weak t else (backend e m a).allow t) ∧ (backend e m a).segment s t (ticksThresholdTest a .arm64) := by
  intro s w hw hs
  let s72 := s
  obtain ⟨h72,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨s76,h76,p72,v72,k72,m72⟩ := readAt ha he h72 (by decide) 11 2 0 (by decide) rfl
    (show Grant a false a.scores from he.scoreWord (Or.inl rfl)) (by rw [arg2];exact BitVec.add_zero _) (threshold m a) (rfl)
  let s80 := flags s76 (addr (w)) (addr (threshold m a))
  have h80 : Ready e m a 20 s80 := h76.flags _ _
  have p76 := one (t:=s80) ha h76 (by decide) (show (ops e a)[19]! = regOp .SUBS .xzr (r 8) (r 11) from rfl) rfl rfl
    (by rw [cmpStep,((k72 8 (by decide) (by decide)).trans arg4),v72] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have hx : w < cap := hw
  have hy : threshold m a < cap := SeenSize.u64At_lt ..
  by_cases ok : w < threshold m a
  · simp only [ite_eq_left ok]
    let s84 := s80.advancePC
    have h84 : Ready e m a 21 s84 := h80.inc
    have p80 := one (t:=s84) ha h80 (by decide) (show (ops e a)[20]! = .bCond .CS (84) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CS s80.pstate = false by change (AddWithCarry64 (addr (w)) (~~~addr (threshold m a)) true).2.c = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
    have k80 : ∀ d, get s84 d = get s80 d := fun d => getPc s80 d _
    have m80 : s84.mem = s80.mem := memPC s80 _
    exact ⟨s84,⟨h84,
        ((k80 0).trans ((k72 0 (by decide) (by decide)).trans arg0)),
        ((k80 1).trans ((k72 1 (by decide) (by decide)).trans arg1)),
        ((k80 3).trans ((k72 3 (by decide) (by decide)).trans arg3)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m80.trans m72)).trans mem⟩,
      (p72.join (p76.join p80))⟩
  · simp only [ite_eq_right ok]
    let s164 := s80.setPC (s80.pc+(84))
    have h164 : Ready e m a 41 s164 := h80.hop (84) (j:=41) rfl
    have p80 := one (t:=s164) ha h80 (by decide) (show (ops e a)[20]! = .bCond .CS (84) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CS s80.pstate = true by change (AddWithCarry64 (addr (w)) (~~~addr (threshold m a)) true).2.c = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)
    have k80 : ∀ d, get s164 d = get s80 d := fun d => getPc s80 d _
    have m80 : s164.mem = s80.mem := memPC s80 _
    exact ⟨s164,⟨h164,
        ((k80 3).trans ((k72 3 (by decide) (by decide)).trans arg3)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m80.trans m72)).trans mem⟩,
      (p72.join (p76.join p80))⟩

end Lantern.ARM64.BoostApplies
