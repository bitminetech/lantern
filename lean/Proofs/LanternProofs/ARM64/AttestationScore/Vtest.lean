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

theorem blockVtest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n = a.validators → (backend e m a).vtest i n w s →
    ∃ t, (if n = 0 then (backend e m a).finalTest w t else (backend e m a).select i (n-1) w t) ∧ (backend e m a).segment s t (ticksVtest .arm64) := by
  intro s i n w hi hs
  let s48 := s
  obtain ⟨h48,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  let s52 := flags s48 (addr (packed n w)) (addr (2))
  have h52 : Ready e m a 13 s52 := h48.flags _ _
  have p48 := one (t:=s52) ha h48 (by decide) (show (ops e a)[12]! = .addSubImm .W64 .SUBS .xzr (r 10) 0x2 false from rfl) rfl rfl
    (by rw [cmpCount10,arg5] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have hx : packed n w < cap := by have := he.countFit; unfold packed;split <;> omega
  have hy : 2 < cap := by decide
  have zero : packed n w < 2 ↔ n = 0 := by unfold packed;split <;> omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    let s300 := s52.setPC (s52.pc+(248))
    have h300 : Ready e m a 75 s300 := h52.hop (248) (j:=75) rfl
    have p52 := one (t:=s300) ha h52 (by decide) (show (ops e a)[13]! = .bCond .CC (248) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s52.pstate = true by change (!(AddWithCarry64 (addr (packed n w)) (~~~addr (2)) true).2.c) = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
    have k52 : ∀ d, get s300 d = get s52 d := fun d => getPc s52 d _
    have m52 : s300.mem = s52.mem := memPC s52 _
    exact ⟨s300,⟨h300,
        ((k52 2).trans arg1),
        (((k52 10).trans arg5).trans (congrArg (fun z => addr (packed z w)) ok)),
        ((k52 11).trans arg6),
        (congrArg (fun b : Arm64.Memory => b.read8) m52).trans mem⟩,
      (p48.join p52)⟩
  · simp only [ite_eq_right ok]
    let s56 := s52.advancePC
    have h56 : Ready e m a 14 s56 := h52.inc
    have p52 := one (t:=s56) ha h52 (by decide) (show (ops e a)[13]! = .bCond .CC (248) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s52.pstate = false by change (!(AddWithCarry64 (addr (packed n w)) (~~~addr (2)) true).2.c) = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
    have k52 : ∀ d, get s56 d = get s52 d := fun d => getPc s52 d _
    have m52 : s56.mem = s52.mem := memPC s52 _
    exact ⟨s56,⟨h56,
        ((k52 1).trans arg0),
        ((k52 2).trans arg1),
        ((k52 3).trans arg2),
        ((k52 8).trans arg3),
        ((k52 9).trans arg4),
        (((k52 10).trans arg5).trans (congrArg (fun z => addr (packed z w)) (show n = n-1+1 by omega))),
        ((k52 11).trans arg6),
        ((k52 12).trans arg7),
        ((k52 13).trans arg8),
        (congrArg (fun b : Arm64.Memory => b.read8) m52).trans mem⟩,
      (p48.join p52)⟩

end Lantern.ARM64.AttestationScore
