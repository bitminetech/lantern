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

theorem blockWalkTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).walkTest i n w j p s →
    ∃ t, (if height m a j ≤ targetSlot m a then (backend e m a).sameRoot i n w j p t else (backend e m a).stepUp i n w j t) ∧ (backend e m a).segment s t (ticksWalkTest a j .arm64) := by
  intro s i n w j p hi hj hp hs
  let s196 := s
  obtain ⟨h196,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s200,h200,p196,v196,k196,m196⟩ := readAt ha he h196 (by decide) 6 4 64 (by decide) rfl
    (he.nodeWord hj (by simp)) (by rw [arg9];exact addrPlus _ 64) (height m a j) (rfl)
  let s204 := flags s200 (addr (targetSlot m a)) (addr (height m a j))
  have h204 : Ready e m a 51 s204 := h200.flags _ _
  have p200 := one (t:=s204) ha h200 (by decide) (show (ops e a)[50]! = regOp .SUBS .xzr (r 9) (r 6) from rfl) rfl rfl
    (by rw [cmpStep,((k196 9 (by decide) (by decide)).trans arg4),v196] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  have hx : targetSlot m a < cap := SeenSize.u64At_lt ..
  have hy : height m a j < cap := SeenSize.u64At_lt ..
  by_cases ok : height m a j ≤ targetSlot m a
  · simp only [ite_eq_left ok]
    let s236 := s204.setPC (s204.pc+(32))
    have h236 : Ready e m a 59 s236 := h204.hop (32) (j:=59) rfl
    have p204 := one (t:=s236) ha h204 (by decide) (show (ops e a)[51]! = .bCond .CS (32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CS s204.pstate = true by change ((AddWithCarry64 (addr (targetSlot m a)) (~~~addr (height m a j)) true).2.c) = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
    have k204 : ∀ d, get s236 d = get s204 d := fun d => getPc s204 d _
    have m204 : s236.mem = s204.mem := memPC s204 _
    exact ⟨s236,⟨h236,
        ((k204 1).trans ((k196 1 (by decide) (by decide)).trans arg0)),
        ((k204 2).trans ((k196 2 (by decide) (by decide)).trans arg1)),
        ((k204 3).trans ((k196 3 (by decide) (by decide)).trans arg2)),
        ((k204 8).trans ((k196 8 (by decide) (by decide)).trans arg3)),
        ((k204 9).trans ((k196 9 (by decide) (by decide)).trans arg4)),
        ((k204 10).trans ((k196 10 (by decide) (by decide)).trans arg5)),
        ((k204 11).trans ((k196 11 (by decide) (by decide)).trans arg6)),
        ((k204 12).trans ((k196 12 (by decide) (by decide)).trans arg7)),
        ((k204 13).trans ((k196 13 (by decide) (by decide)).trans arg8)),
        ((k204 4).trans ((k196 4 (by decide) (by decide)).trans arg9)),
        ((k204 5).trans ((k196 5 (by decide) (by decide)).trans arg10)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m204.trans m196)).trans mem⟩,
      (p196.join (p200.join p204))⟩
  · simp only [ite_eq_right ok]
    let s208 := s204.advancePC
    have h208 : Ready e m a 52 s208 := h204.inc
    have p204 := one (t:=s208) ha h204 (by decide) (show (ops e a)[51]! = .bCond .CS (32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CS s204.pstate = false by change ((AddWithCarry64 (addr (targetSlot m a)) (~~~addr (height m a j)) true).2.c) = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
    have k204 : ∀ d, get s208 d = get s204 d := fun d => getPc s204 d _
    have m204 : s208.mem = s204.mem := memPC s204 _
    exact ⟨s208,⟨h208,
        ((k204 1).trans ((k196 1 (by decide) (by decide)).trans arg0)),
        ((k204 2).trans ((k196 2 (by decide) (by decide)).trans arg1)),
        ((k204 3).trans ((k196 3 (by decide) (by decide)).trans arg2)),
        ((k204 8).trans ((k196 8 (by decide) (by decide)).trans arg3)),
        ((k204 9).trans ((k196 9 (by decide) (by decide)).trans arg4)),
        ((k204 10).trans ((k196 10 (by decide) (by decide)).trans arg5)),
        ((k204 11).trans ((k196 11 (by decide) (by decide)).trans arg6)),
        ((k204 12).trans ((k196 12 (by decide) (by decide)).trans arg7)),
        ((k204 13).trans ((k196 13 (by decide) (by decide)).trans arg8)),
        ((k204 4).trans ((k196 4 (by decide) (by decide)).trans arg9)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m204.trans m196)).trans mem⟩,
      (p196.join (p200.join p204))⟩

end Lantern.ARM64.AttestationScore
