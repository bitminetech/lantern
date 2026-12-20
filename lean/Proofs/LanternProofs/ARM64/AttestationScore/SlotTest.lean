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

theorem blockSlotTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).slotTest i n w j s →
    ∃ t, (if messageSlot m a i ≤ height m a j then (backend e m a).setPending i n w j t else (backend e m a).bitTest i n w j t) ∧ (backend e m a).segment s t (ticksSlotTest a i j .arm64) := by
  intro s i n w j hi hj hs
  let s136 := s
  obtain ⟨h136,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s140,h140,p136,v136,k136,m136⟩ := readAt ha he h136 (by decide) 5 4 64 (by decide) rfl
    (he.nodeWord hj (by simp)) (by rw [arg9];exact addrPlus _ 64) (height m a j) (rfl)
  obtain ⟨s144,h144,p140,v140,k140,m140⟩ := readAt ha he h140 (by decide) 6 3 0 (by decide) rfl
    (he.memberWord (k:=0) (by omega) (by simp)) (by rw [((k136 3 (by decide) (by decide)).trans arg2)];exact BitVec.add_zero _) (messageSlot m a i) (rfl)
  let s148 := flags s144 (addr (height m a j)) (addr (messageSlot m a i))
  have h148 : Ready e m a 37 s148 := h144.flags _ _
  have p144 := one (t:=s148) ha h144 (by decide) (show (ops e a)[36]! = regOp .SUBS .xzr (r 5) (r 6) from rfl) rfl rfl
    (by rw [cmpStep,((k140 5 (by decide) (by decide)).trans v136),v140] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  have hx : height m a j < cap := SeenSize.u64At_lt ..
  have hy : messageSlot m a i < cap := SeenSize.u64At_lt ..
  by_cases ok : messageSlot m a i ≤ height m a j
  · simp only [ite_eq_left ok]
    let s192 := s148.setPC (s148.pc+(44))
    have h192 : Ready e m a 48 s192 := h148.hop (44) (j:=48) rfl
    have p148 := one (t:=s192) ha h148 (by decide) (show (ops e a)[37]! = .bCond .CS (44) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CS s148.pstate = true by change ((AddWithCarry64 (addr (height m a j)) (~~~addr (messageSlot m a i)) true).2.c) = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
    have k148 : ∀ d, get s192 d = get s148 d := fun d => getPc s148 d _
    have m148 : s192.mem = s148.mem := memPC s148 _
    exact ⟨s192,⟨h192,
        ((k148 1).trans ((k140 1 (by decide) (by decide)).trans ((k136 1 (by decide) (by decide)).trans arg0))),
        ((k148 2).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans arg1))),
        ((k148 3).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans arg2))),
        ((k148 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans arg3))),
        ((k148 9).trans ((k140 9 (by decide) (by decide)).trans ((k136 9 (by decide) (by decide)).trans arg4))),
        ((k148 10).trans ((k140 10 (by decide) (by decide)).trans ((k136 10 (by decide) (by decide)).trans arg5))),
        ((k148 11).trans ((k140 11 (by decide) (by decide)).trans ((k136 11 (by decide) (by decide)).trans arg6))),
        ((k148 12).trans ((k140 12 (by decide) (by decide)).trans ((k136 12 (by decide) (by decide)).trans arg7))),
        ((k148 13).trans ((k140 13 (by decide) (by decide)).trans ((k136 13 (by decide) (by decide)).trans arg8))),
        ((k148 4).trans ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans arg9))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m148.trans (m140.trans m136))).trans mem⟩,
      (p136.join (p140.join (p144.join p148)))⟩
  · simp only [ite_eq_right ok]
    let s152 := s148.advancePC
    have h152 : Ready e m a 38 s152 := h148.inc
    have p148 := one (t:=s152) ha h148 (by decide) (show (ops e a)[37]! = .bCond .CS (44) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CS s148.pstate = false by change ((AddWithCarry64 (addr (height m a j)) (~~~addr (messageSlot m a i)) true).2.c) = _;rw [subC,addrNat hx,addrNat hy];simp <;> omega)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
    have k148 : ∀ d, get s152 d = get s148 d := fun d => getPc s148 d _
    have m148 : s152.mem = s148.mem := memPC s148 _
    exact ⟨s152,⟨h152,
        ((k148 1).trans ((k140 1 (by decide) (by decide)).trans ((k136 1 (by decide) (by decide)).trans arg0))),
        ((k148 2).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans arg1))),
        ((k148 3).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans arg2))),
        ((k148 8).trans ((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans arg3))),
        ((k148 9).trans ((k140 9 (by decide) (by decide)).trans ((k136 9 (by decide) (by decide)).trans arg4))),
        ((k148 10).trans ((k140 10 (by decide) (by decide)).trans ((k136 10 (by decide) (by decide)).trans arg5))),
        ((k148 11).trans ((k140 11 (by decide) (by decide)).trans ((k136 11 (by decide) (by decide)).trans arg6))),
        ((k148 12).trans ((k140 12 (by decide) (by decide)).trans ((k136 12 (by decide) (by decide)).trans arg7))),
        ((k148 13).trans ((k140 13 (by decide) (by decide)).trans ((k136 13 (by decide) (by decide)).trans arg8))),
        ((k148 4).trans ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans arg9))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m148.trans (m140.trans m136))).trans mem⟩,
      (p136.join (p140.join (p144.join p148)))⟩

end Lantern.ARM64.AttestationScore
