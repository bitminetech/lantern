import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockGrowth (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → steps ≤ z.row.limit → (backend e m a).atNeed h steps z s →
    ∃ t, (if steps*z.row.growth ≤ z.free then (backend e m a).onward h t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (checkNeed a h .arm64) := by
  intro s h steps z rs cur bound hs
  let s136 := s
  obtain ⟨h136,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨s140,h140,p136,v136,k136,m136⟩ := readAt ha he h136 (by decide) 11 5 24 (by decide) rfl
    (cur.tableWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 24) (z.row.growth) (cur.loaded.growth)
  obtain ⟨s144,h144,p140,v140,k140,m140⟩ := register ha h140 (by decide) (show (ops e a)[35]! = .dataProc3 .W64 .MADD (r 11) (r 11) (r 1) .xzr from rfl) rfl rfl
    11 (by decide) (addr (steps*z.row.growth)) (by rw [product,v136,((k136 1 (by decide) (by decide)).trans arg5),addrMul,Nat.mul_comm z.row.growth steps] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  let s148 := flags s144 (addr (z.free)) (addr (steps*z.row.growth))
  have h148 : Ready e m a 37 s148 := h144.flags _ _
  have p144 := one (t:=s148) ha h144 (by decide) (show (ops e a)[36]! = regOp .SUBS .xzr (r 8) (r 11) from rfl) rfl rfl
    (by rw [cmpStep,((k140 8 (by decide) (by decide)).trans ((k136 8 (by decide) (by decide)).trans arg6)),v140] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  by_cases ok : steps*z.row.growth ≤ z.free
  · simp only [ite_eq_left ok]
    let s152 := s148.advancePC
    have h152 : Ready e m a 38 s152 := h148.inc
    have p148 := one (t:=s152) ha h148 (by decide) (show (ops e a)[37]! = .bCond .CC (144) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s148.pstate = false from (condCC (addr (z.free)) (addr (steps*z.row.growth))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (cur.valid.freeLt he),addrNat ((limitTest cur.valid).mp bound)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
    have k148 : ∀ d, get s152 d = get s148 d := fun d => getPc s148 d _
    have m148 : s152.mem = s148.mem := memPC s148 _
    exact ⟨s152,⟨h152,
        ((k148 0).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans arg0))),
        ((k148 4).trans ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans arg1))),
        ((k148 5).trans ((k140 5 (by decide) (by decide)).trans ((k136 5 (by decide) (by decide)).trans arg2))),
        ((k148 9).trans ((k140 9 (by decide) (by decide)).trans ((k136 9 (by decide) (by decide)).trans arg3))),
        ((k148 6).trans ((k140 6 (by decide) (by decide)).trans ((k136 6 (by decide) (by decide)).trans arg4))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m148.trans (m140.trans m136))).trans mem⟩,
      (p136.join (p140.join (p144.join p148)))⟩
  · simp only [ite_eq_right ok]
    let s292 := s148.setPC (s148.pc+(144))
    have h292 : Ready e m a 73 s292 := h148.hop (144) (j:=73) rfl
    have p148 := one (t:=s292) ha h148 (by decide) (show (ops e a)[37]! = .bCond .CC (144) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s148.pstate = true from (condCC (addr (z.free)) (addr (steps*z.row.growth))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (cur.valid.freeLt he),addrNat ((limitTest cur.valid).mp bound)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
    have k148 : ∀ d, get s292 d = get s148 d := fun d => getPc s148 d _
    have m148 : s292.mem = s148.mem := memPC s148 _
    exact ⟨s292,⟨h292,
        (congrArg (fun b : Arm64.Memory => b.read8) (m148.trans (m140.trans m136))).trans mem⟩,
      (p136.join (p140.join (p144.join p148)))⟩

end Lantern.ARM64.SlotsRoom
