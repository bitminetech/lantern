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

theorem blockLimit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → steps < cap → (backend e m a).atLimit h steps z s →
    ∃ t, (if steps ≤ z.row.limit then (backend e m a).atEnd h steps z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.limit a h .arm64) := by
  intro s h steps z rs cur bound hs
  let s84 := s
  obtain ⟨h84,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨s88,h88,p84,v84,k84,m84⟩ := readAt ha he h84 (by decide) 10 5 32 (by decide) rfl
    (cur.tableWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 32) (z.row.limit) (cur.loaded.limit)
  let s92 := flags s88 (addr (z.row.limit)) (addr (steps))
  have h92 : Ready e m a 23 s92 := h88.flags _ _
  have p88 := one (t:=s92) ha h88 (by decide) (show (ops e a)[22]! = regOp .SUBS .xzr (r 10) (r 1) from rfl) rfl rfl
    (by rw [cmpStep,v84,((k84 1 (by decide) (by decide)).trans arg5)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  by_cases ok : steps ≤ z.row.limit
  · simp only [ite_eq_left ok]
    let s96 := s92.advancePC
    have h96 : Ready e m a 24 s96 := h92.inc
    have p92 := one (t:=s96) ha h92 (by decide) (show (ops e a)[23]! = .bCond .CC (200) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s92.pstate = false from (condCC (addr (z.row.limit)) (addr (steps))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (cur.loaded.limit ▸ SaturatingSub.u64At_lt m _),addrNat (bound)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
    have k92 : ∀ d, get s96 d = get s92 d := fun d => getPc s92 d _
    have m92 : s96.mem = s92.mem := memPC s92 _
    exact ⟨s96,⟨h96,
        ((k92 0).trans ((k84 0 (by decide) (by decide)).trans arg0)),
        ((k92 4).trans ((k84 4 (by decide) (by decide)).trans arg1)),
        ((k92 5).trans ((k84 5 (by decide) (by decide)).trans arg2)),
        ((k92 9).trans ((k84 9 (by decide) (by decide)).trans arg3)),
        ((k92 6).trans ((k84 6 (by decide) (by decide)).trans arg4)),
        ((k92 1).trans ((k84 1 (by decide) (by decide)).trans arg5)),
        ((k92 7).trans ((k84 7 (by decide) (by decide)).trans arg6)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m92.trans m84)).trans mem⟩,
      (p84.join (p88.join p92))⟩
  · simp only [ite_eq_right ok]
    let s292 := s92.setPC (s92.pc+(200))
    have h292 : Ready e m a 73 s292 := h92.hop (200) (j:=73) rfl
    have p92 := one (t:=s292) ha h92 (by decide) (show (ops e a)[23]! = .bCond .CC (200) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s92.pstate = true from (condCC (addr (z.row.limit)) (addr (steps))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (cur.loaded.limit ▸ SaturatingSub.u64At_lt m _),addrNat (bound)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
    have k92 : ∀ d, get s292 d = get s92 d := fun d => getPc s92 d _
    have m92 : s292.mem = s92.mem := memPC s92 _
    exact ⟨s292,⟨h292,
        (congrArg (fun b : Arm64.Memory => b.read8) (m92.trans m84)).trans mem⟩,
      (p84.join (p88.join p92))⟩

end Lantern.ARM64.SlotsRoom
