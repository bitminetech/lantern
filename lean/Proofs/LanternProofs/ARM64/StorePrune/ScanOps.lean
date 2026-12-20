import LanternProofs.ARM64.StorePrune.Initialize

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.ARM64.lantern_app_store_slot
  (movZStep addRegStep subRegStep cmpStep subC subZ addOneStep subOneStep)

open Lantern.Proofs.ARM64.lantern_app_store_slot (subResult)

theorem op28 (ha : Admitted e m a) (h : At e 28 s) :
    ∃ t, At e 29 t ∧ Segment e s t [ev e 28] ∧
      get t 22 = get s 22 - 1 ∧ (∀ g, g < 31 → g ≠ 22 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=immOp .SUB 22 22 1) (by unfold inst;cases e.pr <;> rfl) rfl rfl 22 (by decide)
    (get s 22 - 1) (by simp [immOp,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,subResult];rw [← subResult (get s 22) 1#64];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op29 (ha : Admitted e m a) (h : At e 29 s) :
    ∃ t, At e 30 t ∧ Segment e s t [ev e 29] ∧
      get t 9 = get s 23 + get s 22 * get s 26 ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=.dataProc3 .W64 .MADD (r 9) (r 22) (r 26) (r 23)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    (get s 23 + get s 22 * get s 26) (by rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op31 (ha : Admitted e m a) (h : At e 31 s)
    (flag : Prop) [Decidable flag] (test : (¬(get s 14 = get s 10 ∧ get s 15 = get s 11)) ↔ flag) :
    ∃ t, At e (if flag then 27 else 34) t ∧
      Segment e s t [ev e 31,ev e 32,ev e 33] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 14) (~~~get s 10) true).2).advancePC
  have op : inst e 31 = regOp .SUBS .xzr (r 14) (r 10) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 31) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 32 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  let v := (u.setPState (if ConditionHolds .EQ u.pstate then (AddWithCarry64 (get u 15) (~~~get u 11) true).2
    else {n:=false,z:=false,c:=false,v:=false})).advancePC
  have code : inst e 32 = .condCompareReg .W64 true (r 15) (r 11) 0 .EQ := by unfold inst;cases e.pr <;> rfl
  have mid := one ha ready (by decide) code rfl rfl (t:=v) (by
    unfold v
    cases z : ConditionHolds .EQ u.pstate <;>
      simp only [Program.evalInst,execInstWithSvc,execCondCompare,z,Bool.false_eq_true,↓reduceIte,State.readReg,evalAddSub];rfl)
    (x:=ev e 32) (Event.mk.injEq .. |>.mpr ⟨ready.pc,h.sp,rfl,rfl⟩)
  have rv : Ready e 33 v := ⟨forward (s:=u.setPState _) ready.pc,h.ready.running,h.ready.stable⟩
  have test' : ConditionHolds .NE v.pstate = true ↔ flag := by
    apply Iff.trans _ test
    have z : ConditionHolds .EQ u.pstate = true ↔ get s 14 = get s 10 := by
      change (AddWithCarry64 (get s 14) (~~~get s 10) true).2.z = true ↔ _
      simp [subZ,BitVec.sub_eq_iff_eq_add]
    unfold v
    split
    · rename_i hz
      change (!(AddWithCarry64 (get s 15) (~~~get s 11) true).2.z) = true ↔ _
      simp [z.mp hz,subZ,BitVec.sub_eq_iff_eq_add]
    · rename_i hz
      change true = true ↔ _
      simp [mt z.mpr hz]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha rv (by decide) h.sp .NE (-24) (j:=27)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag test'
  exact ⟨t,h.change r mt st (regs 18),(pre.join mid).join w,regs,mt⟩

theorem op35 (ha : Admitted e m a) (h : At e 35 s)
    (flag : Prop) [Decidable flag] (test : (¬(get s 14 = get s 12 ∧ get s 15 = get s 13)) ↔ flag) :
    ∃ t, At e (if flag then 27 else 38) t ∧
      Segment e s t [ev e 35,ev e 36,ev e 37] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 14) (~~~get s 12) true).2).advancePC
  have op : inst e 35 = regOp .SUBS .xzr (r 14) (r 12) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 35) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 36 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  let v := (u.setPState (if ConditionHolds .EQ u.pstate then (AddWithCarry64 (get u 15) (~~~get u 13) true).2
    else {n:=false,z:=false,c:=false,v:=false})).advancePC
  have code : inst e 36 = .condCompareReg .W64 true (r 15) (r 13) 0 .EQ := by unfold inst;cases e.pr <;> rfl
  have mid := one ha ready (by decide) code rfl rfl (t:=v) (by
    unfold v
    cases z : ConditionHolds .EQ u.pstate <;>
      simp only [Program.evalInst,execInstWithSvc,execCondCompare,z,Bool.false_eq_true,↓reduceIte,State.readReg,evalAddSub];rfl)
    (x:=ev e 36) (Event.mk.injEq .. |>.mpr ⟨ready.pc,h.sp,rfl,rfl⟩)
  have rv : Ready e 37 v := ⟨forward (s:=u.setPState _) ready.pc,h.ready.running,h.ready.stable⟩
  have test' : ConditionHolds .NE v.pstate = true ↔ flag := by
    apply Iff.trans _ test
    have z : ConditionHolds .EQ u.pstate = true ↔ get s 14 = get s 12 := by
      change (AddWithCarry64 (get s 14) (~~~get s 12) true).2.z = true ↔ _
      simp [subZ,BitVec.sub_eq_iff_eq_add]
    unfold v
    split
    · rename_i hz
      change (!(AddWithCarry64 (get s 15) (~~~get s 13) true).2.z) = true ↔ _
      simp [z.mp hz,subZ,BitVec.sub_eq_iff_eq_add]
    · rename_i hz
      change true = true ↔ _
      simp [mt z.mpr hz]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha rv (by decide) h.sp .NE (-40) (j:=27)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag test'
  exact ⟨t,h.change r mt st (regs 18),(pre.join mid).join w,regs,mt⟩

end Lantern.Proofs.ARM64.StorePrune
