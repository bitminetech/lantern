import LanternProofs.ARM64.StorePrune.Vote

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


theorem op42 (ha : Admitted e m a) (h : At e 42 s) :
    ∃ t, At e 43 t ∧ Segment e s t [ev e 42] ∧
      get t 9 = addr missing ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=.moveWide .W64 .MOVN (r 9) 0 0) (by unfold inst;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    (addr missing) (by rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op46 (ha : Admitted e m a) (h : At e 46 s) :
    ∃ t, At e 47 t ∧ Segment e s t [ev e 46] ∧
      get t 10 = get s 23 + get s 24 * get s 26 ∧ (∀ g, g < 31 → g ≠ 10 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=.dataProc3 .W64 .MADD (r 10) (r 24) (r 26) (r 23)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 10 (by decide)
    (get s 23 + get s 24 * get s 26) (by rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op47 (ha : Admitted e m a) (h : At e 47 s) (r : Read a p)
    (loc : get s 10 + addr 80 = addr p) :
    ∃ t, At e 48 t ∧ Segment e s t [ev e 47 (rd p 8)] ∧
      get t 11 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 11 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 11 10 80
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op48 (ha : Admitted e m a) (h : At e 48 s)
    (flag : Prop) [Decidable flag] (test : (get s 11 = addr missing) ↔ flag) :
    ∃ t, At e (if flag then 57 else 50) t ∧
      Segment e s t [ev e 48,ev e 49] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 11) 1 false).2).advancePC
  have op : inst e 48 = .addSubImm .W64 .ADDS .xzr (r 11) 1 false := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (by rfl)
    (x:=ev e 48) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 49 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .EQ u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 11) 1 false).2.z = true ↔ _
    change ((AddWithCarry64 (get s 11) 1 false).1 == 0) = true ↔ _
    rw [addWithCarry64_false_res,beq_iff_eq,← BitVec.eq_sub_iff_add_eq];rfl
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .EQ (32) (j:=57)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op50 (ha : Admitted e m a) (h : At e 50 s)
    (flag : Prop) [Decidable flag] (test : ((get s 11).toNat < (get s 22).toNat) ↔ flag) :
    ∃ t, At e (if flag then 57 else 52) t ∧
      Segment e s t [ev e 50,ev e 51] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 11) (~~~get s 22) true).2).advancePC
  have op : inst e 50 = regOp .SUBS .xzr (r 11) (r 22) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 50) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 51 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .CC u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (!(AddWithCarry64 (get s 11) (~~~get s 22) true).2.c) = true ↔ _
    rw [subC]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .CC (24) (j:=57)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op52 (ha : Admitted e m a) (h : At e 52 s) (r : Read a p)
    (loc : get s 20 + (get s 11 <<< (3 : Nat)) = addr p) :
    ∃ t, At e 53 t ∧ Segment e s t [ev e 52 (rd p 8)] ∧
      get t 12 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 12 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readIdx ha h.ready (by decide) 12 11
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op53 (ha : Admitted e m a) (h : At e 53 s)
    (flag : Prop) [Decidable flag] (test : (get s 12 = addr missing) ↔ flag) :
    ∃ t, At e (if flag then 57 else 55) t ∧
      Segment e s t [ev e 53,ev e 54] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 12) 1 false).2).advancePC
  have op : inst e 53 = .addSubImm .W64 .ADDS .xzr (r 12) 1 false := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (by rfl)
    (x:=ev e 53) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 54 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .EQ u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 12) 1 false).2.z = true ↔ _
    change ((AddWithCarry64 (get s 12) 1 false).1 == 0) = true ↔ _
    rw [addWithCarry64_false_res,beq_iff_eq,← BitVec.eq_sub_iff_add_eq];rfl
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .EQ (12) (j:=57)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op55 (ha : Admitted e m a) (h : At e 55 s) :
    ∃ t, At e 56 t ∧ Segment e s t [ev e 55] ∧
      get t 9 = get s 25 ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=mv 9 25) (by unfold inst;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    (get s 25) (mvStep _ _ 9 25) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op56 (ha : Admitted e m a) (h : At e 56 s) :
    ∃ t, At e 57 t ∧ Segment e s t [ev e 56] ∧
      get t 25 = get s 25 + 1 ∧ (∀ g, g < 31 → g ≠ 25 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=immOp .ADD 25 25 1) (by unfold inst;cases e.pr <;> rfl) rfl rfl 25 (by decide)
    (get s 25 + 1) (by simp [immOp,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op58 (ha : Admitted e m a) (h : At e 58 s) :
    ∃ t, At e 59 t ∧ Segment e s t [ev e 58] ∧
      get t 24 = get s 24 + 1 ∧ (∀ g, g < 31 → g ≠ 24 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=immOp .ADD 24 24 1) (by unfold inst;cases e.pr <;> rfl) rfl rfl 24 (by decide)
    (get s 24 + 1) (by simp [immOp,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op63 (ha : Admitted e m a) (h : At e 63 s) (r : Read a p)
    (loc : get s 20 + (get s 24 <<< (3 : Nat)) = addr p) :
    ∃ t, At e 64 t ∧ Segment e s t [ev e 63 (rd p 8)] ∧
      get t 9 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readIdx ha h.ready (by decide) 9 24
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op64 (ha : Admitted e m a) (h : At e 64 s)
    (flag : Prop) [Decidable flag] (test : (get s 9 = addr missing) ↔ flag) :
    ∃ t, At e (if flag then 88 else 66) t ∧
      Segment e s t [ev e 64,ev e 65] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 9) 1 false).2).advancePC
  have op : inst e 64 = .addSubImm .W64 .ADDS .xzr (r 9) 1 false := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (by rfl)
    (x:=ev e 64) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 65 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .EQ u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 9) 1 false).2.z = true ↔ _
    change ((AddWithCarry64 (get s 9) 1 false).1 == 0) = true ↔ _
    rw [addWithCarry64_false_res,beq_iff_eq,← BitVec.eq_sub_iff_add_eq];rfl
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .EQ (92) (j:=88)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op88 (ha : Admitted e m a) (h : At e 88 s) :
    ∃ t, At e 89 t ∧ Segment e s t [ev e 88] ∧
      get t 24 = get s 24 + 1 ∧ (∀ g, g < 31 → g ≠ 24 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=immOp .ADD 24 24 1) (by unfold inst;cases e.pr <;> rfl) rfl rfl 24 (by decide)
    (get s 24 + 1) (by simp [immOp,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

end Lantern.Proofs.ARM64.StorePrune
