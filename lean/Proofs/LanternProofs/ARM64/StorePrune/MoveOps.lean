import LanternProofs.ARM64.StorePrune.Compare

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


theorem op66 (ha : Admitted e m a) (h : At e 66 s) :
    ∃ t, At e 67 t ∧ Segment e s t [ev e 66] ∧
      get t 10 = get s 23 + get s 24 * get s 26 ∧ (∀ g, g < 31 → g ≠ 10 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=.dataProc3 .W64 .MADD (r 10) (r 24) (r 26) (r 23)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 10 (by decide)
    (get s 23 + get s 24 * get s 26) (by rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op67 (ha : Admitted e m a) (h : At e 67 s) :
    ∃ t, At e 68 t ∧ Segment e s t [ev e 67] ∧
      get t 11 = get s 23 + get s 9 * get s 26 ∧ (∀ g, g < 31 → g ≠ 11 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=.dataProc3 .W64 .MADD (r 11) (r 9) (r 26) (r 23)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 11 (by decide)
    (get s 23 + get s 9 * get s 26) (by rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op68 (ha : Admitted e m a) (h : At e 68 s) :
    ∃ t, At e 69 t ∧ Segment e s t [ev e 68] ∧
      get t 13 = addr missing ∧ (∀ g, g < 31 → g ≠ 13 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=.moveWide .W64 .MOVN (r 13) 0 0) (by unfold inst;cases e.pr <;> rfl) rfl rfl 13 (by decide)
    (addr missing) (by rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op69 (ha : Admitted e m a) (h : At e 69 s)
    (flag : Prop) [Decidable flag] (test : (get s 24 = get s 22) ↔ flag) :
    ∃ t, At e (if flag then 73 else 71) t ∧
      Segment e s t [ev e 69,ev e 70] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 24) (~~~get s 22) true).2).advancePC
  have op : inst e 69 = regOp .SUBS .xzr (r 24) (r 22) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 69) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 70 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .EQ u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 24) (~~~get s 22) true).2.z = true ↔ _
    simp [subZ,BitVec.sub_eq_iff_eq_add]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .EQ (12) (j:=73)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op71 (ha : Admitted e m a) (h : At e 71 s) (r : Read a p)
    (loc : get s 10 + addr 80 = addr p) :
    ∃ t, At e 72 t ∧ Segment e s t [ev e 71 (rd p 8)] ∧
      get t 12 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 12 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 12 10 80
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op72 (ha : Admitted e m a) (h : At e 72 s) (r : Read a p)
    (loc : get s 20 + (get s 12 <<< (3 : Nat)) = addr p) :
    ∃ t, At e 73 t ∧ Segment e s t [ev e 72 (rd p 8)] ∧
      get t 13 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 13 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readIdx ha h.ready (by decide) 13 12
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op73 (ha : Admitted e m a) (h : At e 73 s) (r : Read a p)
    (loc : get s 10 + addr 264 = addr p) :
    ∃ t, At e 74 t ∧ Segment e s t [ev e 73 (rd p 8)] ∧
      get t 12 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 12 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 12 10 264
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op74 (ha : Admitted e m a) (h : At e 74 s)
    (flag : Prop) [Decidable flag] (test : (get s 12 = addr missing) ↔ flag) :
    ∃ t, At e (if flag then 77 else 76) t ∧
      Segment e s t [ev e 74,ev e 75] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 12) 1 false).2).advancePC
  have op : inst e 74 = .addSubImm .W64 .ADDS .xzr (r 12) 1 false := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (by rfl)
    (x:=ev e 74) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 75 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .EQ u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 12) 1 false).2.z = true ↔ _
    change ((AddWithCarry64 (get s 12) 1 false).1 == 0) = true ↔ _
    rw [addWithCarry64_false_res,beq_iff_eq,← BitVec.eq_sub_iff_add_eq];rfl
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .EQ (8) (j:=77)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op76 (ha : Admitted e m a) (h : At e 76 s) (r : Read a p)
    (loc : get s 20 + (get s 12 <<< (3 : Nat)) = addr p) :
    ∃ t, At e 77 t ∧ Segment e s t [ev e 76 (rd p 8)] ∧
      get t 12 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 12 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readIdx ha h.ready (by decide) 12 12
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op77 (ha : Admitted e m a) (h : At e 77 s)
    (flag : Prop) [Decidable flag] (test : (get s 10 = get s 11) ↔ flag) :
    ∃ t, At e (if flag then 86 else 79) t ∧
      Segment e s t [ev e 77,ev e 78] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 10) (~~~get s 11) true).2).advancePC
  have op : inst e 77 = regOp .SUBS .xzr (r 10) (r 11) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 77) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 78 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .EQ u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 10) (~~~get s 11) true).2.z = true ↔ _
    simp [subZ,BitVec.sub_eq_iff_eq_add]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .EQ (32) (j:=86)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op79 (ha : Admitted e m a) (h : At e 79 s) :
    ∃ t, At e 80 t ∧ Segment e s t [ev e 79] ∧
      get t 14 = (if e.pr = .mainnet then 72 else 41) ∧ (∀ g, g < 31 → g ≠ 14 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=movZ 14 (if e.pr = .mainnet then 72 else 41)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 14 (by decide)
    ((if e.pr = .mainnet then 72 else 41)) (by cases e.pr <;> rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op80 (ha : Admitted e m a) (h : At e 80 s) :
    ∃ t, At e 81 t ∧ Segment e s t [ev e 80] ∧
      get t 15 = get s 10 ∧ (∀ g, g < 31 → g ≠ 15 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=mv 15 10) (by unfold inst;cases e.pr <;> rfl) rfl rfl 15 (by decide)
    (get s 10) (mvStep _ _ 15 10) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op81 (ha : Admitted e m a) (h : At e 81 s) :
    ∃ t, At e 82 t ∧ Segment e s t [ev e 81] ∧
      get t 16 = get s 11 ∧ (∀ g, g < 31 → g ≠ 16 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=mv 16 11) (by unfold inst;cases e.pr <;> rfl) rfl rfl 16 (by decide)
    (get s 11) (mvStep _ _ 16 11) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op86 (ha : Admitted e m a) (h : At e 86 s) (r : Write a p)
    (loc : get s 11 + 80 = addr p) (bound : k < 2^64) (val : get s 13 = addr k) :
    ∃ t : State, At e 87 t ∧ Segment e s t [ev e 86 (wr p 8)] ∧
      (∀ g, get t g = get s g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨t,rt,l,w,g,st⟩ := dataWrite ha h.ready (by decide) h.sp r.fit (canStore ha h r)
    (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) 13 11 80 (by unfold inst;cases e.pr <;> rfl) loc bound val
  exact ⟨t,⟨rt,st.trans h.sp,fun _ hj => keepFrame ha h r w hj,(g 18).trans h.k18⟩,l,g,w⟩

theorem op87 (ha : Admitted e m a) (h : At e 87 s) (r : Write a p)
    (loc : get s 11 + 264 = addr p) (bound : k < 2^64) (val : get s 12 = addr k) :
    ∃ t : State, At e 88 t ∧ Segment e s t [ev e 87 (wr p 8)] ∧
      (∀ g, get t g = get s g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨t,rt,l,w,g,st⟩ := dataWrite ha h.ready (by decide) h.sp r.fit (canStore ha h r)
    (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) 12 11 264 (by unfold inst;cases e.pr <;> rfl) loc bound val
  exact ⟨t,⟨rt,st.trans h.sp,fun _ hj => keepFrame ha h r w hj,(g 18).trans h.k18⟩,l,g,w⟩

end Lantern.Proofs.ARM64.StorePrune
