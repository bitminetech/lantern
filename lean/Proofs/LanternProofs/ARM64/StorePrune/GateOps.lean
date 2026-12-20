import LanternProofs.ARM64.StorePrune.Basic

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

theorem At.change (h : At e i s) (r : Ready e j t)
    (mem : t.mem = s.mem) (sp : t.sp = s.sp) (g : get t 18 = get s 18) : At e j t :=
  ⟨r,sp.trans h.sp,by unfold Secured;rw [mem];exact h.saved,g.trans h.k18⟩


theorem op7 (ha : Admitted e m a) (h : At e 7 s) :
    ∃ t, At e 8 t ∧ Segment e s t [ev e 7] ∧
      get t 19 = get s 0 ∧ (∀ g, g < 31 → g ≠ 19 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=mv 19 0) (by unfold inst;cases e.pr <;> rfl) rfl rfl 19 (by decide)
    (get s 0) (mvStep _ _ 19 0) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op8 (ha : Admitted e m a) (h : At e 8 s) (r : Read a p)
    (loc : get s 19 + addr 272 = addr p) :
    ∃ t, At e 9 t ∧ Segment e s t [ev e 8 (rd p 8)] ∧
      get t 21 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 21 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 21 19 272
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op9 (ha : Admitted e m a) (h : At e 9 s) (r : Read a p)
    (loc : get s 1 + addr 0 = addr p) :
    ∃ t, At e 10 t ∧ Segment e s t [ev e 9 (rd p 8)] ∧
      get t 9 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 9 1 0
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op10 (ha : Admitted e m a) (h : At e 10 s) :
    ∃ t, At e 11 t ∧ Segment e s t [ev e 10] ∧
      get t 10 = get s 21 <<< (3 : Nat) ∧ (∀ g, g < 31 → g ≠ 10 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=.bitfield .W64 .UBFM (r 10) (r 21) 61 60) (by unfold inst;cases e.pr <;> rfl) rfl rfl 10 (by decide)
    (get s 21 <<< (3 : Nat)) (by rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op11 (ha : Admitted e m a) (h : At e 11 s) :
    ∃ t, At e 12 t ∧ Segment e s t [ev e 11] ∧
      get t 11 = get s 10 + 24 ∧ (∀ g, g < 31 → g ≠ 11 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=immOp .ADD 11 10 24) (by unfold inst;cases e.pr <;> rfl) rfl rfl 11 (by decide)
    (get s 10 + 24) (by simp [immOp,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op12 (ha : Admitted e m a) (h : At e 12 s) :
    ∃ t, At e 13 t ∧ Segment e s t [ev e 12] ∧
      get t 12 = 0 ∧ (∀ g, g < 31 → g ≠ 12 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=movZ 12 0) (by unfold inst;cases e.pr <;> rfl) rfl rfl 12 (by decide)
    (0) (movZStep _ _ 12 0) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op13 (ha : Admitted e m a) (h : At e 13 s) (zero : get s 12 = 0) :
    ∃ t, At e 14 t ∧ Segment e s t [ev e 13] ∧
      get t 12 = 1048576 ∧ (∀ g, g < 31 → g ≠ 12 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=highRoom) (by unfold inst;cases e.pr <;> rfl) rfl rfl 12 (by decide)
    (1048576) (highStep _ _ zero) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op14 (ha : Admitted e m a) (h : At e 14 s) :
    ∃ t, At e 15 t ∧ Segment e s t [ev e 14] ∧
      get t 11 = get s 11 + get s 12 ∧ (∀ g, g < 31 → g ≠ 11 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=regOp .ADD (r 11) (r 11) (r 12)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 11 (by decide)
    (get s 11 + get s 12) (addRegStep _ _ 11 11 12) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op119 (ha : Admitted e m a) (h : At e 119 s) :
    ∃ t, At e 120 t ∧ Segment e s t [ev e 119] ∧
      get t 0 = 1 ∧ (∀ g, g < 31 → g ≠ 0 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=movZ 0 1) (by unfold inst;cases e.pr <;> rfl) rfl rfl 0 (by decide)
    (1) (movZStep _ _ 0 1) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

end Lantern.Proofs.ARM64.StorePrune
