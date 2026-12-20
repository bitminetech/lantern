import LanternProofs.ARM64.StorePrune.Loops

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

theorem op94 (ha : Admitted e m a) (h : At e 94 s) (r : Read a p)
    (loc : get s 9 + addr 8 = addr p) :
    ∃ t, At e 95 t ∧ Segment e s t [ev e 94 (rd p 8)] ∧
      get t 11 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 11 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 11 9 8
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op95 (ha : Admitted e m a) (h : At e 95 s)
    (flag : Prop) [Decidable flag] (test : ((get s 21).toNat ≤ (get s 11).toNat) ↔ flag) :
    ∃ t, At e (if flag then 99 else 97) t ∧
      Segment e s t [ev e 95,ev e 96] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 11) (~~~get s 21) true).2).advancePC
  have op : inst e 95 = regOp .SUBS .xzr (r 11) (r 21) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 95) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 96 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .CS u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 11) (~~~get s 21) true).2.c = true ↔ _
    rw [subC,decide_eq_true_eq]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .CS (12) (j:=99)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op99 (ha : Admitted e m a) (h : At e 99 s) :
    ∃ t, At e 100 t ∧ Segment e s t [ev e 99] ∧
      get t 9 = get s 9 + 32 ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=immOp .ADD 9 9 32) (by unfold inst;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    (get s 9 + 32) (by simp [immOp,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op100 (ha : Admitted e m a) (h : At e 100 s) :
    ∃ t, At e 101 t ∧ Segment e s t [ev e 100] ∧
      get t 10 = get s 10 - 1 ∧ (∀ g, g < 31 → g ≠ 10 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=immOp .SUB 10 10 1) (by unfold inst;cases e.pr <;> rfl) rfl rfl 10 (by decide)
    (get s 10 - 1) (by rw [← subResult (get s 10) 1];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

end Lantern.Proofs.ARM64.StorePrune
