import LanternProofs.ARM64.StorePrune.Scan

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


theorem op40 (ha : Admitted e m a) (h : At e 40 s)
    (flag : Prop) [Decidable flag] (test : ((get s 21).toNat ≤ (get s 24).toNat) ↔ flag) :
    ∃ t, At e (if flag then 60 else 42) t ∧
      Segment e s t [ev e 40,ev e 41] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 24) (~~~get s 21) true).2).advancePC
  have op : inst e 40 = regOp .SUBS .xzr (r 24) (r 21) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 40) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 41 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .CS u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 24) (~~~get s 21) true).2.c = true ↔ _
    rw [subC,decide_eq_true_eq]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .CS (76) (j:=60)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op61 (ha : Admitted e m a) (h : At e 61 s)
    (flag : Prop) [Decidable flag] (test : ((get s 21).toNat ≤ (get s 24).toNat) ↔ flag) :
    ∃ t, At e (if flag then 90 else 63) t ∧
      Segment e s t [ev e 61,ev e 62] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 24) (~~~get s 21) true).2).advancePC
  have op : inst e 61 = regOp .SUBS .xzr (r 24) (r 21) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 61) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 62 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .CS u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (AddWithCarry64 (get s 24) (~~~get s 21) true).2.c = true ↔ _
    rw [subC,decide_eq_true_eq]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .CS (112) (j:=90)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

theorem op60 (ha : Admitted e m a) (h : At e 60 s) :
    ∃ t, At e 61 t ∧ Segment e s t [ev e 60] ∧
      get t 24 = get s 22 ∧ (∀ g, g < 31 → g ≠ 24 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=mv 24 22) (by unfold inst;cases e.pr <;> rfl) rfl rfl 24 (by decide)
    (get s 22) (mvStep _ _ 24 22) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op90 (ha : Admitted e m a) (h : At e 90 s) (r : Read a p)
    (loc : get s 19 + addr 280 = addr p) :
    ∃ t, At e 91 t ∧ Segment e s t [ev e 90 (rd p 8)] ∧
      get t 9 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 9 19 280
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op91 (ha : Admitted e m a) (h : At e 91 s) (r : Read a p)
    (loc : get s 19 + addr 288 = addr p) :
    ∃ t, At e 92 t ∧ Segment e s t [ev e 91 (rd p 8)] ∧
      get t 10 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 10 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 10 19 288
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op92 (ha : Admitted e m a) (h : At e 92 s) :
    ∃ t, At e 93 t ∧ Segment e s t [ev e 92] ∧
      get t 9 = get s 19 + get s 9 ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=regOp .ADD (r 9) (r 19) (r 9)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    (get s 19 + get s 9) (addRegStep _ _ 9 19 9) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

end Lantern.Proofs.ARM64.StorePrune
