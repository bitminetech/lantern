import LanternProofs.ARM64.StorePrune.GateOps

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

open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep subC subZ)

theorem op15 (ha : Admitted e m a) (h : At e 15 s)
    (flag : Prop) [Decidable flag] (test : ((get s 9).toNat < (get s 11).toNat) ↔ flag) :
    ∃ t, At e (if flag then 119 else 17) t ∧
      Segment e s t [ev e 15,ev e 16] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let u := (s.setPState (AddWithCarry64 (get s 9) (~~~get s 11) true).2).advancePC
  have op : inst e 15 = regOp .SUBS .xzr (r 9) (r 11) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 15) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 16 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .CC u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (!(AddWithCarry64 (get s 9) (~~~get s 11) true).2.c) = true ↔ _
    rw [subC]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le]
  obtain ⟨t,r,w,mt,st,regs⟩ := takeBranch ha ready (by decide) h.sp .CC (412) (j:=119)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  exact ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt⟩

end Lantern.Proofs.ARM64.StorePrune
