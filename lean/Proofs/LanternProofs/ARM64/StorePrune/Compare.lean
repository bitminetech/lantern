import LanternProofs.ARM64.StorePrune.Indexed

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

theorem takeKeep (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
    (sp : s.sp = addr (frame e)) (cc : CondCode) (o : BitVec 64) (dest : atPC e i + o = atPC e j)
    (code : inst e i = .bCond cc o) (flag : Prop) [Decidable flag]
    (test : ConditionHolds cc s.pstate = true ↔ flag) :
    ∃ t, Ready e (if flag then j else i+1) t ∧ Segment e s t [ev e i] ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ (∀ d, get t d = get s d) ∧ t.pstate = s.pstate := by
  let t := s.setPC (atPC e (if flag then j else i+1))
  have cpu : e.env.prog.evalInst (.bCond cc o) s = t := by
    change (if ConditionHolds cc s.pstate then s.setPC (s.pc+o) else s.advancePC) = _
    unfold t
    by_cases yes : flag
    · rw [ite_eq_left (test.mpr yes),ite_eq_left yes,h.pc,dest]
    · rw [ite_eq_right (mt test.mp yes),ite_eq_right yes]
      exact congrArg s.setPC (forward h.pc)
  refine ⟨t,⟨rfl,h.running,h.stable⟩,
    one ha h hi code rfl rfl cpu ?_,rfl,rfl,(fun _ => rfl),rfl⟩

  exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩


theorem op43 (ha : Admitted e m a) (h : At e 43 s)
    (flag : Prop) [Decidable flag] (test : ((get s 24).toNat < (get s 22).toNat) ↔ flag) :
    ∃ t, At e (if flag then 57 else 45) t ∧
      Segment e s t [ev e 43,ev e 44] ∧ (∀ g, get t g = get s g) ∧ t.mem = s.mem ∧ (ConditionHolds .EQ t.pstate = true ↔ get s 24 = get s 22) := by
  let u := (s.setPState (AddWithCarry64 (get s 24) (~~~get s 22) true).2).advancePC
  have op : inst e 43 = regOp .SUBS .xzr (r 24) (r 22) := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u) (cmpStep _ _ _ _)
    (x:=ev e 43) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 44 u :=
    ⟨forward (s:=s.setPState _) h.ready.pc,h.ready.running,h.ready.stable⟩
  have z : ConditionHolds .CC u.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (!(AddWithCarry64 (get s 24) (~~~get s 22) true).2.c) = true ↔ _
    rw [subC]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le]
  obtain ⟨t,r,w,mt,st,regs,hf⟩ := takeKeep ha ready (by decide) h.sp .CC (52) (j:=57)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag z
  refine ⟨t,h.change r mt st (regs 18),pre.join w,regs,mt,?_⟩
  rw [hf]
  change (AddWithCarry64 (get s 24) (~~~get s 22) true).2.z = true ↔ _
  simp [subZ,BitVec.sub_eq_iff_eq_add]

theorem op45 (ha : Admitted e m a) (h : At e 45 s)
    (flag : Prop) [Decidable flag] (test : ConditionHolds .EQ s.pstate = true ↔ flag) :
    ∃ t, At e (if flag then 55 else 46) t ∧ Segment e s t [ev e 45] ∧
      (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,r,w,mt,st,g⟩ := takeBranch ha h.ready (by decide) h.sp .EQ 40 (j:=55)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag test
  exact ⟨t,h.change r mt st (g 18),w,g,mt⟩

end Lantern.Proofs.ARM64.StorePrune
