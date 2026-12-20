import LanternProofs.ARM64.StorePrune.Prepare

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


theorem op27 (ha : Admitted e m a) (h : At e 27 s)
    (flag : Prop) [Decidable flag] (test : get s 22 = 0 ↔ flag) :
    ∃ t, At e (if flag then 111 else 28) t ∧ Segment e s t [ev e 27] ∧
      (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let t := s.setPC (atPC e (if flag then 111 else 28))
  have dest : atPC e 27 + addr (4*84) = atPC e 111 := by unfold atPC;rw [BitVec.add_assoc];rfl
  have code : inst e 27 = .cbz .W64 false (r 22) (addr (4*84)) := by unfold inst;cases e.pr <;> rfl
  have cpu : e.env.prog.evalInst (.cbz .W64 false (r 22) (addr (4*84))) s = t := by
    change (if get s 22 == 0 then s.setPC (s.pc+addr (4*84)) else s.advancePC) = _
    simp only [beq_iff_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.ready.pc,dest]
    · simp only [t,yes,ite_false];exact congrArg s.setPC (forward h.ready.pc)
  have ready : Ready e (if flag then 111 else 28) t := ⟨rfl,h.ready.running,h.ready.stable⟩
  exact ⟨t,h.change ready rfl rfl rfl,
    one ha h.ready (by decide) code rfl rfl cpu (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩),fun _ => rfl,rfl⟩

theorem op111 (ha : Admitted e m a) (h : At e 111 s) :
    ∃ t, At e 112 t ∧ Segment e s t [ev e 111] ∧
      get t 0 = 33 ∧ (∀ g, g < 31 → g ≠ 0 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=movZ 0 33) (by unfold inst;cases e.pr <;> rfl) rfl rfl 0 (by decide)
    (33) (movZStep _ _ 0 33) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op38 (ha : Admitted e m a) (h : At e 38 s) :
    ∃ t, At e 39 t ∧ Segment e s t [ev e 38] ∧
      get t 24 = 0 ∧ (∀ g, g < 31 → g ≠ 24 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=movZ 24 0) (by unfold inst;cases e.pr <;> rfl) rfl rfl 24 (by decide)
    (0) (movZStep _ _ 24 0) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op39 (ha : Admitted e m a) (h : At e 39 s) :
    ∃ t, At e 40 t ∧ Segment e s t [ev e 39] ∧
      get t 25 = 0 ∧ (∀ g, g < 31 → g ≠ 25 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=movZ 25 0) (by unfold inst;cases e.pr <;> rfl) rfl rfl 25 (by decide)
    (0) (movZStep _ _ 25 0) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

end Lantern.Proofs.ARM64.StorePrune
