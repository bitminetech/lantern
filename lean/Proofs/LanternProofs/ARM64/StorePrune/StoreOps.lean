import LanternProofs.ARM64.StorePrune.Write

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


theorem op93 (ha : Admitted e m a) (h : At e 93 s)
    (flag : Prop) [Decidable flag] (test : get s 10 = 0 ↔ flag) :
    ∃ t, At e (if flag then 102 else 94) t ∧ Segment e s t [ev e 93] ∧
      (∀ g, get t g = get s g) ∧ t.mem = s.mem := by
  let t := s.setPC (atPC e (if flag then 102 else 94))
  have dest : atPC e 93 + addr (4*9) = atPC e 102 := by unfold atPC;rw [BitVec.add_assoc];rfl
  have code : inst e 93 = .cbz .W64 false (r 10) (addr (4*9)) := by unfold inst;cases e.pr <;> rfl
  have cpu : e.env.prog.evalInst (.cbz .W64 false (r 10) (addr (4*9))) s = t := by
    change (if get s 10 == 0 then s.setPC (s.pc+addr (4*9)) else s.advancePC) = _
    simp only [beq_iff_eq,test]
    by_cases yes : flag
    · simp only [t,yes,ite_true,h.ready.pc,dest]
    · simp only [t,yes,ite_false];exact congrArg s.setPC (forward h.ready.pc)
  have ready : Ready e (if flag then 102 else 94) t := ⟨rfl,h.ready.running,h.ready.stable⟩
  exact ⟨t,h.change ready rfl rfl rfl,
    one ha h.ready (by decide) code rfl rfl cpu (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩),fun _ => rfl,rfl⟩

theorem op103 (ha : Admitted e m a) (h : At e 103 s) :
    ∃ t, At e 104 t ∧ Segment e s t [ev e 103] ∧
      get t 0 = 0 ∧ (∀ g, g < 31 → g ≠ 0 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=movZ 0 0) (by unfold inst;cases e.pr <;> rfl) rfl rfl 0 (by decide)
    (0) (movZStep _ _ 0 0) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op98 (ha : Admitted e m a) (h : At e 98 s) (r : Write a p)
    (loc : get s 9 + 8 = addr p) (bound : k < 2^64) (val : get s 11 = addr k) :
    ∃ t : State, At e 99 t ∧ Segment e s t [ev e 98 (wr p 8)] ∧
      (∀ g, get t g = get s g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨t,rt,l,w,g,st⟩ := dataWrite ha h.ready (by decide) h.sp r.fit (canStore ha h r)
    (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) 11 9 8 (by unfold inst;cases e.pr <;> rfl) loc bound val
  exact ⟨t,⟨rt,st.trans h.sp,fun _ hj => keepFrame ha h r w hj,(g 18).trans h.k18⟩,l,g,w⟩

theorem op102 (ha : Admitted e m a) (h : At e 102 s) (r : Write a p)
    (loc : get s 19 + 272 = addr p) (bound : k < 2^64) (val : get s 25 = addr k) :
    ∃ t : State, At e 103 t ∧ Segment e s t [ev e 102 (wr p 8)] ∧
      (∀ g, get t g = get s g) ∧ Stored (bytes s) (bytes t) p 8 k := by
  obtain ⟨t,rt,l,w,g,st⟩ := dataWrite ha h.ready (by decide) h.sp r.fit (canStore ha h r)
    (fun _ hz => ha.entry.dataApart _ (r.valid _ hz)) 25 19 272 (by unfold inst;cases e.pr <;> rfl) loc bound val
  exact ⟨t,⟨rt,st.trans h.sp,fun _ hj => keepFrame ha h r w hj,(g 18).trans h.k18⟩,l,g,w⟩

end Lantern.Proofs.ARM64.StorePrune
