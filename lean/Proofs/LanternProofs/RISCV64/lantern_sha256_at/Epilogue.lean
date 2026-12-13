import LanternProofs.RISCV64.lantern_sha256_at.Exec

/-! Retire the shared scalar wrapper epilogue after checking the saved return slot. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.Sha256At
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_sha256_at.Decode
open Lantern.Proofs.RISCV64.lantern_sha256_at.Steps

structure ReadyToReturn (e : Env) (ms : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard ms
  agrees : StateAgrees ramWindowPred ms s
  loaded : CodeLoaded e.base e.textBytes s.mem
  pc : s.pc = e.base + 50#64
  sp : s.reg 2#5 = stackSlot e
  savedRA : read64Mem s.mem (stackSlot e) = e.cpu.reg 1#5
  pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 →
    s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)

def epilogueEvents (e : Env) : List Event :=
  [⟨e.base + 50#64, stackSlot e, [⟨false, stackSlot e, 8⟩], none⟩,
   ⟨e.base + 52#64, stackSlot e, [], none⟩,
   ⟨e.base + 54#64, e.cpu.reg 2#5, [], none⟩]

theorem pres_not_ra_or_status {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    (BitVec.ofNat 5 r : Reg) ≠ 1#5 ∧ (BitVec.ofNat 5 r : Reg) ≠ 10#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem runEpilogue {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a)
    {ms : SailMachine} {s : CPU} (ready : ReadyToReturn e ms s) :
    ∃ f : Final, SailWalk e.base (shaAddress e) e.textBytes ms s f.sail f.cpu (epilogueEvents e) ∧
      Returned e f ∧ f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10#5 = s.reg 10#5 := by
  have p := placed h
  have base8 := h.fixed.2.2.2.1
  have ne (off : Nat) (ho : off < 64) : e.base + BitVec.ofNat 64 off ≠ shaAddress e :=
    caller_ne_sha p ready.loaded.room off ho
  have c0 := ready.pc
  obtain ⟨m1, x1, hb1, ag1, hs1⟩ := step_32 ready.board ready.agrees p base8 ready.loaded c0
    (by rw [ready.sp]; exact slotRAM h) (by rw [ready.sp]; exact slotAlign h)
  let s1 := cpuStep s i32
  change StateAgrees ramWindowPred m1 s1 at ag1
  have e1 : s1 = cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 0#64)) := rfl
  have pc1 : s1.pc = e.base + 52#64 := by
    rw [e1, cpuPut_pc, cpuAdvance_pc, c0, BitVec.add_assoc]; rfl
  have ra1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [e1, cpuPut_reg_eq _ _ (by decide), ready.sp, BitVec.add_zero, ready.savedRA]
  have g1 (r : Reg) (hr : r ≠ 1#5) : s1.reg r = s.reg r :=
    e1 ▸ cpuPut_reg_ne _ _ r hr _
  have sp1 : s1.reg 2#5 = stackSlot e := (g1 _ (by decide)).trans ready.sp
  have mem1 : s1.mem = s.mem := by rw [e1, cpuPut_mem, cpuAdvance_mem]
  obtain ⟨m2, x2, hb2, ag2, hs2⟩ := step_34 hb1 ag1 p base8 (by rw [mem1]; exact ready.loaded) pc1
  let s2 := cpuStep s1 i34
  change StateAgrees ramWindowPred m2 s2 at ag2
  have e2 : s2 = cpuPut (cpuAdvance s1 2) 2#5 (s1.reg 2#5 + 16#64) := rfl
  have pc2 : s2.pc = e.base + 54#64 := by
    rw [e2, cpuPut_pc, cpuAdvance_pc, pc1, BitVec.add_assoc]; rfl
  have g2 (r : Reg) (hr : r ≠ 2#5) : s2.reg r = s1.reg r :=
    e2 ▸ cpuPut_reg_ne _ _ r hr _
  have ra2 : s2.reg 1#5 = e.cpu.reg 1#5 := (g2 _ (by decide)).trans ra1
  have sp2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [e2, cpuPut_reg_eq _ _ (by decide), sp1, stackSlot, BitVec.sub_add_cancel]
  have mem2 : s2.mem = s.mem := by rw [e2, cpuPut_mem, cpuAdvance_mem, mem1]
  obtain ⟨m3, x3, hb3, ag3, hs3⟩ := step_36 hb2 ag2 p base8 (by rw [mem2]; exact ready.loaded) pc2
    (by rw [ra2]; exact h.valid.raEven)
  let s3 := cpuStep s2 i36
  change StateAgrees ramWindowPred m3 s3 at ag3
  have pc3 : s3.pc = e.cpu.reg 1#5 := ra2
  refine ⟨⟨m3,s3⟩, ?_, ⟨pc3, ?_⟩, ra2, mem2,
    (g2 _ (by decide)).trans (g1 _ (by decide))⟩
  · have ev0 : mkEvent s i32 = ⟨e.base + 50#64, stackSlot e, [⟨false, stackSlot e, 8⟩], none⟩ := by
      change Event.mk s.pc (s.reg 2#5) [⟨false, s.reg 2#5 + 0#64, 8⟩] none = _
      rw [c0, ready.sp, BitVec.add_zero]
    have ev1 : mkEvent s1 i34 = ⟨e.base + 52#64, stackSlot e, [], none⟩ := by
      change Event.mk s1.pc (s1.reg 2#5) [] none = _
      rw [pc1, sp1]
    have ev2 : mkEvent s2 i36 = ⟨e.base + 54#64, e.cpu.reg 2#5, [], none⟩ := by
      change Event.mk s2.pc (s2.reg 2#5) [] none = _
      rw [pc2, sp2]
    rw [show epilogueEvents e = [mkEvent s i32, mkEvent s1 i34, mkEvent s2 i36] from by rw [ev0, ev1, ev2]; rfl]
    exact .step (c0.symm ▸ ne 50 (by decide)) x1 (by decide) hs1 ag1
      (.step (pc1.symm ▸ ne 52 (by decide)) x2 (by decide) hs2 ag2
        (.last (pc2.symm ▸ ne 54 (by decide)) x3 (by decide) hs3 ag3))
  · intro r hr
    by_cases h2 : r = 2
    · subst r; exact sp2
    · have not2 : (BitVec.ofNat 5 r : Reg) ≠ 2#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first | contradiction | decide
      change s2.reg (BitVec.ofNat 5 r) = _
      rw [g2 _ not2, g1 _ (pres_not_ra_or_status hr).1, ready.pres r hr h2]

end Lantern.Proofs.RISCV64.lantern_sha256_at
