import LanternProofs.RISCV64.lantern_merkle_add.EvenPrefix
import LanternProofs.RISCV64.lantern_merkle_add.Hash

/-! Place the three pointer arguments and enter the physically linked SHA wrapper. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

private abbrev arg0 : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 2#5))
private abbrev arg1 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 24#8))
private abbrev arg2 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 16#8))

set_option linter.unusedSimpArgs false in
private theorem decArgs (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x850a#16).run s = .ok arg0 s ∧
    (ext_decode_compressed 0x108c#16).run s = .ok arg1 s ∧
    (ext_decode_compressed 0x0090#16).run s = .ok arg2 s := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
      run_currentlyEnabled_zca s hm])

def setupEvents (e : Env) (sp : Addr) : List Event :=
  [⟨caller e + 0x82#64, sp, [], none⟩, ⟨caller e + 0x84#64, sp, [], none⟩,
    ⟨caller e + 0x86#64, sp, [], none⟩, ⟨caller e + 0x88#64, sp, [], none⟩,
    ⟨caller e + 0x8c#64, sp, [], some e.base⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 550000 in
theorem setupCall {e : Env} {m a} (hr : RunEnv e m a) (start : SailMachine) (s : CPU)
    (board : ScalarBoard start) (agree : StateAgrees ramWindowPred start s)
    (load : CallerLoaded (caller e) e.base s.mem) (pc : s.pc = caller e + 0x82#64) :
    ∃ next u, ScalarBoard next ∧ StateAgrees ramWindowPred next u ∧
      u.pc = e.base ∧ u.reg 1#5 = caller e + 0x90#64 ∧ u.reg 2#5 = s.reg 2#5 ∧
      u.reg 10#5 = s.reg 2#5 ∧ u.reg 11#5 = s.reg 2#5 + 96#64 ∧
      u.reg 12#5 = s.reg 2#5 + 64#64 ∧ u.mem = s.mem ∧
      (∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → u.reg r = s.reg r) ∧
      (∀ mf sf evs, SailWalk e.textBytes (SHA e) e.base next u mf sf evs →
        SailWalk e.textBytes (SHA e) e.base start s mf sf (setupEvents e (s.reg 2#5) ++ evs)) := by
  let s0 := cpuPut (cpuAdvance s 2) 10#5 (s.reg 2#5)
  have eq0 : s0 = cpuStep s arg0 := rfl
  obtain ⟨m0, ran0, b0, a0⟩ := step_rvc_gpr board agree hr.callerPlaced hr.callerEven load 0x82 pc
    (by decide) (by decide) (by decide) 0x850a#16 rfl (by decide) arg0 (decArgs start board.misa).1
    (.Make_instruction_R (.RTYPE (.Regidx 2#5, .Regidx 0#5, .Regidx 10#5, .ADD))) 10#5 (s.reg 2#5) rfl
    (by simpa [CPU.reg] using exec_RTYPE (setNextPC start (cpuAdvance s 2).pc) s (agree.regs.next _) 2#5 0#5 10#5 .ADD)
  have pc0 : s0.pc = caller e + 0x84#64 := by
    dsimp only [s0]; rw [cpuPut_pc, cpuAdvance_pc, pc, BitVec.add_assoc]; rfl
  have sp0 : s0.reg 2#5 = s.reg 2#5 := by dsimp only [s0]; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
  have mem0 : s0.mem = s.mem := rfl
  let s1 := cpuPut (cpuAdvance s0 2) 11#5 (s0.reg 2#5 + 96#64)
  have eq1 : s1 = cpuStep s0 arg1 := rfl
  obtain ⟨m1, ran1, b1, a1⟩ := step_rvc_gpr b0 a0 hr.callerPlaced hr.callerEven (mem0 ▸ load) 0x84 pc0
    (by decide) (by decide) (by decide) 0x108c#16 rfl (by decide) arg1 (decArgs m0 b0.misa).2.1
    (.Make_instruction_I (.ITYPE (0x060#12, .Regidx 2#5, .Regidx 11#5, .ADDI))) 11#5
    (s0.reg 2#5 + 96#64) rfl
    (exec_ITYPE (setNextPC m0 (cpuAdvance s0 2).pc) s0 (a0.regs.next _) 0x060#12 2#5 11#5 .ADDI)
  have pc1 : s1.pc = caller e + 0x86#64 := by
    dsimp only [s1]; rw [cpuPut_pc, cpuAdvance_pc, pc0, BitVec.add_assoc]; rfl
  have sp1 : s1.reg 2#5 = s.reg 2#5 := by dsimp only [s1]; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, sp0]
  have mem1 : s1.mem = s.mem := rfl
  let s2 := cpuPut (cpuAdvance s1 2) 12#5 (s1.reg 2#5 + 64#64)
  have eq2 : s2 = cpuStep s1 arg2 := rfl
  obtain ⟨m2, ran2, b2, a2⟩ := step_rvc_gpr b1 a1 hr.callerPlaced hr.callerEven (mem1 ▸ load) 0x86 pc1
    (by decide) (by decide) (by decide) 0x0090#16 rfl (by decide) arg2 (decArgs m1 b1.misa).2.2
    (.Make_instruction_I (.ITYPE (0x040#12, .Regidx 2#5, .Regidx 12#5, .ADDI))) 12#5
    (s1.reg 2#5 + 64#64) rfl
    (exec_ITYPE (setNextPC m1 (cpuAdvance s1 2).pc) s1 (a1.regs.next _) 0x040#12 2#5 12#5 .ADDI)
  have pc2 : s2.pc = caller e + 0x88#64 := by
    dsimp only [s2]; rw [cpuPut_pc, cpuAdvance_pc, pc1, BitVec.add_assoc]; rfl
  have sp2 : s2.reg 2#5 = s.reg 2#5 := by dsimp only [s2]; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, sp1]
  have mem2 : s2.mem = s.mem := rfl
  have hBaseEven : e.base.toNat % 2 = 0 := by have := hr.layout.baseAligned; omega
  obtain ⟨m3, m4, ran3, ran4, b4, a3, a4⟩ :=
    stepShortCall (caller e) e.base m2 s2 b2 a2 (hr.placed.offset (by have := hr.layout.cryptoAfterEntry; omega))
      hr.callerEven hBaseEven (mem2 ▸ load) pc2 hr.layout.callEncodes
  let disp := displacement (caller e) e.base
  let ui : instruction := .Make_instruction_U (.UTYPE (upper disp, .Regidx 1#5, .AUIPC))
  let ji : instruction := .Make_instruction_J (.JALR (lower disp, .Regidx 1#5, .Regidx 1#5))
  let s3 := cpuStep s2 ui
  let s4 := cpuPut { s2 with pc := e.base } 1#5 (caller e + 0x90#64)
  have pc3 : s3.pc = caller e + 0x8c#64 := by
    dsimp only [s3, ui, cpuStep]; rw [cpuPut_pc, cpuAdvance_pc, pc2, BitVec.add_assoc]; rfl
  have sp3 : s3.reg 2#5 = s.reg 2#5 := by
    dsimp only [s3, ui, cpuStep]; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, sp2]
  have target : (s3.reg 1#5 + (lower disp).signExtend 64) &&& (~~~1#64) = e.base := by
    dsimp only [s3, ui, cpuStep]
    rw [cpuPut_reg_eq (by decide), pc2, BitVec.add_assoc]
    exact shortTarget (caller e + 0x88#64) e.base (by
      rw [BitVec.getLsbD, Nat.testBit_zero, hBaseEven]; rfl) hr.layout.callEncodes
  have eq4 : s4 = cpuStep s3 ji := by
    have nextpc : (cpuAdvance s3 4).pc = caller e + 0x90#64 := by rw [cpuAdvance_pc, pc3, BitVec.add_assoc]; rfl
    dsimp only [s4, ji, cpuStep]
    rw [target, nextpc]
    simp [s3, ui, cpuStep, cpuPut, cpuAdvance, writeRegCpu]
    funext r
    by_cases h : r = 1#5 <;> simp [h]
  have s4keep (r : Reg) (h : r ≠ 1#5) : s4.reg r = s2.reg r := by
    dsimp only [s4]; rw [cpuPut_reg_ne h]; rfl
  have ne (off : Nat) (h : off < 272) : caller e + BitVec.ofNat 64 off ≠ e.base := hr.notShort off h
  refine ⟨m4, s4, b4, a4, by dsimp only [s4]; rw [cpuPut_pc], ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · dsimp only [s4]; rw [cpuPut_reg_eq (by decide)]
  · rw [s4keep _ (by decide), sp2]
  · rw [s4keep 10#5 (by decide)]
    dsimp only [s2, s1, s0]
    simp only [cpuPut_reg_ne (show (10#5 : Reg) ≠ 12#5 by decide),
      cpuPut_reg_ne (show (10#5 : Reg) ≠ 11#5 by decide), cpuAdvance_reg, cpuPut_reg_eq (show (10#5 : Reg) ≠ 0#5 by decide)]
  · rw [s4keep 11#5 (by decide)]
    dsimp only [s2]; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    dsimp only [s1]; rw [cpuPut_reg_eq (by decide), sp0]
  · rw [s4keep 12#5 (by decide)]
    dsimp only [s2]; rw [cpuPut_reg_eq (by decide), sp1]
  · intro r hR h0 h1 h2
    rw [s4keep r hR]; dsimp only [s2, s1, s0]
    simp only [cpuPut_reg_ne h0, cpuPut_reg_ne h1, cpuPut_reg_ne h2, cpuAdvance_reg]
  · intro mf sf evs tail
    have ru : stepScalar.run m2 = .ok (some ui) m3 := ran3
    have rj : stepScalar.run m3 = .ok (some ji) m4 := ran4
    have uEv : mkEvent s2 ui = ⟨caller e + 0x88#64, s.reg 2#5, [], none⟩ := by
      simp only [mkEvent, instrAccesses, pc2, sp2, ui]
    have jEv : mkEvent s3 ji = ⟨caller e + 0x8c#64, s.reg 2#5, [], some e.base⟩ := by
      simp only [mkEvent, instrAccesses, pc3, sp3, ji, target]
    have walked := SailWalk.step' (pc ▸ ne 0x82 (by decide)) ran0 rfl eq0 a0
      (SailWalk.step' (pc0 ▸ ne 0x84 (by decide)) ran1 rfl eq1 a1
        (SailWalk.step' (pc1 ▸ ne 0x86 (by decide)) ran2 rfl eq2 a2
          (SailWalk.step' (pc2 ▸ ne 0x88 (by decide)) ru rfl (show s3 = cpuStep s2 ui from rfl) a3
            (SailWalk.step' (pc3 ▸ ne 0x8c (by decide)) rj rfl eq4 a4 tail))))
    simp only [uEv, jEv] at walked
    simpa only [setupEvents, mkEvent, instrAccesses, arg0, arg1, arg2,
      pc, pc0, pc1, sp0, sp1, List.cons_append, List.nil_append] using walked

end Lantern.Proofs.RISCV64.lantern_merkle_add
