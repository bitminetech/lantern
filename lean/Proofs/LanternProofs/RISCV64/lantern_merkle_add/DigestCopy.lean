import LanternProofs.RISCV64.lantern_merkle_add.CallSetup

/-! Move the disjoint SHA output into the next carry's right half. -/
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

private abbrev setT1 : instruction :=
  .Make_instruction_I (.ITYPE (0x040#12, .Regidx 2#5, .Regidx 6#5, .ADDI))

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem decodePointers (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x02010293#32).run s = .ok i_addi_t0_sp32 s ∧
    (ext_decode 0x04010313#32).run s = .ok setT1 s := by
  refine ⟨?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, Sail.BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, encdec_sop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

def digestEvents (e : Env) (sp : Addr) : List Event :=
  [⟨caller e + 0x90#64, sp, [], none⟩, ⟨caller e + 0x94#64, sp, [], none⟩] ++
    copy32Events (caller e) sp (sp + 64#64) (sp + 32#64) 0x98

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem copyDigest {e : Env} {m a} (hr : RunEnv e m a) (start : SailMachine) (s : CPU)
    (board : ScalarBoard start) (agree : StateAgrees ramWindowPred start s)
    (load : CallerLoaded (caller e) e.base s.mem)
    (pc : s.pc = caller e + 0x90#64) (sp : s.reg 2#5 = e.cpu.reg 2#5 - 208#64)
    (node : Root) (result : HoldsRoot s.mem ((s.reg 2#5).toNat + 64) node) :
    ∃ next u, ScalarBoard next ∧ StateAgrees ramWindowPred next u ∧ u.pc = caller e + 0xb8#64 ∧
      CallerLoaded (caller e) e.base u.mem ∧ HoldsRoot u.mem ((s.reg 2#5).toNat + 32) node ∧
      (∀ p, ¬Within ((s.reg 2#5).toNat + 32) 32 p → u.mem p = s.mem p) ∧
      (∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 16#5 → r ≠ 17#5 → u.reg r = s.reg r) ∧
      (∀ mf sf evs, SailWalk e.textBytes (SHA e) e.base next u mf sf evs →
        SailWalk e.textBytes (SHA e) e.base start s mf sf (digestEvents e (s.reg 2#5) ++ evs)) := by
  let s0 := cpuPut (cpuAdvance s 4) 5#5 (s.reg 2#5 + 32#64)
  have eq0 : s0 = cpuStep s i_addi_t0_sp32 := rfl
  obtain ⟨m0, ran0, b0, a0⟩ := step_base_gpr board agree hr.callerPlaced hr.callerEven load 0x90 pc
    (by decide) (by decide) (by decide) 0x02010293#32 rfl rfl i_addi_t0_sp32
    (decodePointers start board.privilege board.security).1 5#5 (s.reg 2#5 + 32#64)
    (exec_ITYPE (setNextPC start (cpuAdvance s 4).pc) s (agree.regs.next _) 0x020#12 2#5 5#5 .ADDI)
  have pc0 : s0.pc = caller e + 0x94#64 := by
    dsimp only [s0]; rw [cpuPut_pc, cpuAdvance_pc, pc, BitVec.add_assoc]; rfl
  have sp0 : s0.reg 2#5 = s.reg 2#5 := by dsimp only [s0]; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
  have mem0 : s0.mem = s.mem := rfl
  let s1 := cpuPut (cpuAdvance s0 4) 6#5 (s0.reg 2#5 + 64#64)
  have eq1 : s1 = cpuStep s0 setT1 := rfl
  obtain ⟨m1, ran1, b1, a1⟩ := step_base_gpr b0 a0 hr.callerPlaced hr.callerEven (mem0 ▸ load) 0x94 pc0
    (by decide) (by decide) (by decide) 0x04010313#32 rfl rfl setT1
    (decodePointers m0 b0.privilege b0.security).2 6#5 (s0.reg 2#5 + 64#64)
    (exec_ITYPE (setNextPC m0 (cpuAdvance s0 4).pc) s0 (a0.regs.next _) 0x040#12 2#5 6#5 .ADDI)
  have pc1 : s1.pc = caller e + 0x98#64 := by
    dsimp only [s1]; rw [cpuPut_pc, cpuAdvance_pc, pc0, BitVec.add_assoc]; rfl
  have preKeep (r : Reg) (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) : s1.reg r = s.reg r := by
    dsimp only [s1, s0]; rw [cpuPut_reg_ne h6, cpuAdvance_reg, cpuPut_reg_ne h5, cpuAdvance_reg]
  have sp1 := preKeep 2#5 (by decide) (by decide)
  have mem1 : s1.mem = s.mem := rfl
  have dest : s1.reg 5#5 = s.reg 2#5 + 32#64 := by
    dsimp only [s1, s0]; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, cpuPut_reg_eq (by decide)]
  have src : s1.reg 6#5 = s.reg 2#5 + 64#64 := by
    dsimp only [s1]; rw [cpuPut_reg_eq (by decide), sp0]
  have toAddr (off : Nat) : s.reg 2#5 + BitVec.ofNat 64 off = addr ((s.reg 2#5).toNat + off) := by
    unfold addr; rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have stk := runEnv_stackRAM hr
  have hsNat : (s.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 208 := by
    rw [sp]
    simpa using stack_sub_add_toNat (e.cpu.reg 2#5) 208 0 (by omega) (by decide)
  obtain ⟨next, u, bu, au, walked, pcu, regs, lu, dig, mem⟩ :=
    step_copy32 b1 a1 hr.callerPlaced hr.callerEven (mem1 ▸ load) 0x98 pc1
      (by decide) (by decide) (by decide) (fun k h => hr.notShort _ h) 6#5 5#5
      ((s.reg 2#5).toNat + 64) ((s.reg 2#5).toNat + 32)
      (src.trans (toAddr 64)) (dest.trans (toAddr 32))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Fits; omega)
      (by rw [hsNat]; have h : (e.cpu.reg 2#5).toNat % 16 = 0 := hr.hadm.spAligned; omega)
      (by rw [sp]; exact stack_sub_ramWin hr (off := 64) (len := 32) (by decide) (by decide))
      (by unfold Fits; omega)
      (by rw [hsNat]; have h : (e.cpu.reg 2#5).toNat % 16 = 0 := hr.hadm.spAligned; omega)
      (by rw [sp]; exact stack_sub_ramWin hr (off := 32) (len := 32) (by decide) (by decide))
      (by unfold Apart; omega)
      (by rw [sp]; exact sp1_range_apart_code hr (off := 32) (len := 32) (by decide))
      node (mem1 ▸ result)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun m hp hs => (decEven32 m hp hs).2.1)
      (fun m hp hs => (decEven32 m hp hs).2.2.1)
      (fun m hp hs => (decEven32 m hp hs).2.2.2.2.2.1)
      (fun m hp hs => (decEven32 m hp hs).2.2.2.2.2.2.1)
      (fun m hp hs => (decEven32 m hp hs).2.2.2.1)
      (fun m hp hs => (decEven32 m hp hs).2.2.2.2.1)
      (fun m hp hs => (decEven32 m hp hs).2.2.2.2.2.2.2.1)
      (fun m hp hs => (decEven32 m hp hs).2.2.2.2.2.2.2.2)
  refine ⟨next, u, bu, au, pcu, lu, dig, mem, fun r h5 h6 h16 h17 => (regs r h16 h17).trans (preKeep r h5 h6), ?_⟩
  intro mf sf evs rest
  have w := SailWalk.step' (pc ▸ hr.notShort 0x90 (by decide)) ran0 rfl eq0 a0
    (SailWalk.step' (pc0 ▸ hr.notShort 0x94 (by decide)) ran1 rfl eq1 a1 (walked mf sf evs rest))
  change SailWalk e.textBytes (SHA e) e.base start s mf sf (_ :: _ :: (copy32Events (caller e) (s1.reg 2#5) _ _ 0x98 ++ evs)) at w
  simpa only [digestEvents, mkEvent, instrAccesses, pc, pc0, sp0, sp1, ← toAddr 64, ← toAddr 32,
    List.cons_append, List.nil_append] using w

end Lantern.Proofs.RISCV64.lantern_merkle_add
