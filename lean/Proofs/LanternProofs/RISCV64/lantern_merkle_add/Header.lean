import LanternProofs.RISCV64.lantern_merkle_add.Setup

/-! Read the carry bit and retire the physical branch. -/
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

abbrev i_andi_t0_s2  : instruction := .Make_instruction_I (.ITYPE (0x001#12, .Regidx 18#5, .Regidx 5#5, .ANDI))
abbrev i_bnez_t0_116  : instruction := .Make_instruction_B (.BTYPE (0x074#13, .Regidx 0#5, .Regidx 5#5, .BNE))

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_batch2 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00197293#32).run s = .ok i_andi_t0_s2 s ∧
    (ext_decode 0x06029a63#32).run s = .ok i_bnez_t0_116 s := by
  refine ⟨?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, encdec_sop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

private theorem step_bnez_t0 {base short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base 274) (hbase8 : base.toNat % 2 = 0)
    (hload : CallerLoaded base short s.mem) (hpc : s.pc = base + BitVec.ofNat 64 0x54) :
    ∃ m', stepScalar.run m = .ok (some i_bnez_t0_116) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i_bnez_t0_116) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) (rfl : fixedWordAt 0x54 = 0x06029a63#32) rfl
  have hev : ((0x074#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 5#5 0#5 0x074#13 hev hmod2
  have hz : s.reg 0#5 = 0#64 := rfl
  simp only [hz] at hexec
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s agree board 4 i_bnez_t0_116
    (decide (s.reg 5#5 ≠ 0#64)) (s.pc + (0x074#13 : BitVec 13).signExtend 64)
    (by by_cases hc : s.reg 5#5 ≠ 0#64 <;> simp [hc] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i_bnez_t0_116
    (dec32_batch2 m board.privilege board.security).2 hret, hb', ?_⟩
  simpa only [cpuStep, hz, decide_eq_true_eq] using hag'

def loopHeaderEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 208#64
  [ { pc := base + BitVec.ofNat 64 0x50, sp := sp1, accesses := [], target := none },
    { pc := base + BitVec.ofNat 64 0x54, sp := sp1, accesses := [], target := none } ]

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem step_loop_header {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {lvl size : Nat} {node : Root} {ms : SailMachine} {s : CPU}
    (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms s)
    (hlp : LoopState e m a lvl size node s) (hsz_lt : size < 2 ^ 64) :
    ∃ m' s', ScalarBoard m' ∧ StateAgrees ramWindowPred m' s' ∧
      s'.pc = caller e + BitVec.ofNat 64 (if size % 2 = 1 then 0xc8 else 0x58) ∧
      s'.reg 2#5 = e.cpu.reg 2#5 - 208#64 ∧
      s'.reg 9#5 = addr a.tree ∧
      s'.reg 18#5 = BitVec.ofNat 64 size ∧
      s'.reg 19#5 = BitVec.ofNat 64 lvl ∧
      (∀ r, r ≠ 5#5 → s'.reg r = s.reg r) ∧
      s'.mem = s.mem ∧
      CallerLoaded (caller e) e.base s'.mem ∧
      (∀ mf sf evsTail, SailWalk e.textBytes (SHA e) e.base m' s' mf sf evsTail →
        SailWalk e.textBytes (SHA e) e.base ms s mf sf (loopHeaderEvents (caller e) (e.cpu.reg 2#5) ++ evsTail)) := by
  have hplaced := hr.callerPlaced
  have hbase8 := hr.callerEven
  have hne_sha := hr.notShort
  have hadd4 (k : Nat) : (caller e + BitVec.ofNat 64 k) + 4#64 = caller e + BitVec.ofNat 64 (k + 4) := by
    rw [BitVec.add_assoc, show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
  -- 0x50: andi t0(5), s2(18), 1
  obtain ⟨m1, hs0, hb1, hag1⟩ := step_base_gpr hb hag hplaced hbase8 hlp.loaded 0x50 hlp.pc (by decide) (by decide) (by decide)
    0x00197293#32 rfl rfl i_andi_t0_s2 (dec32_batch2 ms hb.privilege hb.security).1 5#5
    (s.reg 18#5 &&& (0x001#12 : BitVec 12).signExtend 64)
    (exec_ITYPE (setNextPC ms (cpuAdvance s 4).pc) s (hag.regs.next _) 0x001#12 18#5 5#5 .ANDI)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep s i_andi_t0_s2 := ⟨_, rfl⟩
  have hcpu1 : s1 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 18#5 &&& (0x001#12 : BitVec 12).signExtend 64) := by rw [hs1_def]; rfl
  rw [← hcpu1] at hag1
  have hs1_pc : s1.pc = caller e + BitVec.ofNat 64 0x54 := by
    rw [hs1_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hlp.pc, hadd4]
  have hs1_t0 : s1.reg 5#5 = BitVec.ofNat 64 (size % 2) := by
    rw [hs1_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hlp.s2,
      show (0x001#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
      Nat.and_one_is_mod]
    rw [Nat.mod_eq_of_lt (by omega : size % 2 < 2 ^ 64)]
  have hs1_reg : ∀ r, r ≠ 5#5 → s1.reg r = s.reg r := fun r hr5 => by
    rw [hs1_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hr5, cpuAdvance_reg]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem]
  have hev0 : mkEvent s i_andi_t0_s2 = { pc := caller e + BitVec.ofNat 64 0x50, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hlp.pc, hlp.sp]
  -- 0x54: bnez t0(5), +78
  obtain ⟨m2, hs1, hb2, hag2⟩ := step_bnez_t0 hb1 hag1 hplaced hbase8 (hs1_mem ▸ hlp.loaded) hs1_pc
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 i_bnez_t0_116 := ⟨_, rfl⟩
  rw [← hs2_def] at hag2
  have hcond : (s1.reg 5#5 ≠ 0#64) ↔ (size % 2 = 1) := by
    rw [hs1_t0]
    have hm2 : size % 2 = 0 ∨ size % 2 = 1 := by omega
    rcases hm2 with h | h <;> simp [h]
  have hs2_pc : s2.pc = caller e + BitVec.ofNat 64 (if size % 2 = 1 then 0xc8 else 0x58) := by
    rw [hs2_def]; dsimp only [cpuStep]
    have hz : s1.reg 0#5 = 0#64 := rfl
    rw [hz]
    by_cases hp : size % 2 = 1
    · have ht : s1.reg 5#5 ≠ 0#64 := hcond.mpr hp
      rw [ite_eq_left_iff.mpr (fun h => absurd ht h), ite_eq_left_iff.mpr (fun h => absurd hp h),
        hs1_pc, BitVec.add_assoc, show (0x074#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 116 from rfl, bv_ofNat_add]
    · have hf_c : ¬(s1.reg 5#5 ≠ 0#64) := fun h => hp (hcond.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hf_c), ite_eq_right_iff.mpr (fun h => absurd h hp)]
      dsimp only [cpuAdvance]; rw [hs1_pc, hadd4]
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_def]; dsimp only [cpuStep]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; dsimp only [cpuStep]; exact hs1_mem
  have hev1 : mkEvent s1 i_bnez_t0_116 = { pc := caller e + BitVec.ofNat 64 0x54, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs1_pc, hs1_reg 2#5 (by decide), hlp.sp]
  refine ⟨m2, s2, hb2, hag2, hs2_pc, ?_, ?_, ?_, ?_, ?_, hs2_mem, hs2_mem ▸ hlp.loaded, fun mf sf evsTail htail => ?_⟩
  · rw [hs2_reg, hs1_reg 2#5 (by decide), hlp.sp]
  · rw [hs2_reg, hs1_reg 9#5 (by decide), hlp.s1]
  · rw [hs2_reg, hs1_reg 18#5 (by decide), hlp.s2]
  · rw [hs2_reg, hs1_reg 19#5 (by decide), hlp.s3]
  · intro r hr5; rw [hs2_reg, hs1_reg r hr5]
  · have w0 := SailWalk.step' (by rw [hlp.pc]; exact hne_sha 0x50 (by decide)) hs0 rfl hs1_def hag1
      (SailWalk.step' (by rw [hs1_pc]; exact hne_sha 0x54 (by decide)) hs1 rfl hs2_def hag2 htail)
    simpa only [loopHeaderEvents, hev0, hev1, List.cons_append, List.nil_append] using w0

end Lantern.Proofs.RISCV64.lantern_merkle_add
