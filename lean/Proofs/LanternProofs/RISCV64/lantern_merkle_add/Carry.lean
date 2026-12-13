import LanternProofs.RISCV64.lantern_merkle_add.CallSetup

/-! Shift the carry and continue or retire the physical exit jump. -/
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

abbrev i_srli_s2_1   : instruction := .Make_instruction_S (.SHIFTIOP (0x01#6, .Regidx 18#5, .Regidx 18#5, .SRLI))
abbrev i_addi_s3_1   : instruction := .Make_instruction_C (.C_ADDI (0x01#6, .Regidx 19#5))
abbrev i_li_t0_40    : instruction := .Make_instruction_I (.ITYPE (0x028#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
abbrev i_bltu_s3_t0  : instruction := .Make_instruction_B (.BTYPE (0x1f8e#13, .Regidx 5#5, .Regidx 19#5, .BLTU))
abbrev i_j_46        : instruction := .Make_instruction_C (.C_J 0x017#11)

set_option linter.unusedSimpArgs false in
private theorem decTail16 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x0985#16).run s = .ok i_addi_s3_1 s ∧
    (ext_decode_compressed 0xa03d#16).run s = .ok i_j_46 s := by
  refine ⟨?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem decTail32 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00195913#32).run s = .ok i_srli_s2_1 s ∧
    (ext_decode 0x02800293#32).run s = .ok i_li_t0_40 s ∧
    (ext_decode 0xf859e7e3#32).run s = .ok i_bltu_s3_t0 s := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, encdec_sop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])


private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem step_bltu_s3_t0 {base short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base 274) (hbase8 : base.toNat % 2 = 0)
    (hload : CallerLoaded base short s.mem) (hpc : s.pc = base + BitVec.ofNat 64 0xc2) :
    ∃ m', stepScalar.run m = .ok (some i_bltu_s3_t0) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i_bltu_s3_t0) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) (rfl : fixedWordAt 0xc2 = 0xf859e7e3#32) rfl
  have hadd2 : (s.pc + (0x1f8e#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
    have him2 : ((0x1f8e#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
    rw [BitVec.toNat_add]; omega
  have hal : Sail.BitVec.access (s.pc + (0x1f8e#13 : BitVec 13).signExtend 64) 0 = 0#1 :=
    access0_of_mod2 hadd2
  have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)).bare 0x1f8e#13 5#5 19#5
    (by simpa [cpuAdvance_pc] using hal)
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s agree board 4 i_bltu_s3_t0
    (decide ((s.reg 19#5).toNat < (s.reg 5#5).toNat)) (s.pc + (0x1f8e#13 : BitVec 13).signExtend 64)
    (by by_cases hc : (s.reg 19#5).toNat < (s.reg 5#5).toNat <;> simp [hc] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i_bltu_s3_t0
    (decTail32 m board.privilege board.security).2.2 hret, hb', ?_⟩
  simpa only [cpuStep, decide_eq_true_eq] using hag'

private theorem step_c_j_46 {base short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base 274) (hbase8 : base.toNat % 2 = 0)
    (hload : CallerLoaded base short s.mem) (hpc : s.pc = base + BitVec.ofNat 64 0xc6) :
    ∃ m', stepScalar.run m = .ok (some i_j_46) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i_j_46) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) (rfl : fixedHalfAt 0xc6 = 0xa03d#16) rfl
  let target := s.pc + ((0x017#11 : BitVec 11) +++ 0#1).signExtend 64
  have hev : (((0x017#11 : BitVec 11) +++ 0#1).signExtend 21).signExtend 64 = ((0x017#11 : BitVec 11) +++ 0#1).signExtend 64 := rfl
  have hexec := run_JAL (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 0#5
    (((0x017#11 : BitVec 11) +++ 0#1).signExtend 21) (cpuAdvance s 2).pc (lookup_setNextPC m _)
    (by decide) hmod2
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s agree board 2 i_j_46
    (.Make_instruction_J (.JAL ((((0x017#11 : BitVec 11) +++ 0#1).signExtend 21), .Regidx 0#5)))
    target rfl (by simpa only [hev] using hexec)
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i_j_46
    (decTail16 m board.misa).2 hret, hb', ?_⟩
  simpa only [cpuStep, target] using hag'

def carryEvents (e : Env) (sp : Addr) (lvl : Nat) : List Event :=
  [⟨caller e + 0xb8#64, sp, [], none⟩, ⟨caller e + 0xbc#64, sp, [], none⟩,
    ⟨caller e + 0xbe#64, sp, [], none⟩, ⟨caller e + 0xc2#64, sp, [], none⟩] ++
  if lvl + 1 < MERKLE_DEPTH then [] else [⟨caller e + 0xc6#64, sp, [], none⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 550000 in
theorem runCarry {e : Env} {m a} (hr : RunEnv e m a) (m1 : SailMachine) (s1 : CPU)
    (hb1 : ScalarBoard m1) (hag1 : StateAgrees ramWindowPred m1 s1)
    (hs1_ld : CallerLoaded (caller e) e.base s1.mem)
    (hs1_pc : s1.pc = caller e + BitVec.ofNat 64 0xb8)
    (size lvl : Nat) (hsz_lt : size < 2 ^ 64) (hLevel : lvl < MERKLE_DEPTH)
    (hs1_s2 : s1.reg 18#5 = BitVec.ofNat 64 size) (hs1_s3 : s1.reg 19#5 = BitVec.ofNat 64 lvl) :
    ∃ next u, ScalarBoard next ∧ StateAgrees ramWindowPred next u ∧
      u.pc = caller e + BitVec.ofNat 64 (if lvl + 1 < MERKLE_DEPTH then 0x50 else 0xf4) ∧
      u.reg 18#5 = BitVec.ofNat 64 (size / 2) ∧ u.reg 19#5 = BitVec.ofNat 64 (lvl + 1) ∧
      (∀ r, r ≠ 5#5 → r ≠ 18#5 → r ≠ 19#5 → u.reg r = s1.reg r) ∧ u.mem = s1.mem ∧
      (∀ mf sf evs, SailWalk e.textBytes (SHA e) e.base next u mf sf evs →
        SailWalk e.textBytes (SHA e) e.base m1 s1 mf sf (carryEvents e (s1.reg 2#5) lvl ++ evs)) := by
  have hplaced := hr.callerPlaced
  have hbase8 := hr.callerEven
  have hadd2 (k : Nat) : (caller e + BitVec.ofNat 64 k) + 2#64 = caller e + BitVec.ofNat 64 (k + 2) := by
    rw [BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  have hadd4 (k : Nat) : (caller e + BitVec.ofNat 64 k) + 4#64 = caller e + BitVec.ofNat 64 (k + 4) := by
    rw [BitVec.add_assoc, show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  -- 0xb8: srli s2(18), s2(18), 1
  obtain ⟨m2, hs1, hb2, hag2⟩ := step_base_gpr hb1 hag1 hplaced hbase8 hs1_ld 0xb8 hs1_pc (by decide) (by decide) (by decide)
    0x00195913#32 rfl rfl i_srli_s2_1 (decTail32 m1 hb1.privilege hb1.security).1 18#5
    (s1.reg 18#5 >>> (0x01#6 : BitVec 6).toNat)
    (by simpa [CPU.reg] using exec_SHIFTIOP (setNextPC m1 (cpuAdvance s1 4).pc) s1 (hag1.regs.next _) 0x01#6 18#5 18#5 .SRLI)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 i_srli_s2_1 := ⟨_, rfl⟩
  have hcpu2 : s2 = cpuPut (cpuAdvance s1 4) 18#5 (s1.reg 18#5 >>> (0x01#6 : BitVec 6).toNat) := by rw [hs2_def]; rfl
  rw [← hcpu2] at hag2
  have hs2_pc : s2.pc = caller e + BitVec.ofNat 64 0xbc := by
    rw [hs2_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, hadd4]
  have hs2_s2 : s2.reg 18#5 = BitVec.ofNat 64 (size / 2) := by
    rw [hs2_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs1_s2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt,
      show (0x01#6 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [Nat.mod_eq_of_lt (by omega : size / 2 < 2 ^ 64)]
  have hs2_reg : ∀ r, r ≠ 18#5 → s2.reg r = s1.reg r := fun r hr18 => by
    rw [hs2_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hr18, cpuAdvance_reg]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem]
  have hev_8c : mkEvent s1 i_srli_s2_1 = { pc := caller e + BitVec.ofNat 64 0xb8, sp := s1.reg 2#5, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs1_pc]
  -- 0xbc: c.addi s3(19), 1
  have hstep2 : ∃ m', stepScalar.run m2 = .ok (some i_addi_s3_1) m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuStep s2 i_addi_s3_1) := by
    have hsp := step_rvc_gpr hb2 hag2 hplaced hbase8 (hs2_mem ▸ hs1_ld) 0xbc hs2_pc (by decide) (by decide) (by decide)
      0x0985#16 rfl (by decide) i_addi_s3_1 (decTail16 m2 hb2.misa).1
      (.Make_instruction_I (.ITYPE (0x001#12, .Regidx 19#5, .Regidx 19#5, .ADDI))) 19#5
      (s2.reg 19#5 + (0x001#12 : BitVec 12).signExtend 64) rfl
      (exec_ITYPE (setNextPC m2 (cpuAdvance s2 2).pc) s2 (hag2.regs.next _) 0x001#12 19#5 19#5 .ADDI)
    simpa only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = (0x001#12 : BitVec 12).signExtend 64 from rfl] using hsp
  obtain ⟨m3, hs2, hb3, hag3⟩ := hstep2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 i_addi_s3_1 := ⟨_, rfl⟩
  rw [← hs3_def] at hag3
  have hs3_pc : s3.pc = caller e + BitVec.ofNat 64 0xbe := by
    rw [hs3_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, hadd2]
  have hs3_s3 : s3.reg 19#5 = BitVec.ofNat 64 (lvl + 1) := by
    rw [hs3_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs2_reg 19#5 (by decide), hs1_s3,
      show (0x01#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 1 from rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hs3_reg : ∀ r, r ≠ 19#5 → s3.reg r = s2.reg r := fun r hr19 => by
    rw [hs3_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hr19, cpuAdvance_reg]
  have hs3_mem : s3.mem = s1.mem := by rw [hs3_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs2_sp : s2.reg 2#5 = s1.reg 2#5 := by rw [hs2_reg 2#5 (by decide)]
  have hev_90 : mkEvent s2 i_addi_s3_1 = { pc := caller e + BitVec.ofNat 64 0xbc, sp := s1.reg 2#5, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs2_pc, hs2_sp]
  -- 0xbe: li t0(5), 40
  obtain ⟨m4, hs3, hb4, hag4⟩ := step_base_gpr hb3 hag3 hplaced hbase8 (hs3_mem ▸ hs1_ld) 0xbe hs3_pc (by decide) (by decide) (by decide)
    0x02800293#32 rfl rfl i_li_t0_40 (decTail32 m3 hb3.privilege hb3.security).2.1 5#5
    (s3.reg 0#5 + (0x028#12 : BitVec 12).signExtend 64)
    (exec_ITYPE (setNextPC m3 (cpuAdvance s3 4).pc) s3 (hag3.regs.next _) 0x028#12 0#5 5#5 .ADDI)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 i_li_t0_40 := ⟨_, rfl⟩
  have hcpu4 : s4 = cpuPut (cpuAdvance s3 4) 5#5 (s3.reg 0#5 + (0x028#12 : BitVec 12).signExtend 64) := by rw [hs4_def]; rfl
  rw [← hcpu4] at hag4
  have hs4_pc : s4.pc = caller e + BitVec.ofNat 64 0xc2 := by
    rw [hs4_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, hadd4]
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 40 := by
    rw [hs4_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide)]; rfl
  have hs4_reg : ∀ r, r ≠ 5#5 → s4.reg r = s3.reg r := fun r hr5 => by
    rw [hs4_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hr5, cpuAdvance_reg]
  have hs4_mem : s4.mem = s1.mem := by rw [hs4_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs3_sp : s3.reg 2#5 = s1.reg 2#5 := by rw [hs3_reg 2#5 (by decide), hs2_sp]
  have hev_92 : mkEvent s3 i_li_t0_40 = { pc := caller e + BitVec.ofNat 64 0xbe, sp := s1.reg 2#5, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs3_pc, hs3_sp]
  -- 0xc2: bltu s3(19), t0(5), -76
  obtain ⟨m5, hs4, hb5, hag5⟩ := step_bltu_s3_t0 hb4 hag4 hplaced hbase8 (hs4_mem ▸ hs1_ld) hs4_pc
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 i_bltu_s3_t0 := ⟨_, rfl⟩
  rw [← hs5_def] at hag5
  have hs4_s3 : s4.reg 19#5 = BitVec.ofNat 64 (lvl + 1) := by rw [hs4_reg 19#5 (by decide), hs3_s3]
  have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by rw [hs5_def]; dsimp only [cpuStep]; rfl
  have hs5_mem : s5.mem = s1.mem := by rw [hs5_def]; dsimp only [cpuStep]; exact hs4_mem
  have hs4_sp : s4.reg 2#5 = s1.reg 2#5 := by rw [hs4_reg 2#5 (by decide), hs3_sp]
  have hev_96 : mkEvent s4 i_bltu_s3_t0 = { pc := caller e + BitVec.ofNat 64 0xc2, sp := s1.reg 2#5, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs4_pc, hs4_sp]
  have hs5_pc_cond : (s4.reg 19#5).toNat < (s4.reg 5#5).toNat ↔ lvl + 1 < 40 := by
    rw [hs4_s3, hs4_t0]
    have hl40 : lvl + 1 ≤ 40 := by unfold MERKLE_DEPTH at hLevel; omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lvl + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64)]
  have reg5 (r : Reg) (h5 : r ≠ 5#5) (h18 : r ≠ 18#5) (h19 : r ≠ 19#5) :
      s5.reg r = s1.reg r := by rw [hs5_reg, hs4_reg r h5, hs3_reg r h19, hs2_reg r h18]
  have value2 : s5.reg 18#5 = BitVec.ofNat 64 (size / 2) := by
    rw [hs5_reg, hs4_reg _ (by decide), hs3_reg _ (by decide), hs2_s2]
  have value3 : s5.reg 19#5 = BitVec.ofNat 64 (lvl + 1) := by rw [hs5_reg, hs4_s3]
  have walk (mf sf l) (rest : SailWalk e.textBytes (SHA e) e.base m5 s5 mf sf l) :=
    SailWalk.step' (hs1_pc ▸ hr.notShort 0xb8 (by decide)) hs1 rfl hs2_def hag2
      (SailWalk.step' (hs2_pc ▸ hr.notShort 0xbc (by decide)) hs2 rfl hs3_def hag3
        (SailWalk.step' (hs3_pc ▸ hr.notShort 0xbe (by decide)) hs3 rfl hs4_def hag4
          (SailWalk.step' (hs4_pc ▸ hr.notShort 0xc2 (by decide)) hs4 rfl hs5_def hag5 rest)))
  by_cases take : lvl + 1 < MERKLE_DEPTH
  · have pc5 : s5.pc = caller e + BitVec.ofNat 64 0x50 := by
      rw [hs5_def]; dsimp only [cpuStep]
      rw [ite_eq_left (hs5_pc_cond.mpr take), hs4_pc]
      rw [BitVec.add_assoc]
      rfl
    refine ⟨m5, s5, hb5, hag5, by simpa only [ite_eq_left take] using pc5,
      value2, value3, reg5, hs5_mem, fun mf sf evs rest => ?_⟩
    simpa only [carryEvents, ite_eq_left take, List.nil_append, List.cons_append,
      hev_8c, hev_90, hev_92, hev_96] using walk mf sf evs rest
  · have pc5 : s5.pc = caller e + BitVec.ofNat 64 0xc6 := by
      rw [hs5_def]; dsimp only [cpuStep]
      rw [ite_eq_right (mt hs5_pc_cond.mp take), cpuAdvance_pc, hs4_pc, hadd4]
    obtain ⟨m6, ran, b6, g6⟩ := step_c_j_46 hb5 hag5 hplaced hbase8 (hs5_mem ▸ hs1_ld) pc5
    let s6 := cpuStep s5 i_j_46
    have pc6 : s6.pc = caller e + BitVec.ofNat 64 0xf4 := by
      dsimp only [s6, cpuStep]
      rw [pc5]
      rw [BitVec.add_assoc]
      rfl
    have evt : mkEvent s5 i_j_46 = ⟨caller e + 0xc6#64, s1.reg 2#5, [], none⟩ := by
      simp only [mkEvent, instrAccesses, pc5, reg5 2#5 (by decide) (by decide) (by decide)]
    refine ⟨m6, s6, b6, g6, by simpa only [ite_eq_right take] using pc6, value2, value3, reg5,
      hs5_mem, fun mf sf evs rest => ?_⟩
    have next := SailWalk.step' (pc5 ▸ hr.notShort 0xc6 (by decide)) ran rfl rfl g6 rest
    simpa only [carryEvents, ite_eq_right take, List.nil_append, List.cons_append,
      hev_8c, hev_90, hev_92, hev_96, evt] using walk mf sf _ next

end Lantern.Proofs.RISCV64.lantern_merkle_add
