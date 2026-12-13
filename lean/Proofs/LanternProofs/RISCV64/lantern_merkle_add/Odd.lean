import LanternProofs.RISCV64.lantern_merkle_add.Header

/-! Copy the carried node into the selected branch when the carry terminates. -/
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

abbrev i_slli_t1_s3  : instruction := .Make_instruction_S (.SHIFTIOP (0x05#6, .Regidx 19#5, .Regidx 6#5, .SLLI))
abbrev i_add_t1_s1   : instruction := .Make_instruction_C (.C_ADD (.Regidx 6#5, .Regidx 9#5))
abbrev i_addi_t1_8   : instruction := .Make_instruction_C (.C_ADDI (0x08#6, .Regidx 6#5))
abbrev i_mv_t0_sp    : instruction := .Make_instruction_C (.C_MV (.Regidx 5#5, .Regidx 2#5))

abbrev i_ld_16_t0_0  : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx 5#5, .Regidx 16#5, false, 8))
abbrev i_ld_17_t0_8  : instruction := .Make_instruction_L (.LOAD (0x008#12, .Regidx 5#5, .Regidx 17#5, false, 8))
abbrev i_ld_16_t0_16 : instruction := .Make_instruction_L (.LOAD (0x010#12, .Regidx 5#5, .Regidx 16#5, false, 8))
abbrev i_ld_17_t0_24 : instruction := .Make_instruction_L (.LOAD (0x018#12, .Regidx 5#5, .Regidx 17#5, false, 8))

abbrev i_sd_16_t1_0  : instruction := .Make_instruction_S (.STORE (0x000#12, .Regidx 16#5, .Regidx 6#5, 8))
abbrev i_sd_17_t1_8  : instruction := .Make_instruction_S (.STORE (0x008#12, .Regidx 17#5, .Regidx 6#5, 8))
abbrev i_sd_16_t1_16 : instruction := .Make_instruction_S (.STORE (0x010#12, .Regidx 16#5, .Regidx 6#5, 8))
abbrev i_sd_17_t1_24 : instruction := .Make_instruction_S (.STORE (0x018#12, .Regidx 17#5, .Regidx 6#5, 8))

set_option linter.unusedSimpArgs false in
private theorem decOdd16 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x9326#16).run s = .ok i_add_t1_s1 s ∧
    (ext_decode_compressed 0x0321#16).run s = .ok i_addi_t1_8 s := by
  refine ⟨?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem decOddSetup (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x00599313#32).run s = .ok i_slli_t1_s3 s ∧
    (ext_decode 0x02010293#32).run s = .ok i_addi_t0_sp32 s := by
  refine ⟨?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, encdec_sop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem decOddCopy (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x0002b803#32).run s = .ok i_ld_16_t0_0 s ∧
    (ext_decode 0x0082b883#32).run s = .ok i_ld_17_t0_8 s ∧
    (ext_decode 0x01033023#32).run s = .ok i_sd_16_t1_0 s ∧
    (ext_decode 0x01133423#32).run s = .ok i_sd_17_t1_8 s ∧
    (ext_decode 0x0102b803#32).run s = .ok i_ld_16_t0_16 s ∧
    (ext_decode 0x0182b883#32).run s = .ok i_ld_17_t0_24 s ∧
    (ext_decode 0x01033823#32).run s = .ok i_sd_16_t1_16 s ∧
    (ext_decode 0x01133c23#32).run s = .ok i_sd_17_t1_24 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, encdec_sop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])


theorem treeSlot_ramWin {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {lvl : Nat} (hl : lvl < MERKLE_DEPTH) :
    RAMWindow (addr (a.tree + 8 + 32 * lvl)) 32 := by
  have ha := hr.hadm
  have hf := hr.layout
  have hfitTree : a.tree + 1288 ≤ 2 ^ 64 := hr.hentry.2.1
  unfold MERKLE_DEPTH at hl
  have hlo := (ha.writePerm (addr (a.tree + 8 + 32 * lvl)) (by
    dsimp only [spec, MerkleAdd.spec, MerkleAdd.writable]; unfold Within TREE_BYTES MERKLE_DEPTH
    rw [addr_toNat_eq_of_lt (by omega)]; omega)).1
  have hhi := (ha.writePerm (addr (a.tree + 8 + 32 * lvl + 31)) (by
    dsimp only [spec, MerkleAdd.spec, MerkleAdd.writable]; unfold Within TREE_BYTES MERKLE_DEPTH
    rw [addr_toNat_eq_of_lt (by omega)]; omega)).1
  rw [hf.read, ramWindowPred, decide_eq_true_eq] at hlo hhi
  unfold RAMWindow at hlo hhi
  rw [addr_toNat_eq_of_lt (by omega)] at hlo hhi
  unfold RAMWindow; rw [addr_toNat_eq_of_lt (by omega)]
  exact ⟨hlo.1, by omega⟩

theorem treeSlot_apart_code {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {lvl : Nat} (hl : lvl < MERKLE_DEPTH) :
    ∀ p, Within (a.tree + 8 + 32 * lvl) 32 p → ¬Within (caller e).toNat 272 p := by
  intro p hp him
  have hfitTree : a.tree + 1288 ≤ 2 ^ 64 := hr.hentry.2.1
  unfold MERKLE_DEPTH at hl
  apply hr.hadm.dataApart p (by dsimp only [spec, MerkleAdd.spec, MerkleAdd.writable, Within, TREE_BYTES, MERKLE_DEPTH] at *; omega)
  exact hr.callerImage him

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem stepOddToReturn {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {lvl size : Nat} {node : Root} {ms : SailMachine} {s : CPU}
    (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms s)
    (hlp : LoopState e m a lvl size node s)
    (hl_lt : lvl < MERKLE_DEPTH) (hodd : size % 2 = 1) (hsz_lt : size < 2 ^ 64) :
    ∃ m' s', ScalarBoard m' ∧ StateAgrees ramWindowPred m' s' ∧
      s'.pc = caller e + BitVec.ofNat 64 0xf4 ∧
      s'.reg 2#5 = e.cpu.reg 2#5 - 208#64 ∧
      s'.reg 3#5 = e.cpu.reg 3#5 ∧ s'.reg 4#5 = e.cpu.reg 4#5 ∧
      s'.reg 8#5 = e.cpu.reg 8#5 ∧ s'.reg 27#5 = e.cpu.reg 27#5 ∧
      CallerLoaded (caller e) e.base s'.mem ∧
      read64Mem s'.mem (s'.reg 2#5 + 112#64) = e.cpu.reg 1#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 120#64) = e.cpu.reg 9#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 128#64) = e.cpu.reg 18#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 136#64) = e.cpu.reg 19#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 144#64) = e.cpu.reg 20#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 152#64) = e.cpu.reg 21#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 160#64) = e.cpu.reg 22#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 168#64) = e.cpu.reg 23#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 176#64) = e.cpu.reg 24#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 184#64) = e.cpu.reg 25#5 ∧
      read64Mem s'.mem (s'.reg 2#5 + 192#64) = e.cpu.reg 26#5 ∧
      HoldsRoot s'.mem (a.tree + 8 + 32 * lvl) node ∧
      (∀ p, ¬Within (a.tree + 8 + 32 * lvl) 32 p → s'.mem p = s.mem p) ∧
      (∀ mf sf evsTail, SailWalk e.textBytes (SHA e) e.base m' s' mf sf evsTail →
        SailWalk e.textBytes (SHA e) e.base ms s mf sf
          ((loopHeaderEvents (caller e) (e.cpu.reg 2#5) ++
            [ { pc := caller e + BitVec.ofNat 64 0xc8, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none },
              { pc := caller e + BitVec.ofNat 64 0xcc, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none },
              { pc := caller e + BitVec.ofNat 64 0xce, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none },
              { pc := caller e + BitVec.ofNat 64 0xd0, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } ] ++
            copy32Events (caller e) (e.cpu.reg 2#5 - 208#64) ((e.cpu.reg 2#5 - 208#64) + 32#64) (addr (a.tree + 8 + 32 * lvl)) 0xd4) ++ evsTail)) := by
  have hf := hr.layout
  have ha := hr.hadm
  have he := hr.hentry
  have hplaced := hr.callerPlaced
  have hbase8 := hr.callerEven
  obtain ⟨hlo_stk, hhi_stk⟩ := runEnv_stackRAM hr
  have hsp1_nat : (e.cpu.reg 2#5 - 208#64).toNat = (e.cpu.reg 2#5).toNat - 208 := by
    rw [BitVec.toNat_sub, show (208#64 : Addr).toNat = 208 from rfl]
    have hsum : 2 ^ 64 - 208 + (e.cpu.reg 2#5).toNat = 2 ^ 64 + ((e.cpu.reg 2#5).toNat - 208) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hne_sha := hr.notShort
  have hadd2 (k : Nat) : (caller e + BitVec.ofNat 64 k) + 2#64 = caller e + BitVec.ofNat 64 (k + 2) := by
    rw [BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  have hadd4 (k : Nat) : (caller e + BitVec.ofNat 64 k) + 4#64 = caller e + BitVec.ofNat 64 (k + 4) := by
    rw [BitVec.add_assoc, show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  obtain ⟨m2, s2, hb2, hag2, hs2_pc_raw, hs2_sp, hs2_s1, hs2_s2, hs2_s3, hs2_reg, hs2_mem, hs2_ld, hwHdr⟩ :=
    step_loop_header hr hb hag hlp hsz_lt
  have hs2_pc : s2.pc = caller e + BitVec.ofNat 64 0xc8 := by simpa [hodd] using hs2_pc_raw
  -- 0xc8: slli t1(6), s3(19), 5
  obtain ⟨m3, hs2, hb3, hag3⟩ := step_base_gpr hb2 hag2 hplaced hbase8 hs2_ld 0xc8 hs2_pc (by decide) (by decide) (by decide)
    0x00599313#32 rfl rfl i_slli_t1_s3 (decOddSetup m2 hb2.privilege hb2.security).1 6#5
    (s2.reg 19#5 <<< (0x05#6 : BitVec 6).toNat)
    (by simpa [CPU.reg] using exec_SHIFTIOP (setNextPC m2 (cpuAdvance s2 4).pc) s2 (hag2.regs.next _) 0x05#6 19#5 6#5 .SLLI)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 i_slli_t1_s3 := ⟨_, rfl⟩
  have hcpu3 : s3 = cpuPut (cpuAdvance s2 4) 6#5 (s2.reg 19#5 <<< (0x05#6 : BitVec 6).toNat) := by rw [hs3_def]; rfl
  rw [← hcpu3] at hag3
  have hs3_pc : s3.pc = caller e + BitVec.ofNat 64 0xcc := by
    rw [hs3_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, hadd4]
  have hs3_t1 : s3.reg 6#5 = BitVec.ofNat 64 (32 * lvl) := by
    rw [hs3_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs2_s3]
    apply BitVec.eq_of_toNat_eq
    have hl_b : lvl < 40 := by unfold MERKLE_DEPTH at hl_lt; exact hl_lt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : lvl < 2 ^ 64), show (5 : Nat) % 2 ^ 6 = 5 from rfl,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : lvl * 2 ^ 5 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 32 * lvl < 2 ^ 64)]
    omega
  have hs3_reg : ∀ r, r ≠ 6#5 → s3.reg r = s2.reg r := fun r hr6 => by
    rw [hs3_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hr6, cpuAdvance_reg]
  have hs3_mem : s3.mem = s.mem := by rw [hs3_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_ld : CallerLoaded (caller e) e.base s3.mem := by rw [hs3_mem, ← hs2_mem]; exact hs2_ld
  have hev2 : mkEvent s2 i_slli_t1_s3 = { pc := caller e + BitVec.ofNat 64 0xc8, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs2_pc, hs2_sp]
  -- 0xcc: c.add t1(6), s1(9)
  obtain ⟨m4, hs3, hb4, hag4⟩ := step_rvc_gpr hb3 hag3 hplaced hbase8 hs3_ld 0xcc hs3_pc (by decide) (by decide) (by decide)
    0x9326#16 rfl (by decide) i_add_t1_s1 (decOdd16 m3 hb3.misa).1
    (.Make_instruction_R (.RTYPE (.Regidx 9#5, .Regidx 6#5, .Regidx 6#5, .ADD))) 6#5 (s3.reg 6#5 + s3.reg 9#5) rfl
    (exec_RTYPE (setNextPC m3 (cpuAdvance s3 2).pc) s3 (hag3.regs.next _) 9#5 6#5 6#5 .ADD)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 i_add_t1_s1 := ⟨_, rfl⟩
  have hcpu4 : s4 = cpuPut (cpuAdvance s3 2) 6#5 (s3.reg 6#5 + s3.reg 9#5) := by rw [hs4_def]; rfl
  rw [← hcpu4] at hag4
  have hs4_pc : s4.pc = caller e + BitVec.ofNat 64 0xce := by
    rw [hs4_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, hadd2]
  have hs4_t1 : s4.reg 6#5 = addr (a.tree + 32 * lvl) := by
    rw [hs4_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs3_t1, hs3_reg 9#5 (by decide), hs2_s1]
    have hfitTree : a.tree + 1288 ≤ 2 ^ 64 := he.2.1
    have hl40 : lvl < 40 := hl_lt
    apply BitVec.eq_of_toNat_eq
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 32 * lvl < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.tree < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 32 * lvl + a.tree < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.tree + 32 * lvl < 2 ^ 64)]
    omega
  have hs4_reg : ∀ r, r ≠ 6#5 → s4.reg r = s3.reg r := fun r hr6 => by
    rw [hs4_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hr6, cpuAdvance_reg]
  have hs4_mem : s4.mem = s.mem := by rw [hs4_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_ld : CallerLoaded (caller e) e.base s4.mem := by rw [hs4_mem, ← hs2_mem]; exact hs2_ld
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by rw [hs3_reg 2#5 (by decide), hs2_sp]
  have hev3 : mkEvent s3 i_add_t1_s1 = { pc := caller e + BitVec.ofNat 64 0xcc, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs3_pc, hs3_sp]
  -- 0xce: c.addi t1(6), 8
  have hstep4 : ∃ m', stepScalar.run m4 = .ok (some i_addi_t1_8) m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuStep s4 i_addi_t1_8) := by
    have hsp := step_rvc_gpr hb4 hag4 hplaced hbase8 hs4_ld 0xce hs4_pc (by decide) (by decide) (by decide)
      0x0321#16 rfl (by decide) i_addi_t1_8 (decOdd16 m4 hb4.misa).2
      (.Make_instruction_I (.ITYPE (0x008#12, .Regidx 6#5, .Regidx 6#5, .ADDI))) 6#5
      (s4.reg 6#5 + (0x008#12 : BitVec 12).signExtend 64) rfl
      (exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 (hag4.regs.next _) 0x008#12 6#5 6#5 .ADDI)
    simpa only [cpuStep, show (0x08#6 : BitVec 6).signExtend 64 = (0x008#12 : BitVec 12).signExtend 64 from rfl] using hsp
  obtain ⟨m5, hs4, hb5, hag5⟩ := hstep4
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 i_addi_t1_8 := ⟨_, rfl⟩
  rw [← hs5_def] at hag5
  have hs5_pc : s5.pc = caller e + BitVec.ofNat 64 0xd0 := by
    rw [hs5_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, hadd2]
  have hs5_t1 : s5.reg 6#5 = addr (a.tree + 8 + 32 * lvl) := by
    rw [hs5_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs4_t1,
      show (0x08#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    have hfitTree : a.tree + 1288 ≤ 2 ^ 64 := he.2.1
    have hl40 : lvl < 40 := hl_lt
    rw [addr_add_eq_nat (by omega),
      show a.tree + 32 * lvl + 8 = a.tree + 8 + 32 * lvl by omega]
  have hs5_reg : ∀ r, r ≠ 6#5 → s5.reg r = s4.reg r := fun r hr6 => by
    rw [hs5_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hr6, cpuAdvance_reg]
  have hs5_mem : s5.mem = s.mem := by rw [hs5_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_ld : CallerLoaded (caller e) e.base s5.mem := by rw [hs5_mem, ← hs2_mem]; exact hs2_ld
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by rw [hs4_reg 2#5 (by decide), hs3_sp]
  have hev4 : mkEvent s4 i_addi_t1_8 = { pc := caller e + BitVec.ofNat 64 0xce, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs4_pc, hs4_sp]
  -- 0xd0: addi t0(5), sp(2), 32
  obtain ⟨m6, hs5, hb6, hag6⟩ := step_base_gpr hb5 hag5 hplaced hbase8 hs5_ld 0xd0 hs5_pc (by decide) (by decide) (by decide)
    0x02010293#32 rfl rfl i_addi_t0_sp32 (decOddSetup m5 hb5.privilege hb5.security).2 5#5
    (s5.reg 2#5 + (0x020#12 : BitVec 12).signExtend 64)
    (exec_ITYPE (setNextPC m5 (cpuAdvance s5 4).pc) s5 (hag5.regs.next _) 0x020#12 2#5 5#5 .ADDI)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 i_addi_t0_sp32 := ⟨_, rfl⟩
  have hcpu6 : s6 = cpuPut (cpuAdvance s5 4) 5#5 (s5.reg 2#5 + (0x020#12 : BitVec 12).signExtend 64) := by rw [hs6_def]; rfl
  rw [← hcpu6] at hag6
  have hs6_pc : s6.pc = caller e + BitVec.ofNat 64 0xd4 := by
    rw [hs6_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, hadd4]
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by rw [hs5_reg 2#5 (by decide), hs4_sp]
  have hs6_t0 : s6.reg 5#5 = addr ((e.cpu.reg 2#5 - 208#64).toNat + 32) := by
    rw [hs6_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs5_sp,
      show (0x020#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 32 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [sp1_add_eq, stack_sub_add_toNat _ 832 (624 + 32) (by omega) (by omega),
      addr_toNat_eq_of_lt (by rw [hsp1_nat]; omega), hsp1_nat]; omega
  have hs6_reg : ∀ r, r ≠ 5#5 → s6.reg r = s5.reg r := fun r hr5 => by
    rw [hs6_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hr5, cpuAdvance_reg]
  have hs6_mem : s6.mem = s.mem := by rw [hs6_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hs6_ld : CallerLoaded (caller e) e.base s6.mem := by rw [hs6_mem, ← hs2_mem]; exact hs2_ld
  have hev5 : mkEvent s5 i_addi_t0_sp32 = { pc := caller e + BitVec.ofNat 64 0xd0, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs5_pc, hs5_sp]
  -- 0xd4..0xf4: COPY32 t1(6), t0(5)
  have hs6_t1 : s6.reg 6#5 = addr (a.tree + 8 + 32 * lvl) := by rw [hs6_reg 6#5 (by decide), hs5_t1]
  have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by rw [hs6_reg 2#5 (by decide), hs5_sp]
  have hfitTree : a.tree + 1288 ≤ 2 ^ 64 := he.2.1
  have hfitSlot : Fits (a.tree + 8 + 32 * lvl) 32 := by have hl40 : lvl < 40 := hl_lt; unfold Fits; omega
  have hslot8 : (a.tree + 8 + 32 * lvl) % 8 = 0 := by have := he.1; omega
  have hsp1_8 : ((e.cpu.reg 2#5 - 208#64).toNat + 32) % 8 = 0 := by
    have hspa := ha.spAligned; rw [show (2 : Reg) = 2#5 from rfl] at hspa; rw [hsp1_nat]; omega
  have hdisj_sp_slot : Apart ((e.cpu.reg 2#5 - 208#64).toNat + 32) 32 (a.tree + 8 + 32 * lvl) 32 := by
    by_contra hnot; unfold Apart at hnot
    let mid := max ((e.cpu.reg 2#5 - 208#64).toNat + 32) (a.tree + 8 + 32 * lvl)
    have hmid_lt : mid < 2 ^ 64 := by dsimp only [mid]; rw [hsp1_nat]; omega
    have hm1 : Within ((e.cpu.reg 2#5 - 208#64).toNat + 32) 32 (addr mid) := by
      unfold Within; rw [addr_toNat_eq_of_lt hmid_lt]; omega
    have hm2 : Within (a.tree + 8 + 32 * lvl) 32 (addr mid) := by
      unfold Within; rw [addr_toNat_eq_of_lt hmid_lt]; omega
    apply (ha.stackApart (addr mid) (within_sp1_stack (off := 32) (len := 32) hr (by omega) (addr mid) hm1)).2.2
    change Within a.tree TREE_BYTES _
    unfold Within TREE_BYTES MERKLE_DEPTH at *; omega
  obtain ⟨m7, s7, hb7, hag7, hwCopy, hs7_pc, hs7_reg, hs7_ld, hs7_slot, hs7_pres⟩ :=
    step_copy32 hb6 hag6 hplaced hbase8 hs6_ld 0xd4 hs6_pc (by decide) (by decide) (by decide)
      (fun k hk => hne_sha (0xd4 + 4 * k) hk) 5#5 6#5 ((e.cpu.reg 2#5 - 208#64).toNat + 32) (a.tree + 8 + 32 * lvl)
      hs6_t0 hs6_t1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Fits; rw [hsp1_nat]; omega) hsp1_8 (stack_sub_ramWin hr (by omega) (by omega))
      hfitSlot hslot8 (treeSlot_ramWin hr hl_lt) hdisj_sp_slot (treeSlot_apart_code hr hl_lt)
      node (hs6_mem ▸ hlp.holdsNode)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun m' hp' hs' => (decOddCopy m' hp' hs').1)
      (fun m' hp' hs' => (decOddCopy m' hp' hs').2.1)
      (fun m' hp' hs' => (decOddCopy m' hp' hs').2.2.1)
      (fun m' hp' hs' => (decOddCopy m' hp' hs').2.2.2.1)
      (fun m' hp' hs' => (decOddCopy m' hp' hs').2.2.2.2.1)
      (fun m' hp' hs' => (decOddCopy m' hp' hs').2.2.2.2.2.1)
      (fun m' hp' hs' => (decOddCopy m' hp' hs').2.2.2.2.2.2.1)
      (fun m' hp' hs' => (decOddCopy m' hp' hs').2.2.2.2.2.2.2)
  have hpc_c8 : s7.pc = caller e + BitVec.ofNat 64 0xf4 := by simpa using hs7_pc
  have hpres_r (r : Reg) (h16 : r ≠ 16#5) (h17 : r ≠ 17#5) (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) : s7.reg r = s.reg r := by
    rw [hs7_reg r h16 h17, hs6_reg r h5, hs5_reg r h6, hs4_reg r h6, hs3_reg r h6, hs2_reg r h5]
  have hsp_c8 : s7.reg 2#5 = e.cpu.reg 2#5 - 208#64 := (hpres_r 2#5 (by decide) (by decide) (by decide) (by decide)).trans hlp.sp
  have hslot_c8 (off_s : Nat) (h1 : 112 ≤ off_s) (h2 : off_s + 8 ≤ 200) :
      read64Mem s7.mem (s7.reg 2#5 + BitVec.ofNat 64 off_s) =
      read64Mem s.mem (s.reg 2#5 + BitVec.ofNat 64 off_s) := by
    rw [hsp_c8, hlp.sp]; apply congrArg_read64Mem; intro j hj
    rw [sp1_add_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hnw : ¬Within (a.tree + 8 + 32 * lvl) 32 (e.cpu.reg 2#5 - 832#64 + BitVec.ofNat 64 (624 + off_s + j)) := by
      intro hw
      apply (ha.stackApart _ (stack_pred_of_sub hr (624 + off_s + j) (by omega))).2.2
      change Within a.tree TREE_BYTES _
      unfold Within TREE_BYTES MERKLE_DEPTH at *; omega
    rw [hs7_pres _ hnw, hs6_mem]
  have hsp32_eq : addr ((e.cpu.reg 2#5 - 208#64).toNat + 32) = (e.cpu.reg 2#5 - 208#64) + 32#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (32#64 : Addr) = BitVec.ofNat 64 32 from rfl, sp1_add_eq,
      stack_sub_add_toNat _ 832 (624 + 32) (by omega) (by omega),
      addr_toNat_eq_of_lt (by rw [hsp1_nat]; omega), hsp1_nat]; omega
  refine ⟨m7, s7, hb7, hag7, hpc_c8, hsp_c8,
    (hpres_r 3#5 (by decide) (by decide) (by decide) (by decide)).trans hlp.gp_eq,
    (hpres_r 4#5 (by decide) (by decide) (by decide) (by decide)).trans hlp.tp_eq,
    (hpres_r 8#5 (by decide) (by decide) (by decide) (by decide)).trans hlp.s0_eq,
    (hpres_r 27#5 (by decide) (by decide) (by decide) (by decide)).trans hlp.s11_eq,
    hs7_ld,
    by rw [hslot_c8 112 (by omega) (by omega)]; exact hlp.savedRa,
    by rw [hslot_c8 120 (by omega) (by omega)]; exact hlp.savedS1,
    by rw [hslot_c8 128 (by omega) (by omega)]; exact hlp.savedS2,
    by rw [hslot_c8 136 (by omega) (by omega)]; exact hlp.savedS3,
    by rw [hslot_c8 144 (by omega) (by omega)]; exact hlp.savedS4,
    by rw [hslot_c8 152 (by omega) (by omega)]; exact hlp.savedS5,
    by rw [hslot_c8 160 (by omega) (by omega)]; exact hlp.savedS6,
    by rw [hslot_c8 168 (by omega) (by omega)]; exact hlp.savedS7,
    by rw [hslot_c8 176 (by omega) (by omega)]; exact hlp.savedS8,
    by rw [hslot_c8 184 (by omega) (by omega)]; exact hlp.savedS9,
    by rw [hslot_c8 192 (by omega) (by omega)]; exact hlp.savedS10,
    hs7_slot, fun p hp => by rw [hs7_pres p hp, hs6_mem], fun mf sf evsTail htail => ?_⟩
  have wExit := hwHdr mf sf _
    (SailWalk.step' (by rw [hs2_pc]; exact hne_sha 0xc8 (by decide)) hs2 rfl hs3_def hag3
      (SailWalk.step' (by rw [hs3_pc]; exact hne_sha 0xcc (by decide)) hs3 rfl hs4_def hag4
        (SailWalk.step' (by rw [hs4_pc]; exact hne_sha 0xce (by decide)) hs4 rfl hs5_def hag5
          (SailWalk.step' (by rw [hs5_pc]; exact hne_sha 0xd0 (by decide)) hs5 rfl hs6_def hag6
            (hwCopy mf sf evsTail htail)))))
  simpa only [hev2, hev3, hev4, hev5, hs6_sp, hs6_t0, hs6_t1, hsp32_eq,
    List.cons_append, List.nil_append, List.append_assoc] using wExit

end Lantern.Proofs.RISCV64.lantern_merkle_add
