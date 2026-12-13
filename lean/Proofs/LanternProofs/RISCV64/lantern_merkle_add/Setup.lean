import LanternProofs.RISCV64.lantern_merkle_add.Layout

/-! Initialize the leaf, hash length, and wrapped count in the loaded caller. -/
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

abbrev i_mv_s1_a0 : instruction := .Make_instruction_C (.C_MV (.Regidx 9#5, .Regidx 10#5))
abbrev i_addi_t0_sp32 : instruction := .Make_instruction_I (.ITYPE (0x020#12, .Regidx 2#5, .Regidx 5#5, .ADDI))

abbrev i_ld_16_a1_0  : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx 11#5, .Regidx 16#5, false, 8))
abbrev i_ld_17_a1_8  : instruction := .Make_instruction_L (.LOAD (0x008#12, .Regidx 11#5, .Regidx 17#5, false, 8))
abbrev i_ld_16_a1_16 : instruction := .Make_instruction_L (.LOAD (0x010#12, .Regidx 11#5, .Regidx 16#5, false, 8))
abbrev i_ld_17_a1_24 : instruction := .Make_instruction_L (.LOAD (0x018#12, .Regidx 11#5, .Regidx 17#5, false, 8))

abbrev i_sd_16_t0_0  : instruction := .Make_instruction_S (.STORE (0x000#12, .Regidx 16#5, .Regidx 5#5, 8))
abbrev i_sd_17_t0_8  : instruction := .Make_instruction_S (.STORE (0x008#12, .Regidx 17#5, .Regidx 5#5, 8))
abbrev i_sd_16_t0_16 : instruction := .Make_instruction_S (.STORE (0x010#12, .Regidx 16#5, .Regidx 5#5, 8))
abbrev i_sd_17_t0_24 : instruction := .Make_instruction_S (.STORE (0x018#12, .Regidx 17#5, .Regidx 5#5, 8))

abbrev i_ld_s2_s1    : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx 9#5, .Regidx 18#5, false, 8))
abbrev i_addi_s2_1   : instruction := .Make_instruction_C (.C_ADDI (0x01#6, .Regidx 18#5))
abbrev i_sd_s2_s1    : instruction := .Make_instruction_S (.STORE (0x000#12, .Regidx 18#5, .Regidx 9#5, 8))
abbrev i_li_s3_0     : instruction := .Make_instruction_C (.C_LI (0x00#6, .Regidx 19#5))
abbrev i_set_len : instruction :=
  .Make_instruction_I (.ITYPE (0x040#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
abbrev i_store_len : instruction := .Make_instruction_C (.C_SDSP (0x0c#6, .Regidx 5#5))

set_option linter.unusedSimpArgs false in
private theorem dec16_batch2 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x84aa#16).run s = .ok i_mv_s1_a0 s ∧
    (ext_decode_compressed 0x0905#16).run s = .ok i_addi_s2_1 s ∧
    (ext_decode_compressed 0x4981#16).run s = .ok i_li_s3_0 s ∧
    (ext_decode_compressed 0xf096#16).run s = .ok i_store_len s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_batch1 (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x02010293#32).run s = .ok i_addi_t0_sp32 s ∧
    (ext_decode 0x0005b803#32).run s = .ok i_ld_16_a1_0 s ∧
    (ext_decode 0x0085b883#32).run s = .ok i_ld_17_a1_8 s ∧
    (ext_decode 0x0102b023#32).run s = .ok i_sd_16_t0_0 s ∧
    (ext_decode 0x0112b423#32).run s = .ok i_sd_17_t0_8 s ∧
    (ext_decode 0x0105b803#32).run s = .ok i_ld_16_a1_16 s ∧
    (ext_decode 0x0185b883#32).run s = .ok i_ld_17_a1_24 s ∧
    (ext_decode 0x0102b823#32).run s = .ok i_sd_16_t0_16 s ∧
    (ext_decode 0x0112bc23#32).run s = .ok i_sd_17_t0_24 s ∧
    (ext_decode 0x0004b903#32).run s = .ok i_ld_s2_s1 s ∧
    (ext_decode 0x0124b023#32).run s = .ok i_sd_s2_s1 s ∧
    (ext_decode 0x04000293#32).run s = .ok i_set_len s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, encdec_sop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

theorem runEnv_stackRAM {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    0x80000000 + 832 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
  have hsb : spec.stackBound .riscv64 m a = 832 := rfl
  simpa [hsb] using hr.hadm.stackRAM

theorem stack_sub_add_toNat (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    (sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off).toNat = sp0.toNat - k + off := by
  have hlt1 : k < 2 ^ 64 := by have := sp0.isLt; omega
  have hlt2 : off < 2 ^ 64 := by have := sp0.isLt; omega
  have hsub : (sp0 - BitVec.ofNat 64 k).toNat = sp0.toNat - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
    have : 2 ^ 64 - k + sp0.toNat = 2 ^ 64 + (sp0.toNat - k) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsum_lt : (sp0 - BitVec.ofNat 64 k).toNat + off < 2 ^ 64 := by
    have := sp0.isLt; rw [hsub]; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hsum_lt, hsub]

theorem sp1_add_eq (sp0 : Addr) (off : Nat) :
    sp0 - 208#64 + BitVec.ofNat 64 off = sp0 - 832#64 + BitVec.ofNat 64 (624 + off) := by
  rw [BitVec.ofNat_add]
  bv_omega

theorem stack_win_of_sub {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    (off size : Nat) (hbound : off + size ≤ 832) (hpos : 0 < size) :
    RAMWindow (e.cpu.reg 2#5 - 832#64 + BitVec.ofNat 64 off) size := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hto := stack_sub_add_toNat (e.cpu.reg 2#5) 832 off (by omega) (by omega)
  exact ⟨by omega, by omega⟩

theorem stack_aligned_of_sub {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    (off : Nat) (hbound : off ≤ 832) (hoff8 : off % 8 = 0) :
    (e.cpu.reg 2#5 - 832#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hsp16 : (e.cpu.reg 2#5).toNat % 16 = 0 := hr.hadm.spAligned
  rw [stack_sub_add_toNat (e.cpu.reg 2#5) 832 off (by omega) (by omega)]
  omega

theorem stack_pred_of_sub {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    (off : Nat) (hoff : off < 832) :
    stack e (e.cpu.reg 2#5 - 832#64 + BitVec.ofNat 64 off) := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hbd : e.bound = 832 := hr.hadm.stackBound
  unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl,
    stack_sub_add_toNat (e.cpu.reg 2#5) 832 off (by omega) (by omega)]
  omega

theorem stack_sp1_win {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    (off size : Nat) (hbound : off + size ≤ 208) (hpos : 0 < size) :
    RAMWindow (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 off) size := by
  rw [sp1_add_eq]; exact stack_win_of_sub hr (624 + off) size (by omega) hpos

theorem stack_sp1_aligned {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    (off : Nat) (hbound : off ≤ 208) (hoff8 : off % 8 = 0) :
    (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [sp1_add_eq]; exact stack_aligned_of_sub hr (624 + off) (by omega) (by omega)

theorem within_sp1_stack {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {off len : Nat} (hoff : off + len ≤ 208) :
    ∀ p, Within ((e.cpu.reg 2#5 - 208#64).toNat + off) len p → stack e p := by
  intro p hp
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hbd : e.bound = 832 := hr.hadm.stackBound
  have hsp1_nat : (e.cpu.reg 2#5 - 208#64).toNat = (e.cpu.reg 2#5).toNat - 208 := by
    rw [BitVec.toNat_sub, show (208#64 : Addr).toNat = 208 from rfl]
    have hsum : 2 ^ 64 - 208 + (e.cpu.reg 2#5).toNat = 2 ^ 64 + ((e.cpu.reg 2#5).toNat - 208) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
  unfold Within at hp
  omega

theorem sp1_range_apart_code {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {off len : Nat} (hoff : off + len ≤ 208) :
    ∀ p, Within ((e.cpu.reg 2#5 - 208#64).toNat + off) len p → ¬Within (caller e).toNat 272 p := by
  intro p hp him
  apply (hr.hadm.stackApart p (within_sp1_stack hr hoff p hp)).1
  exact hr.callerImage him

theorem stack_sub_ramWin {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {off len : Nat} (hoff : off + len ≤ 208) (hpos : 0 < len) :
    RAMWindow (addr ((e.cpu.reg 2#5 - 208#64).toNat + off)) len := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hsp1_nat : (e.cpu.reg 2#5 - 208#64).toNat = (e.cpu.reg 2#5).toNat - 208 := by
    rw [BitVec.toNat_sub, show (208#64 : Addr).toNat = 208 from rfl]
    have hsum : 2 ^ 64 - 208 + (e.cpu.reg 2#5).toNat = 2 ^ 64 + ((e.cpu.reg 2#5).toNat - 208) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow
  rw [addr_toNat_eq_of_lt (by omega)]
  omega

structure LoopState (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (lvl size : Nat) (node : Root) (s : CPU) (pcOff : Nat := 0x50) : Prop where
  pc : s.pc = caller e + BitVec.ofNat 64 pcOff
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 208#64
  s1 : s.reg 9#5 = addr a.tree
  s2 : s.reg 18#5 = BitVec.ofNat 64 size
  s3 : s.reg 19#5 = BitVec.ofNat 64 lvl
  gp_eq : s.reg 3#5 = e.cpu.reg 3#5
  tp_eq : s.reg 4#5 = e.cpu.reg 4#5
  s0_eq : s.reg 8#5 = e.cpu.reg 8#5
  s11_eq : s.reg 27#5 = e.cpu.reg 27#5
  loaded : CallerLoaded (caller e) e.base s.mem
  savedRa : read64Mem s.mem (s.reg 2#5 + 112#64) = e.cpu.reg 1#5
  savedS1 : read64Mem s.mem (s.reg 2#5 + 120#64) = e.cpu.reg 9#5
  savedS2 : read64Mem s.mem (s.reg 2#5 + 128#64) = e.cpu.reg 18#5
  savedS3 : read64Mem s.mem (s.reg 2#5 + 136#64) = e.cpu.reg 19#5
  savedS4 : read64Mem s.mem (s.reg 2#5 + 144#64) = e.cpu.reg 20#5
  savedS5 : read64Mem s.mem (s.reg 2#5 + 152#64) = e.cpu.reg 21#5
  savedS6 : read64Mem s.mem (s.reg 2#5 + 160#64) = e.cpu.reg 22#5
  savedS7 : read64Mem s.mem (s.reg 2#5 + 168#64) = e.cpu.reg 23#5
  savedS8 : read64Mem s.mem (s.reg 2#5 + 176#64) = e.cpu.reg 24#5
  savedS9 : read64Mem s.mem (s.reg 2#5 + 184#64) = e.cpu.reg 25#5
  savedS10 : read64Mem s.mem (s.reg 2#5 + 192#64) = e.cpu.reg 26#5
  holdsNode : HoldsRoot s.mem ((e.cpu.reg 2#5 - 208#64).toNat + 32) node
  holdsLen : HoldsU64 s.mem ((e.cpu.reg 2#5 - 208#64).toNat + 96) 64
  holdsSize : HoldsU64 s.mem a.tree (expectedSize m a.tree)
  holdsBranch : ∀ i : Fin MERKLE_DEPTH,
    HoldsRoot s.mem (a.tree + 8 + 32 * i.val) (readBranch m a.tree)[i]
  outside : ∀ p, ¬Within a.tree TREE_BYTES p → ¬stack e p → s.mem p = m p

def prologueEvents (base sp0 : Addr) (a : Args) : List Event :=
  let sp1 := sp0 - 208#64
  prologueSavesEvents base sp0 ++
  [ { pc := base + BitVec.ofNat 64 0x18, sp := sp1, accesses := [], target := none },
    { pc := base + BitVec.ofNat 64 0x1a, sp := sp1, accesses := [], target := none } ] ++
  copy32Events base sp1 (addr a.leaf) (sp1 + 32#64) 0x1e ++
  [ { pc := base + BitVec.ofNat 64 0x3e, sp := sp1, accesses := [], target := none },
    { pc := base + BitVec.ofNat 64 0x42, sp := sp1, accesses := [⟨true, sp1 + 96#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x44, sp := sp1, accesses := [⟨false, addr a.tree, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x48, sp := sp1, accesses := [], target := none },
    { pc := base + BitVec.ofNat 64 0x4a, sp := sp1, accesses := [⟨true, addr a.tree, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x4e, sp := sp1, accesses := [], target := none } ]

theorem u64At_congr {m1 m2 : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [u64At, readLE, byteAt, Nat.add_zero] at *
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem eval_prologue {e : Lantern.Proofs.RISCV64.Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    (hr : RunEnv e m a) :
    ∃ m' s', ScalarBoard m' ∧ StateAgrees ramWindowPred m' s' ∧
      LoopState e m a 0 (expectedSize m a.tree) (rootAt m a.leaf) s' ∧
      (∀ mf sf evsTail, SailWalk e.textBytes (SHA e) e.base m' s' mf sf evsTail →
        SailWalk e.textBytes (SHA e) e.base e.sail e.cpu mf sf (prologueEvents (caller e) (e.cpu.reg 2#5) a ++ evsTail)) := by
  have hf := hr.layout
  have ha := hr.hadm
  have he := hr.hentry
  have hplaced := hr.callerPlaced
  have hbase8 := hr.callerEven
  have ha0_0 : e.cpu.reg 10#5 = addr a.tree := by
    have hlen : 0 < (argsList a).length := by simp [argsList, MerkleAdd.argsList]
    simpa [argsList, MerkleAdd.argsList] using ha.argRegs 0 hlen
  have ha1_0 : e.cpu.reg 11#5 = addr a.leaf := by
    have hlen : 1 < (argsList a).length := by simp [argsList, MerkleAdd.argsList]
    simpa [argsList, MerkleAdd.argsList] using ha.argRegs 1 hlen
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
  have hb0 : ScalarBoard e.sail := hf.board ▸ ha.board
  have hv0 : StateAgrees ramWindowPred e.sail e.cpu := hf.view ▸ ha.view
  have hc0 := (hf.imageRead ▸ ha.imageRead).1
  have hp0 : e.cpu.pc = caller e + BitVec.ofNat 64 0 := by simpa [caller] using ha.pc
  obtain ⟨m12, s12, hb12, hag12, hps, hwSaves⟩ :=
    runSave (caller e) hplaced hbase8 hb0 hv0 hc0 hp0 hlo_stk hhi_stk ha.spAligned
      (by simpa only [hsp1_nat, Nat.add_zero] using sp1_range_apart_code hr (off := 0) (len := 208) (by decide)) hne_sha
  have hs12_pc := hps.pc
  have hs12_sp := hps.sp
  have hs12_reg := hps.reg_ne2
  have hs12_ld := hps.loaded
  have hs12_outside_saves : ∀ p, ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 112) 88 p → s12.mem p = e.cpu.mem p := hps.outsideSaves
  -- 0x18: c.mv s1, a0
  obtain ⟨m13, hs12, hb13, hag13⟩ := step_rvc_gpr hb12 hag12 hplaced hbase8 hs12_ld 0x18 hs12_pc (by decide) (by decide) (by decide)
    0x84aa#16 rfl (by decide) i_mv_s1_a0 (dec16_batch2 m12 hb12.misa).1
    (.Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 0#5, .Regidx 9#5, .ADD))) 9#5 (s12.reg 10#5) rfl
    (by simpa [CPU.reg] using exec_RTYPE (setNextPC m12 (cpuAdvance s12 2).pc) s12 (hag12.regs.next _) 10#5 0#5 9#5 .ADD)
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = cpuStep s12 i_mv_s1_a0 := ⟨_, rfl⟩
  have hcpu13 : s13 = cpuPut (cpuAdvance s12 2) 9#5 (s12.reg 10#5) := by rw [hs13_def]; rfl
  rw [← hcpu13] at hag13
  have hs13_pc : s13.pc = caller e + BitVec.ofNat 64 0x1a := by
    rw [hs13_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs12_pc, hadd2]
  have hs13_reg_eq : s13.reg 9#5 = addr a.tree := by
    rw [hs13_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs12_reg _ (by decide), ha0_0]
  have hs13_reg : ∀ reg, reg ≠ 9#5 → s13.reg reg = s12.reg reg := fun reg hne => by
    rw [hs13_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hne, cpuAdvance_reg]
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem]
  have hev12 : mkEvent s12 i_mv_s1_a0 = { pc := caller e + BitVec.ofNat 64 0x18, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs12_pc, hs12_sp]
  -- 0x1a: addi t0, sp, 32
  obtain ⟨m14, hs13, hb14, hag14⟩ := step_base_gpr hb13 hag13 hplaced hbase8 (hs13_mem ▸ hs12_ld) 0x1a hs13_pc (by decide) (by decide) (by decide)
    0x02010293#32 rfl rfl i_addi_t0_sp32 (dec32_batch1 m13 hb13.privilege hb13.security).1 5#5
    (s13.reg 2#5 + (0x020#12 : BitVec 12).signExtend 64)
    (exec_ITYPE (setNextPC m13 (cpuAdvance s13 4).pc) s13 (hag13.regs.next _) 0x020#12 2#5 5#5 .ADDI)
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = cpuStep s13 i_addi_t0_sp32 := ⟨_, rfl⟩
  have hcpu14 : s14 = cpuPut (cpuAdvance s13 4) 5#5 (s13.reg 2#5 + (0x020#12 : BitVec 12).signExtend 64) := by rw [hs14_def]; rfl
  rw [← hcpu14] at hag14
  have hs14_pc : s14.pc = caller e + BitVec.ofNat 64 0x1e := by
    rw [hs14_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs13_pc, hadd4]
  have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by
    rw [hs14_def]; simp only [cpuStep]; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs13_reg _ (by decide), hs12_sp]
  have hs14_t0 : s14.reg 5#5 = addr ((e.cpu.reg 2#5 - 208#64).toNat + 32) := by
    rw [hs14_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs13_reg _ (by decide), hs12_sp,
      show (0x020#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 32 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [sp1_add_eq, stack_sub_add_toNat _ 832 (624 + 32) (by omega) (by omega), addr_toNat_eq_of_lt (by omega), hsp1_nat]
    omega
  have hs14_reg : ∀ reg, reg ≠ 5#5 → s14.reg reg = s13.reg reg := fun reg hne => by
    rw [hs14_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hne, cpuAdvance_reg]
  have hs14_mem : s14.mem = s12.mem := by rw [hs14_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs13_mem]
  have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by rw [hs13_reg _ (by decide), hs12_sp]
  have hev13 : mkEvent s13 i_addi_t0_sp32 = { pc := caller e + BitVec.ofNat 64 0x1a, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs13_pc, hs13_sp]
  -- 0x1e..0x3a: COPY32 t0(5), a1(11)
  have hs14_a1 : s14.reg 11#5 = addr a.leaf := by
    rw [hs14_reg _ (by decide), hs13_reg _ (by decide), hs12_reg _ (by decide), ha1_0]
  have hfitLeaf : Fits a.leaf 32 := he.2.2.2.1
  have hramLeaf : RAMWindow (addr a.leaf) 32 := by
    have hlo := ha.readPerm (addr a.leaf) (Or.inr (by unfold Within; rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)]; omega))
    have hhi := ha.readPerm (addr (a.leaf + 31)) (Or.inr (by unfold Within; rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)]; omega))
    rw [hf.read, ramWindowPred, decide_eq_true_eq] at hlo hhi
    unfold RAMWindow at hlo hhi
    rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)] at hlo
    rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)] at hhi
    unfold RAMWindow; rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)]
    exact ⟨hlo.1, by omega⟩
  have hdisj_leaf_sp : Apart a.leaf 32 ((e.cpu.reg 2#5 - 208#64).toNat + 32) 32 := by
    by_contra hnot; unfold Apart at hnot
    let mid := max a.leaf ((e.cpu.reg 2#5 - 208#64).toNat + 32)
    have hm1 : Within a.leaf 32 (addr mid) := by
      unfold Within; rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)]; omega
    have hm2 : Within ((e.cpu.reg 2#5 - 208#64).toNat + 32) 32 (addr mid) := by
      unfold Within; rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)]; omega
    exact (ha.stackApart (addr mid) (within_sp1_stack hr (by omega) (addr mid) hm2)).2.1 (Or.inr hm1)
  have hr_leaf : HoldsRoot s14.mem a.leaf (rootAt m a.leaf) := by
    apply holdsRoot_congr (m₁ := m)
    · intro i hi
      rw [hs14_mem, hs12_outside_saves]
      · exact (ha.memory _).symm
      · intro hw; exact (ha.stackApart (addr (a.leaf + i)) (within_sp1_stack hr (by omega) (addr (a.leaf + i)) hw)).2.1
          (Or.inr (by unfold Within; rw [addr_toNat_eq_of_lt (by unfold Fits at hfitLeaf; omega)]; omega))
    · exact rootAt_holdsRoot m a.leaf
  have hsp1_8 : ((e.cpu.reg 2#5 - 208#64).toNat + 32) % 8 = 0 := by
    have hspa := ha.spAligned; rw [show (2 : Reg) = 2#5 from rfl] at hspa; rw [hsp1_nat]; omega
  obtain ⟨m15, s15, hb15, hag15, hwCopy, hs15_pc, hs15_reg, hs15_ld, hs15_node, hs15_pres⟩ :=
    step_copy32 hb14 hag14 hplaced hbase8 (hs14_mem ▸ hs12_ld) 0x1e hs14_pc (by decide) (by decide) (by decide)
      (fun k hk => hne_sha (0x1e + 4 * k) hk) 11#5 5#5 a.leaf ((e.cpu.reg 2#5 - 208#64).toNat + 32)
      hs14_a1 hs14_t0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hfitLeaf he.2.2.1 hramLeaf (by unfold Fits; omega) hsp1_8 (stack_sub_ramWin hr (by omega) (by omega))
      hdisj_leaf_sp (sp1_range_apart_code hr (by omega)) (rootAt m a.leaf) hr_leaf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun m' hp' hs' => (dec32_batch1 m' hp' hs').2.1)
      (fun m' hp' hs' => (dec32_batch1 m' hp' hs').2.2.1)
      (fun m' hp' hs' => (dec32_batch1 m' hp' hs').2.2.2.1)
      (fun m' hp' hs' => (dec32_batch1 m' hp' hs').2.2.2.2.1)
      (fun m' hp' hs' => (dec32_batch1 m' hp' hs').2.2.2.2.2.1)
      (fun m' hp' hs' => (dec32_batch1 m' hp' hs').2.2.2.2.2.2.1)
      (fun m' hp' hs' => (dec32_batch1 m' hp' hs').2.2.2.2.2.2.2.1)
      (fun m' hp' hs' => (dec32_batch1 m' hp' hs').2.2.2.2.2.2.2.2.1)
  have hfitTree : a.tree + 1288 ≤ 2 ^ 64 := he.2.1
  have hfitTree8 : Fits a.tree 8 := by unfold Fits; omega
  have hramTree8 : RAMWindow (addr a.tree) 8 := by
    have hlo := (ha.writePerm (addr a.tree) (by dsimp only [spec, MerkleAdd.spec, MerkleAdd.writable]; unfold Within TREE_BYTES MERKLE_DEPTH; rw [addr_toNat_eq_of_lt (by omega)]; omega)).1
    have hhi := (ha.writePerm (addr (a.tree + 7)) (by dsimp only [spec, MerkleAdd.spec, MerkleAdd.writable]; unfold Within TREE_BYTES MERKLE_DEPTH; rw [addr_toNat_eq_of_lt (by omega)]; omega)).1
    rw [hf.read, ramWindowPred, decide_eq_true_eq] at hlo hhi
    unfold RAMWindow at hlo hhi
    rw [addr_toNat_eq_of_lt (by omega)] at hlo
    rw [addr_toNat_eq_of_lt (by omega)] at hhi
    unfold RAMWindow; rw [addr_toNat_eq_of_lt (by omega)]
    exact ⟨hlo.1, by omega⟩
  have hs15_s1 : s15.reg 9#5 = addr a.tree := by
    rw [hs15_reg _ (by decide) (by decide), hs14_reg _ (by decide), hs13_reg_eq]
  have hs15_sp : s15.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by
    rw [hs15_reg _ (by decide) (by decide), hs14_sp]
  have hs15_outside_tree : ∀ j < TREE_BYTES, s15.mem (addr (a.tree + j)) = m (addr (a.tree + j)) := by
    intro j hj
    have hnw : ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 32) 32 (addr (a.tree + j)) := by
      intro hw; exact (ha.stackApart (addr (a.tree + j)) (within_sp1_stack hr (by omega) (addr (a.tree + j)) hw)).2.2
        (by dsimp only [spec, MerkleAdd.spec, MerkleAdd.writable]; unfold Within TREE_BYTES MERKLE_DEPTH at *; rw [addr_toNat_eq_of_lt (by omega)]; omega)
    have hnw64 : ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 112) 88 (addr (a.tree + j)) := by
      intro hw; exact (ha.stackApart (addr (a.tree + j)) (within_sp1_stack hr (by omega) (addr (a.tree + j)) hw)).2.2
        (by dsimp only [spec, MerkleAdd.spec, MerkleAdd.writable]; unfold Within TREE_BYTES MERKLE_DEPTH at *; rw [addr_toNat_eq_of_lt (by omega)]; omega)
    rw [hs15_pres _ hnw, hs14_mem, hs12_outside_saves _ hnw64, ha.memory]

  -- Initialize the aligned little-endian length object before reading the count.
  obtain ⟨mSet, hsSetLen, hbSet, hagSet⟩ :=
    step_base_gpr hb15 hag15 hplaced hbase8 hs15_ld 0x3e hs15_pc
      (by decide) (by decide) (by decide) 0x04000293#32 rfl rfl i_set_len
      (dec32_batch1 m15 hb15.privilege hb15.security).2.2.2.2.2.2.2.2.2.2.2 5#5 64#64
      (by simpa [CPU.reg] using exec_ITYPE (setNextPC m15 (cpuAdvance s15 4).pc) s15 (hag15.regs.next _) 0x040#12 0#5 5#5 .ADDI)
  obtain ⟨sSet, hsSet_def⟩ : ∃ sSet, sSet = cpuStep s15 i_set_len := ⟨_, rfl⟩
  have hsSet_cpu : sSet = cpuPut (cpuAdvance s15 4) 5#5 64#64 := by
    rw [hsSet_def]
    rfl
  rw [← hsSet_cpu] at hagSet
  have hsSet_pc : sSet.pc = caller e + BitVec.ofNat 64 0x42 := by
    rw [hsSet_cpu, cpuPut_pc, cpuAdvance_pc, hs15_pc, hadd4]
  have hsSet_t0 : sSet.reg 5#5 = 64#64 := by rw [hsSet_cpu, cpuPut_reg_eq (by decide)]
  have hsSet_reg (r : Reg) (h : r ≠ 5#5) : sSet.reg r = s15.reg r := by
    rw [hsSet_cpu, cpuPut_reg_ne h, cpuAdvance_reg]
  have hsSet_sp := (hsSet_reg 2#5 (by decide)).trans hs15_sp
  have hsSet_mem : sSet.mem = s15.mem := by rw [hsSet_cpu, cpuPut_mem, cpuAdvance_mem]
  have hevSetLen : mkEvent s15 i_set_len =
      { pc := caller e + BitVec.ofNat 64 0x3e, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs15_pc, hs15_sp]
  have hlen_addr : (e.cpu.reg 2#5 - 208#64) + 96#64 =
      addr ((e.cpu.reg 2#5 - 208#64).toNat + 96) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (96#64 : Addr) = BitVec.ofNat 64 96 from rfl, stack_sub_add_toNat _ 208 96 (by omega) (by decide),
      addr_toNat_eq_of_lt (by rw [hsp1_nat]; omega), hsp1_nat]
  have himm96 : ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 := rfl
  obtain ⟨mLen, hsStoreLen, hbLen, hagLen⟩ :=
    step_c_sdsp hbSet hagSet hplaced hbase8 (hsSet_mem ▸ hs15_ld) 0x42 hsSet_pc
      (by decide) (by decide) (by decide) 0xf096#16 rfl (by decide) 0x0c#6 5#5
      (dec16_batch2 mSet hbSet.misa).2.2.2
      (by rw [hsSet_sp, himm96, hlen_addr]; exact stack_sub_ramWin hr (by decide) (by decide))
      (by rw [hsSet_sp, himm96]; exact stack_sp1_aligned hr 96 (by decide) (by decide))
  obtain ⟨sLen, hsLen_def⟩ : ∃ sLen, sLen = cpuStep sSet i_store_len := ⟨_, rfl⟩
  rw [← hsLen_def] at hagLen
  have hsLen_pc : sLen.pc = caller e + BitVec.ofNat 64 0x44 := by
    rw [hsLen_def]; simp only [cpuStep, cpuAdvance_pc, hsSet_pc, hadd2]
  have hsLen_reg (r : Reg) (h : r ≠ 5#5) : sLen.reg r = s15.reg r := by
    rw [← hsSet_reg r h, hsLen_def]; rfl
  have hsLen_sp := (hsLen_reg 2#5 (by decide)).trans hs15_sp
  have hsLen_s1 := (hsLen_reg 9#5 (by decide)).trans hs15_s1
  have hsLen_mem : sLen.mem = store64Mem s15.mem
      (addr ((e.cpu.reg 2#5 - 208#64).toNat + 96)) 64#64 := by
    rw [hsLen_def]; simp only [cpuStep, hsSet_mem, hsSet_sp, himm96, hlen_addr, hsSet_t0]
  have hlen_fit : Fits ((e.cpu.reg 2#5 - 208#64).toNat + 96) 8 := by
    unfold Fits; rw [hsp1_nat]; omega
  have hsLen_pres (p : Addr) (h : ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 96) 8 p) :
      sLen.mem p = s15.mem p := by
    rw [hsLen_mem]; exact store64Mem_outside _ _ _ hlen_fit p h
  have hsLen_ld := preserveCaller hplaced hs15_ld
    (fun p him => hsLen_pres p (fun h => sp1_range_apart_code hr (off := 96) (len := 8) (by decide) p h him))
  have treeAwayLen (j : Nat) (hj : j < TREE_BYTES) :
      ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 96) 8 (addr (a.tree + j)) := by
    intro h
    apply (ha.stackApart _ (within_sp1_stack hr (off := 96) (len := 8) (by decide) _ h)).2.2
    change Within a.tree TREE_BYTES (addr (a.tree + j))
    unfold Within
    rw [addr_toNat_eq_of_lt (by unfold TREE_BYTES MERKLE_DEPTH at hj; omega)]
    omega
  have hevStoreLen : mkEvent sSet i_store_len =
      { pc := caller e + BitVec.ofNat 64 0x42, sp := e.cpu.reg 2#5 - 208#64,
        accesses := [⟨true, e.cpu.reg 2#5 - 208#64 + 96#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hsSet_pc, hsSet_sp, himm96]


  -- 0x44: ld s2(18), 0(s1(9))
  obtain ⟨m16, hsLenStep, hb16, hag16⟩ := step_ld_8 hbLen hagLen hplaced hbase8 hsLen_ld 0x44 hsLen_pc (by decide) (by decide) (by decide)
    0x0004b903#32 rfl rfl 0x000#12 9#5 18#5 (dec32_batch1 mLen hbLen.privilege hbLen.security).2.2.2.2.2.2.2.2.2.1
    (by rw [hsLen_s1, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hramTree8)
    (by rw [hsLen_s1, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, addr_toNat_eq_of_lt (by omega)]; exact he.1)
  obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = cpuStep sLen i_ld_s2_s1 := ⟨_, rfl⟩
  rw [← hs16_def] at hag16
  have hs16_pc : s16.pc = caller e + BitVec.ofNat 64 0x48 := by
    rw [hs16_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hsLen_pc, hadd4]
  have hs16_s2 : s16.reg 18#5 = BitVec.ofNat 64 (u64At m a.tree) := by
    rw [hs16_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hsLen_s1,
      show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    have hc : read64Mem sLen.mem (addr a.tree) = read64Mem m (addr a.tree) := by
      apply congrArg_read64Mem; intro j hj; rw [addr_add_eq_nat (by omega)]
      rw [hsLen_pres _ (treeAwayLen j (by unfold TREE_BYTES MERKLE_DEPTH; omega))]
      exact hs15_outside_tree j (by unfold TREE_BYTES MERKLE_DEPTH; omega)
    rw [hc, read64Mem_eq_ofNat_u64At m a.tree hfitTree8]
  have hs16_reg : ∀ reg, reg ≠ 18#5 → s16.reg reg = sLen.reg reg := fun reg hne => by
    rw [hs16_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hne, cpuAdvance_reg]
  have hs16_mem : s16.mem = sLen.mem := by rw [hs16_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem]
  have hev14 : mkEvent sLen i_ld_s2_s1 = ({ pc := caller e + BitVec.ofNat 64 0x44, sp := e.cpu.reg 2#5 - 208#64, accesses := [⟨false, addr a.tree, 8⟩], target := none } : Event) := by
    simp only [mkEvent, instrAccesses, hsLen_pc, hsLen_sp, hsLen_s1,
      show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; rfl
  -- 0x48: c.addi s2(18), 1
  have hstep16 : ∃ m', stepScalar.run m16 = .ok (some i_addi_s2_1) m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuStep s16 i_addi_s2_1) := by
    have hsp := step_rvc_gpr hb16 hag16 hplaced hbase8 (hs16_mem ▸ hsLen_ld) 0x48 hs16_pc (by decide) (by decide) (by decide)
      0x0905#16 rfl (by decide) i_addi_s2_1 (dec16_batch2 m16 hb16.misa).2.1
      (.Make_instruction_I (.ITYPE (0x001#12, .Regidx 18#5, .Regidx 18#5, .ADDI))) 18#5
      (s16.reg 18#5 + (0x001#12 : BitVec 12).signExtend 64) rfl
      (exec_ITYPE (setNextPC m16 (cpuAdvance s16 2).pc) s16 (hag16.regs.next _) 0x001#12 18#5 18#5 .ADDI)
    simpa only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = (0x001#12 : BitVec 12).signExtend 64 from rfl] using hsp
  obtain ⟨m17, hs16, hb17, hag17⟩ := hstep16
  obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = cpuStep s16 i_addi_s2_1 := ⟨_, rfl⟩
  rw [← hs17_def] at hag17
  have hs17_pc : s17.pc = caller e + BitVec.ofNat 64 0x4a := by
    rw [hs17_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs16_pc, hadd2]
  have hs17_s2 : s17.reg 18#5 = BitVec.ofNat 64 (expectedSize m a.tree) := by
    rw [hs17_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs16_s2,
      show (0x01#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 1 from rfl]
    unfold expectedSize
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hs17_reg : ∀ reg, reg ≠ 18#5 → s17.reg reg = s16.reg reg := fun reg hne => by
    rw [hs17_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hne, cpuAdvance_reg]
  have hs17_mem : s17.mem = sLen.mem := by rw [hs17_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs16_mem]
  have hev15 : mkEvent s16 i_addi_s2_1 = { pc := caller e + BitVec.ofNat 64 0x48, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs16_pc, hs16_reg 2#5 (by decide), hsLen_sp]
  -- 0x4a: sd s2(18), 0(s1(9))
  have hs17_s1 : s17.reg 9#5 = addr a.tree := by rw [hs17_reg _ (by decide), hs16_reg _ (by decide), hsLen_s1]
  have hs17_sp : s17.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by rw [hs17_reg _ (by decide), hs16_reg _ (by decide), hsLen_sp]
  obtain ⟨m18, hs17, hb18, hag18⟩ := step_sd_8 hb17 hag17 hplaced hbase8 (hs17_mem ▸ hsLen_ld) 0x4a hs17_pc (by decide) (by decide) (by decide)
    0x0124b023#32 rfl rfl 0x000#12 18#5 9#5 (dec32_batch1 m17 hb17.privilege hb17.security).2.2.2.2.2.2.2.2.2.2.1
    (by rw [hs17_s1, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; exact hramTree8)
    (by rw [hs17_s1, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, addr_toNat_eq_of_lt (by omega)]; exact he.1)
  obtain ⟨s18, hs18_def⟩ : ∃ s18, s18 = cpuStep s17 i_sd_s2_s1 := ⟨_, rfl⟩
  rw [← hs18_def] at hag18
  have hs18_pc : s18.pc = caller e + BitVec.ofNat 64 0x4e := by
    rw [hs18_def]; simp only [cpuStep]; rw [cpuAdvance_pc, hs17_pc, hadd4]
  have hs18_reg (reg : Reg) : s18.reg reg = s17.reg reg := by rw [hs18_def]; dsimp only [cpuStep]; rfl
  have hs18_mem : s18.mem = store64Mem sLen.mem (addr a.tree) (BitVec.ofNat 64 (expectedSize m a.tree)) := by
    rw [hs18_def]; simp only [cpuStep]; rw [hs17_mem, hs17_s1, hs17_s2,
      show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs18_pres : ∀ p, ¬Within a.tree 8 p → s18.mem p = sLen.mem p := fun p hp => by
    rw [hs18_mem]; exact store64Mem_outside _ _ _ hfitTree8 p hp
  have hs18_ld : CallerLoaded (caller e) e.base s18.mem := by
    apply preserveCaller hplaced hsLen_ld
    intro p him
    apply hs18_pres
    intro hp
    apply ha.dataApart p _ (hr.callerImage him)
    change Within a.tree TREE_BYTES p
    unfold Within TREE_BYTES MERKLE_DEPTH at *
    omega
  have hev16 : mkEvent s17 i_sd_s2_s1 = ({ pc := caller e + BitVec.ofNat 64 0x4a, sp := e.cpu.reg 2#5 - 208#64, accesses := [⟨true, addr a.tree, 8⟩], target := none } : Event) := by
    simp only [mkEvent, instrAccesses, hs17_pc, hs17_sp, hs17_s1,
      show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; rfl
  -- 0x4e: c.li s3(19), 0
  have hstep18 : ∃ m', stepScalar.run m18 = .ok (some i_li_s3_0) m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuStep s18 i_li_s3_0) := by
    have hsp := step_rvc_gpr hb18 hag18 hplaced hbase8 hs18_ld 0x4e hs18_pc (by decide) (by decide) (by decide)
      0x4981#16 rfl (by decide) i_li_s3_0 (dec16_batch2 m18 hb18.misa).2.2.1
      (.Make_instruction_I (.ITYPE (0x000#12, .Regidx 0#5, .Regidx 19#5, .ADDI))) 19#5
      ((0x000#12 : BitVec 12).signExtend 64) rfl
      (by simpa [CPU.reg] using exec_ITYPE (setNextPC m18 (cpuAdvance s18 2).pc) s18 (hag18.regs.next _) 0x000#12 0#5 19#5 .ADDI)
    simpa only [cpuStep, show (0x00#6 : BitVec 6).signExtend 64 = (0x000#12 : BitVec 12).signExtend 64 from rfl] using hsp
  obtain ⟨m19, hs18, hb19, hag19⟩ := hstep18
  obtain ⟨s19, hs19_def⟩ : ∃ s19, s19 = cpuStep s18 i_li_s3_0 := ⟨_, rfl⟩
  rw [← hs19_def] at hag19
  have hs19_pc : s19.pc = caller e + BitVec.ofNat 64 0x50 := by
    rw [hs19_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs18_pc, hadd2]
  have hs19_s3 : s19.reg 19#5 = 0#64 := by
    rw [hs19_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide)]; rfl
  have hs19_reg : ∀ reg, reg ≠ 19#5 → s19.reg reg = s18.reg reg := fun reg hne => by
    rw [hs19_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hne, cpuAdvance_reg]
  have hs19_mem : s19.mem = s18.mem := by rw [hs19_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem]
  have hev17 : mkEvent s18 i_li_s3_0 = { pc := caller e + BitVec.ofNat 64 0x4e, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs18_pc, hs18_reg, hs17_sp]
  have hs12_slot_ok (k : Nat) (hk : 112 ≤ k ∧ k + 8 ≤ 200) :
      read64Mem s19.mem (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 k) =
      read64Mem s12.mem (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 k) := by
    apply congrArg_read64Mem; intro j hj
    rw [sp1_add_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hj_nat := stack_sub_add_toNat (e.cpu.reg 2#5) 832 (624 + k + j) (by omega) (by omega)
    have hnw_tree : ¬Within a.tree 8 (e.cpu.reg 2#5 - 832#64 + BitVec.ofNat 64 (624 + k + j)) := by
      intro hw
      apply (ha.stackApart _ (stack_pred_of_sub hr (624 + k + j) (by omega))).2.2
      change Within a.tree TREE_BYTES _
      unfold Within TREE_BYTES MERKLE_DEPTH at *; omega
    have hnw_32 : ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 32) 32 (e.cpu.reg 2#5 - 832#64 + BitVec.ofNat 64 (624 + k + j)) := by
      intro hw; unfold Within at hw; rw [hj_nat, hsp1_nat] at hw; omega
    rw [hs19_mem, hs18_pres _ hnw_tree, hsLen_pres _ (by intro h; unfold Within at h; rw [hj_nat, hsp1_nat] at h; omega), hs15_pres _ hnw_32, hs14_mem]
  have hs19_sp : s19.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by rw [hs19_reg _ (by decide), hs18_reg, hs17_sp]
  have hs19_s1 : s19.reg 9#5 = addr a.tree := by rw [hs19_reg _ (by decide), hs18_reg, hs17_s1]
  have hs19_s2 : s19.reg 18#5 = BitVec.ofNat 64 (expectedSize m a.tree) := by
    rw [hs19_reg _ (by decide), hs18_reg, hs17_s2]
  have hslot_from_12 (off_s : Nat) (h1 : 112 ≤ off_s) (h2 : off_s + 8 ≤ 200) :
      read64Mem s19.mem (s19.reg 2#5 + BitVec.ofNat 64 off_s) =
      read64Mem s12.mem (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 off_s) := by
    rw [hs19_sp]; exact hs12_slot_ok off_s ⟨h1, h2⟩
  have hpres_sp1_node : HoldsRoot s19.mem ((e.cpu.reg 2#5 - 208#64).toNat + 32) (rootAt m a.leaf) := by
    apply holdsRoot_congr (m₁ := s15.mem)
    · intro i hi
      let q := addr ((e.cpu.reg 2#5 - 208#64).toNat + 32 + i)
      have hq : q.toNat = (e.cpu.reg 2#5 - 208#64).toNat + 32 + i :=
        addr_toNat_eq_of_lt (by rw [hsp1_nat]; omega)
      have hnLen : ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 96) 8 q := by
        unfold Within; rw [hq]; omega
      have hnTree : ¬Within a.tree 8 q := by
        intro hw
        apply (ha.stackApart q (within_sp1_stack (off := 32) (len := 32) hr (by decide) q
          (by unfold Within; rw [hq]; omega))).2.2
        change Within a.tree TREE_BYTES q
        unfold Within TREE_BYTES MERKLE_DEPTH at *
        omega
      exact ((congrFun hs19_mem q).trans ((hs18_pres q hnTree).trans (hsLen_pres q hnLen))).symm
    · exact hs15_node
  have hsz_lt : expectedSize m a.tree < 2 ^ 64 := by
    unfold expectedSize; have := he.1; omega
  have hholds_sz : HoldsU64 s19.mem a.tree (expectedSize m a.tree) := by
    refine ⟨hsz_lt, ?_⟩
    rw [hs19_mem, hs18_mem, u64At_store64Mem _ _ _ hfitTree8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hholds_len : HoldsU64 s19.mem ((e.cpu.reg 2#5 - 208#64).toNat + 96) 64 := by
    refine ⟨by decide, ?_⟩
    rw [hs19_mem, u64At_congr (m2 := sLen.mem)]
    · rw [hsLen_mem, u64At_store64Mem _ _ _ hlen_fit]; rfl
    · intro i hi
      apply hs18_pres
      intro h
      have hstack : stack e (addr ((e.cpu.reg 2#5 - 208#64).toNat + 96 + i)) := by
        apply within_sp1_stack hr (off := 96) (len := 8) (by decide)
        unfold Within; rw [addr_toNat_eq_of_lt (by rw [hsp1_nat]; omega)]
        omega
      apply (ha.stackApart _ hstack).2.2
      change Within a.tree TREE_BYTES _
      unfold Within TREE_BYTES MERKLE_DEPTH at *
      omega
  have hholds_br : ∀ i : Fin MERKLE_DEPTH, HoldsRoot s19.mem (a.tree + 8 + 32 * i.val) (rootAt m (a.tree + 8 + 32 * i.val)) := by
    intro i
    apply holdsRoot_congr (m₁ := m)
    · intro j hj
      have hi : i.val < 40 := i.isLt
      have hnw_t : ¬Within a.tree 8 (addr (a.tree + 8 + 32 * i.val + j)) := by
        intro hw; unfold Within at hw; rw [addr_toNat_eq_of_lt (by omega)] at hw; omega
      rw [hs19_mem, hs18_pres _ hnw_t, show a.tree + 8 + 32 * i.val + j = a.tree + (8 + 32 * i.val + j) by omega,
        hsLen_pres _ (treeAwayLen (8 + 32 * i.val + j) (by unfold TREE_BYTES MERKLE_DEPTH; have := i.isLt; omega)),
        hs15_outside_tree (8 + 32 * i.val + j) (by unfold TREE_BYTES MERKLE_DEPTH at *; have := i.isLt; omega)]
    · exact rootAt_holdsRoot m (a.tree + 8 + 32 * i.val)
  have h_out : ∀ p, ¬Within a.tree TREE_BYTES p → ¬stack e p → s19.mem p = m p := by
    intro p hnt hns
    have hnw_t : ¬Within a.tree 8 p := fun hw => hnt (by unfold Within TREE_BYTES MERKLE_DEPTH at *; omega)
    have hnw_32 : ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 32) 32 p := fun hw => hns (within_sp1_stack hr (by omega) p hw)
    have hnw_64 : ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 112) 88 p := fun hw => hns (within_sp1_stack hr (by omega) p hw)
    rw [hs19_mem, hs18_pres p hnw_t, hsLen_pres p (fun h => hns (within_sp1_stack hr (off := 96) (len := 8) (by decide) p h)), hs15_pres p hnw_32, hs14_mem, hs12_outside_saves p hnw_64, ha.memory]
  have hr19_pres : ∀ r, r ∈ ([3, 4, 8, 27] : List Nat) →
      s19.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have : r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27 := by simpa using hr_mem
    rcases this with rfl | rfl | rfl | rfl <;>
    · rw [hs19_reg _ (by decide), hs18_reg, hs17_reg _ (by decide), hs16_reg _ (by decide),
        hsLen_reg _ (by decide), hs15_reg _ (by decide) (by decide), hs14_reg _ (by decide), hs13_reg _ (by decide), hs12_reg _ (by decide)]
  have hloopInv : LoopState e m a 0 (expectedSize m a.tree) (rootAt m a.leaf) s19 :=
    { pc := hs19_pc
      sp := hs19_sp
      s1 := hs19_s1
      s2 := hs19_s2
      s3 := hs19_s3
      gp_eq := hr19_pres 3 (by decide)
      tp_eq := hr19_pres 4 (by decide)
      s0_eq := hr19_pres 8 (by decide)
      s11_eq := hr19_pres 27 (by decide)
      loaded := hs19_mem ▸ hs18_ld
      savedRa  := by rw [hslot_from_12 112 (by omega) (by omega)]; exact hps.savedRa
      savedS1  := by rw [hslot_from_12 120 (by omega) (by omega)]; exact hps.savedS1
      savedS2  := by rw [hslot_from_12 128 (by omega) (by omega)]; exact hps.savedS2
      savedS3  := by rw [hslot_from_12 136 (by omega) (by omega)]; exact hps.savedS3
      savedS4  := by rw [hslot_from_12 144 (by omega) (by omega)]; exact hps.savedS4
      savedS5  := by rw [hslot_from_12 152 (by omega) (by omega)]; exact hps.savedS5
      savedS6  := by rw [hslot_from_12 160 (by omega) (by omega)]; exact hps.savedS6
      savedS7  := by rw [hslot_from_12 168 (by omega) (by omega)]; exact hps.savedS7
      savedS8  := by rw [hslot_from_12 176 (by omega) (by omega)]; exact hps.savedS8
      savedS9  := by rw [hslot_from_12 184 (by omega) (by omega)]; exact hps.savedS9
      savedS10 := by rw [hslot_from_12 192 (by omega) (by omega)]; exact hps.savedS10
      holdsNode := hpres_sp1_node
      holdsLen := hholds_len
      holdsSize := hholds_sz
      holdsBranch := fun i => by rw [readBranch_get]; exact hholds_br i
      outside := h_out }
  refine ⟨m19, s19, hb19, hag19, hloopInv, fun mf sf evsTail htail => ?_⟩
  have wlen := SailWalk.step' (by rw [hsLen_pc]; exact hne_sha 0x44 (by decide)) hsLenStep rfl hs16_def hag16
    (SailWalk.step' (by rw [hs16_pc]; exact hne_sha 0x48 (by decide)) hs16 rfl hs17_def hag17
      (SailWalk.step' (by rw [hs17_pc]; exact hne_sha 0x4a (by decide)) hs17 rfl hs18_def hag18
        (SailWalk.step' (by rw [hs18_pc]; exact hne_sha 0x4e (by decide)) hs18 rfl hs19_def hag19 htail)))
  have w14 := hwCopy mf sf _
    (SailWalk.step' (by rw [hs15_pc]; exact hne_sha 0x3e (by decide)) hsSetLen rfl hsSet_def hagSet
      (SailWalk.step' (by rw [hsSet_pc]; exact hne_sha 0x42 (by decide)) hsStoreLen rfl hsLen_def hagLen wlen))
  have w12 := SailWalk.step' (by rw [hs12_pc]; exact hne_sha 0x18 (by decide)) hs12 rfl hs13_def hag13
    (SailWalk.step' (by rw [hs13_pc]; exact hne_sha 0x1a (by decide)) hs13 rfl hs14_def hag14 w14)
  have w0 := hwSaves mf sf _ w12
  have hsp32_eq : addr ((e.cpu.reg 2#5 - 208#64).toNat + 32) = (e.cpu.reg 2#5 - 208#64) + 32#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (32#64 : Addr) = BitVec.ofNat 64 32 from rfl, sp1_add_eq,
      stack_sub_add_toNat _ 832 (624 + 32) (by omega) (by omega),
      addr_toNat_eq_of_lt (by rw [hsp1_nat]; omega), hsp1_nat]
    omega
  simpa only [prologueEvents, hev12, hev13, hev14, hev15, hev16, hev17, hevSetLen, hevStoreLen, hs14_sp, hsp32_eq,
    List.cons_append, List.nil_append, List.append_assoc] using w0

end Lantern.Proofs.RISCV64.lantern_merkle_add
