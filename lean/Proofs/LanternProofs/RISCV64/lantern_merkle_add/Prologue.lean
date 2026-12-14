import LanternProofs.RISCV64.lantern_merkle_add.Execution
import LanternReference.MerkleAdd

/-! Frame construction for the production Merkle caller. -/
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

abbrev i_sp_sub208 : instruction := .Make_instruction_C (.C_ADDI16SP 0x33#6)
abbrev i_sdsp_112 : instruction := .Make_instruction_C (.C_SDSP (0x0e#6, .Regidx 1#5))
abbrev i_sdsp_120 : instruction := .Make_instruction_C (.C_SDSP (0x0f#6, .Regidx 9#5))
abbrev i_sdsp_128 : instruction := .Make_instruction_C (.C_SDSP (0x10#6, .Regidx 18#5))
abbrev i_sdsp_136 : instruction := .Make_instruction_C (.C_SDSP (0x11#6, .Regidx 19#5))
abbrev i_sdsp_144 : instruction := .Make_instruction_C (.C_SDSP (0x12#6, .Regidx 20#5))
abbrev i_sdsp_152 : instruction := .Make_instruction_C (.C_SDSP (0x13#6, .Regidx 21#5))
abbrev i_sdsp_160 : instruction := .Make_instruction_C (.C_SDSP (0x14#6, .Regidx 22#5))
abbrev i_sdsp_168 : instruction := .Make_instruction_C (.C_SDSP (0x15#6, .Regidx 23#5))
abbrev i_sdsp_176 : instruction := .Make_instruction_C (.C_SDSP (0x16#6, .Regidx 24#5))
abbrev i_sdsp_184 : instruction := .Make_instruction_C (.C_SDSP (0x17#6, .Regidx 25#5))
abbrev i_sdsp_192 : instruction := .Make_instruction_C (.C_SDSP (0x18#6, .Regidx 26#5))

set_option linter.unusedSimpArgs false in
private theorem dec16_batch1 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x7155#16).run s = .ok i_sp_sub208 s ∧
    (ext_decode_compressed 0xf886#16).run s = .ok i_sdsp_112 s ∧
    (ext_decode_compressed 0xfca6#16).run s = .ok i_sdsp_120 s ∧
    (ext_decode_compressed 0xe14a#16).run s = .ok i_sdsp_128 s ∧
    (ext_decode_compressed 0xe54e#16).run s = .ok i_sdsp_136 s ∧
    (ext_decode_compressed 0xe952#16).run s = .ok i_sdsp_144 s ∧
    (ext_decode_compressed 0xed56#16).run s = .ok i_sdsp_152 s ∧
    (ext_decode_compressed 0xf15a#16).run s = .ok i_sdsp_160 s ∧
    (ext_decode_compressed 0xf55e#16).run s = .ok i_sdsp_168 s ∧
    (ext_decode_compressed 0xf962#16).run s = .ok i_sdsp_176 s ∧
    (ext_decode_compressed 0xfd66#16).run s = .ok i_sdsp_184 s ∧
    (ext_decode_compressed 0xe1ea#16).run s = .ok i_sdsp_192 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

abbrev store8Fun (mem : Lantern.Reference.Memory) (a v : BitVec 64) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 7#64 then v.extractLsb' 56 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a then v.extractLsb' 0 8
    else mem p

theorem store8Fun_eq_store64Mem (mem : Lantern.Reference.Memory) (a v : BitVec 64) :
    store8Fun mem a v = store64Mem mem a v := rfl

theorem step_c_sdsp {caller short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow caller 274) (hbase8 : caller.toNat % 2 = 0)
    (hload : CallerLoaded caller short s.mem)
    (off : Nat) (hpc : s.pc = caller + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ 272) (hoff2 : off % 2 = 0)
    (fixed : off + 1 < 0x88 ∨ 0x90 ≤ off)
    (hw : BitVec 16) (hhw : fixedHalfAt off = hw) (hrvc : isRVC hw = true)
    (imm6 : BitVec 6) (rs2 : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2)))) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2)))) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 fixed hhw hrvc
  have himm := sdsp_imm_eq imm6
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2
    (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2))) rs2 2#5 ((imm6 +++ 0#3).zeroExtend 12)
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr _ hdec hret, hb', ?_⟩
  simpa only [cpuStep, himm, ← store8Fun_eq_store64Mem] using hag'

private theorem stack_sub_add_toNat (sp0 : Addr) (k off : Nat)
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

private theorem sp1_add_eq (sp0 : Addr) (off : Nat) :
    sp0 - 208#64 + BitVec.ofNat 64 off = sp0 - 832#64 + BitVec.ofNat 64 (624 + off) := by
  rw [BitVec.ofNat_add]
  bv_omega

private theorem addr_toNat_eq_of_lt {x : Nat} (hx : x < 2 ^ 64) : (addr x).toNat = x := by
  unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]


theorem preserveCaller {caller short : Addr} {m0 m1 : Lantern.Reference.Memory}
    (hplaced : RAMWindow caller 274) (hload : CallerLoaded caller short m0)
    (untouched : ∀ p, Within caller.toNat 272 p → m1 p = m0 p) :
    CallerLoaded caller short m1 := by
  intro j hj
  have hno := hplaced.noWrap
  rw [untouched, hload j hj]
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def prologueSavesEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 208#64
  [ { pc := base + BitVec.ofNat 64 0x00, sp := sp0, accesses := [], target := none },
    { pc := base + BitVec.ofNat 64 0x02, sp := sp1, accesses := [⟨true, sp1 + 112#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x04, sp := sp1, accesses := [⟨true, sp1 + 120#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x06, sp := sp1, accesses := [⟨true, sp1 + 128#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x08, sp := sp1, accesses := [⟨true, sp1 + 136#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x0a, sp := sp1, accesses := [⟨true, sp1 + 144#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x0c, sp := sp1, accesses := [⟨true, sp1 + 152#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x0e, sp := sp1, accesses := [⟨true, sp1 + 160#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x10, sp := sp1, accesses := [⟨true, sp1 + 168#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x12, sp := sp1, accesses := [⟨true, sp1 + 176#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x14, sp := sp1, accesses := [⟨true, sp1 + 184#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x16, sp := sp1, accesses := [⟨true, sp1 + 192#64, 8⟩], target := none } ]

structure PrologueSavedState (caller : Addr) (e : Lantern.Proofs.RISCV64.Contract.Env) (s : CPU) : Prop where
  pc : s.pc = caller + BitVec.ofNat 64 0x18
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 208#64
  reg_ne2 : ∀ r, r ≠ 2#5 → s.reg r = e.cpu.reg r
  loaded : CallerLoaded caller e.base s.mem
  outsideSaves : ∀ p, ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 112) 88 p → s.mem p = e.cpu.mem p
  savedRa  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 112#64) = e.cpu.reg 1#5
  savedS1  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 120#64) = e.cpu.reg 9#5
  savedS2  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 128#64) = e.cpu.reg 18#5
  savedS3  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 136#64) = e.cpu.reg 19#5
  savedS4  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 144#64) = e.cpu.reg 20#5
  savedS5  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 152#64) = e.cpu.reg 21#5
  savedS6  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 160#64) = e.cpu.reg 22#5
  savedS7  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 168#64) = e.cpu.reg 23#5
  savedS8  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 176#64) = e.cpu.reg 24#5
  savedS9  : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 184#64) = e.cpu.reg 25#5
  savedS10 : read64Mem s.mem (e.cpu.reg 2#5 - 208#64 + 192#64) = e.cpu.reg 26#5

private theorem congrArg_read64Mem {m1 m2 : Lantern.Reference.Memory} {a : Addr}
    (h : ∀ j < 8, m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    read64Mem m1 a = read64Mem m2 a := by
  have b0 := h 0 (by omega); simp only [BitVec.add_zero] at b0
  have b1 := h 1 (by omega); have b2 := h 2 (by omega); have b3 := h 3 (by omega)
  have b4 := h 4 (by omega); have b5 := h 5 (by omega); have b6 := h 6 (by omega); have b7 := h 7 (by omega)
  simp only [read64Mem, b0, b1, b2, b3, b4, b5, b6, b7]

theorem runSave {e : Lantern.Proofs.RISCV64.Contract.Env}
    (caller : Addr) (hplaced : RAMWindow caller 274) (hbase8 : caller.toNat % 2 = 0)
    (hboard0 : ScalarBoard e.sail) (hview0 : StateAgrees ramWindowPred e.sail e.cpu)
    (hload0 : CallerLoaded caller e.base e.cpu.mem)
    (hpc0 : e.cpu.pc = caller + BitVec.ofNat 64 0)
    (hlo_stk : 0x80000000 + 832 ≤ (e.cpu.reg 2#5).toNat)
    (hhi_stk : (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (spAligned : (e.cpu.reg 2#5).toNat % 16 = 0)
    (stackApart : ∀ p, Within ((e.cpu.reg 2#5).toNat - 208) 208 p →
      ¬Within caller.toNat 272 p)
    (hne_sha : ∀ off, off < 272 → caller + BitVec.ofNat 64 off ≠ e.base) :
    ∃ m' s', ScalarBoard m' ∧ StateAgrees ramWindowPred m' s' ∧ PrologueSavedState caller e s' ∧
      (∀ mf sf evsTail, SailWalk e.textBytes (Lantern.RISCV64.lantern_sha256_short.shaAddress e) e.base m' s' mf sf evsTail →
        SailWalk e.textBytes (Lantern.RISCV64.lantern_sha256_short.shaAddress e) e.base e.sail e.cpu mf sf (prologueSavesEvents caller (e.cpu.reg 2#5) ++ evsTail)) := by
  have hsp1_nat : (e.cpu.reg 2#5 - 208#64).toNat = (e.cpu.reg 2#5).toNat - 208 := by
    rw [BitVec.toNat_sub, show (208#64 : Addr).toNat = 208 from rfl]
    have hsum : 2 ^ 64 - 208 + (e.cpu.reg 2#5).toNat = 2 ^ 64 + ((e.cpu.reg 2#5).toNat - 208) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hadd2 (k : Nat) : (caller + BitVec.ofNat 64 k) + 2#64 = caller + BitVec.ofNat 64 (k + 2) := by
    rw [BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  have hstep0 : ∃ m', stepScalar.run e.sail = .ok (some i_sp_sub208) m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuStep e.cpu i_sp_sub208) := by
    have hsp := step_rvc_gpr hboard0 hview0 hplaced hbase8 hload0 0 hpc0 (by decide) (by decide) (by decide)
      0x7155#16 rfl (by decide) i_sp_sub208 (dec16_batch1 e.sail hboard0.misa).1
      (.Make_instruction_I (.ITYPE (0xf30#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
      (e.cpu.reg 2#5 + (0xf30#12 : BitVec 12).signExtend 64) rfl
      (exec_ITYPE (setNextPC e.sail (cpuAdvance e.cpu 2).pc) e.cpu (hview0.regs.next _) 0xf30#12 2#5 2#5 .ADDI)
    simpa only [cpuStep, show ((0x33#6 : BitVec 6) +++ 0#4).signExtend 64 = (0xf30#12 : BitVec 12).signExtend 64 from by decide] using hsp
  obtain ⟨m1, hs0, hb1, hag1⟩ := hstep0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu i_sp_sub208 := ⟨_, rfl⟩
  rw [← hs1_def] at hag1
  have hs1_pc : s1.pc = caller + BitVec.ofNat 64 2 := by
    rw [hs1_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, hadd2]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by
    rw [hs1_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide),
      show ((0x33#6 : BitVec 6) +++ 0#4).signExtend 64 = (0xFFFFFFFFFFFFFF30#64 : Addr) from by decide]
    bv_omega
  have hs1_reg : ∀ reg, reg ≠ 2#5 → s1.reg reg = e.cpu.reg reg := fun reg hne => by
    rw [hs1_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hne, cpuAdvance_reg]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem]
  have hev0 : mkEvent e.cpu i_sp_sub208 = { pc := caller + BitVec.ofNat 64 0, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hpc0]
  have sdsp_step : ∀ {m_cur : SailMachine} {s_cur : CPU} {off : Nat} {imm6 : BitVec 6} {rs2 : Reg} (slotOff : Nat),
      ScalarBoard m_cur → StateAgrees ramWindowPred m_cur s_cur →
      CallerLoaded caller e.base s_cur.mem →
      s_cur.pc = caller + BitVec.ofNat 64 off → s_cur.reg 2#5 = e.cpu.reg 2#5 - 208#64 →
      off + 2 ≤ 272 → off % 2 = 0 → off + 1 < 0x88 → isRVC (fixedHalfAt off) = true →
      (ext_decode_compressed (fixedHalfAt off)).run m_cur = .ok (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2))) m_cur →
      (imm6 +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 slotOff → 112 ≤ slotOff → slotOff + 8 ≤ 200 → slotOff % 8 = 0 →
      ∃ m' s', ScalarBoard m' ∧ StateAgrees ramWindowPred m' s' ∧
        stepScalar.run m_cur = .ok (some (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2)))) m' ∧
        s' = cpuStep s_cur (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2))) ∧
        s'.pc = caller + BitVec.ofNat 64 (off + 2) ∧ (∀ reg, s'.reg reg = s_cur.reg reg) ∧
        CallerLoaded caller e.base s'.mem ∧
        read64Mem s'.mem (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 slotOff) = s_cur.reg rs2 ∧
        (∀ p, ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + slotOff) 8 p → s'.mem p = s_cur.mem p) ∧
        mkEvent s_cur (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2))) =
          { pc := caller + BitVec.ofNat 64 off, sp := e.cpu.reg 2#5 - 208#64,
            accesses := [⟨true, e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 slotOff, 8⟩], target := none } := by
    intro m_cur s_cur off imm6 rs2 slotOff hb_c hag_c hld_c hpc_c hsp_c hfit hoff2 earlier hrvc hdec himm hsl64 hsl200 hsl8
    have hwin : RAMWindow (s_cur.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64) 8 := by
      rw [hsp_c, himm]; have toNat := stack_sub_add_toNat (e.cpu.reg 2#5) 208 slotOff (by omega) (by omega)
      change 0x80000000 ≤ (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 slotOff).toNat ∧
        (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 slotOff).toNat + 8 ≤ 0x100000000
      rw [toNat]
      omega
    have hal : (s_cur.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
      rw [hsp_c, himm]; rw [stack_sub_add_toNat (e.cpu.reg 2#5) 208 slotOff (by omega) (by omega)]
      omega
    obtain ⟨m', hs_step, hb', hag'⟩ := step_c_sdsp hb_c hag_c hplaced hbase8 hld_c off hpc_c hfit hoff2 (Or.inl earlier)
      (fixedHalfAt off) rfl hrvc imm6 rs2 hdec hwin hal
    obtain ⟨s', hs'_def⟩ : ∃ s', s' = cpuStep s_cur (.Make_instruction_C (.C_SDSP (imm6, .Regidx rs2))) := ⟨_, rfl⟩
    rw [← hs'_def] at hag'
    have hdst_eq : e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 slotOff = addr ((e.cpu.reg 2#5 - 208#64).toNat + slotOff) := by
      apply BitVec.eq_of_toNat_eq
      rw [sp1_add_eq, stack_sub_add_toNat _ 832 (624 + slotOff) (by omega) (by omega),
        addr_toNat_eq_of_lt (by omega), hsp1_nat]
      omega
    have hfit_slot : Fits ((e.cpu.reg 2#5 - 208#64).toNat + slotOff) 8 := by unfold Fits; omega
    have hs'_mem : s'.mem = store64Mem s_cur.mem (addr ((e.cpu.reg 2#5 - 208#64).toNat + slotOff)) (s_cur.reg rs2) := by
      rw [hs'_def]; simp only [cpuStep]; rw [hsp_c, himm, hdst_eq]
    have hpres : ∀ p, ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + slotOff) 8 p → s'.mem p = s_cur.mem p := by
      intro p hp; rw [hs'_mem]; exact store64Mem_outside _ _ _ hfit_slot p hp
    have hld' : CallerLoaded caller e.base s'.mem :=
      preserveCaller hplaced hld_c (fun p image => hpres p (fun hw => by
        apply stackApart p _ image
        unfold Within at hw ⊢
        rw [hsp1_nat] at hw
        omega))
    have hread : read64Mem s'.mem (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 slotOff) = s_cur.reg rs2 := by
      rw [hs'_mem, hdst_eq]
      apply BitVec.eq_of_toNat_eq
      rw [read64Mem_eq_u64At _ _ hfit_slot, u64At_store64Mem _ _ _ hfit_slot]
    refine ⟨m', s', hb', hag', hs_step, hs'_def, ?_, ?_, hld', hread, hpres, ?_⟩
    · rw [hs'_def]; simp only [cpuStep, cpuAdvance_pc, hpc_c, hadd2]
    · intro reg; rw [hs'_def]; dsimp only [cpuStep]; rfl
    · simp only [mkEvent, instrAccesses, hpc_c, hsp_c, himm]
  obtain ⟨m2, s2, hb2, hag2, hs1, hs2_def, hs2_pc, hs2_reg, hs2_ld, hs2_64, hs2_pres, hev1⟩ :=
    sdsp_step 112 hb1 hag1 (hs1_mem ▸ hload0) hs1_pc hs1_sp (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m1 hb1.misa).2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m3, s3, hb3, hag3, hs2, hs3_def, hs3_pc, hs3_reg, hs3_ld, hs3_72, hs3_pres, hev2⟩ :=
    sdsp_step 120 hb2 hag2 hs2_ld hs2_pc (hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m2 hb2.misa).2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m4, s4, hb4, hag4, hs3, hs4_def, hs4_pc, hs4_reg, hs4_ld, hs4_80, hs4_pres, hev3⟩ :=
    sdsp_step 128 hb3 hag3 hs3_ld hs3_pc (hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m3 hb3.misa).2.2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m5, s5, hb5, hag5, hs4, hs5_def, hs5_pc, hs5_reg, hs5_ld, hs5_88, hs5_pres, hev4⟩ :=
    sdsp_step 136 hb4 hag4 hs4_ld hs4_pc (hs4_reg _ ▸ hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m4 hb4.misa).2.2.2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m6, s6, hb6, hag6, hs5, hs6_def, hs6_pc, hs6_reg, hs6_ld, hs6_96, hs6_pres, hev5⟩ :=
    sdsp_step 144 hb5 hag5 hs5_ld hs5_pc (hs5_reg _ ▸ hs4_reg _ ▸ hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m5 hb5.misa).2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m7, s7, hb7, hag7, hs6, hs7_def, hs7_pc, hs7_reg, hs7_ld, hs7_104, hs7_pres, hev6⟩ :=
    sdsp_step 152 hb6 hag6 hs6_ld hs6_pc (hs6_reg _ ▸ hs5_reg _ ▸ hs4_reg _ ▸ hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m6 hb6.misa).2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m8, s8, hb8, hag8, hs7, hs8_def, hs8_pc, hs8_reg, hs8_ld, hs8_112, hs8_pres, hev7⟩ :=
    sdsp_step 160 hb7 hag7 hs7_ld hs7_pc (hs7_reg _ ▸ hs6_reg _ ▸ hs5_reg _ ▸ hs4_reg _ ▸ hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m7 hb7.misa).2.2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m9, s9, hb9, hag9, hs8, hs9_def, hs9_pc, hs9_reg, hs9_ld, hs9_120, hs9_pres, hev8⟩ :=
    sdsp_step 168 hb8 hag8 hs8_ld hs8_pc (hs8_reg _ ▸ hs7_reg _ ▸ hs6_reg _ ▸ hs5_reg _ ▸ hs4_reg _ ▸ hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m8 hb8.misa).2.2.2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m10, s10, hb10, hag10, hs9, hs10_def, hs10_pc, hs10_reg, hs10_ld, hs10_128, hs10_pres, hev9⟩ :=
    sdsp_step 176 hb9 hag9 hs9_ld hs9_pc (hs9_reg _ ▸ hs8_reg _ ▸ hs7_reg _ ▸ hs6_reg _ ▸ hs5_reg _ ▸ hs4_reg _ ▸ hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m9 hb9.misa).2.2.2.2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m11, s11, hb11, hag11, hs10, hs11_def, hs11_pc, hs11_reg, hs11_ld, hs11_136, hs11_pres, hev10⟩ :=
    sdsp_step 184 hb10 hag10 hs10_ld hs10_pc (hs10_reg _ ▸ hs9_reg _ ▸ hs8_reg _ ▸ hs7_reg _ ▸ hs6_reg _ ▸ hs5_reg _ ▸ hs4_reg _ ▸ hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m10 hb10.misa).2.2.2.2.2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide)
  obtain ⟨m12, s12, hb12, hag12, hs11, hs12_def, hs12_pc, hs12_reg, hs12_ld, hs12_144, hs12_pres, hev11⟩ :=
    sdsp_step 192 hb11 hag11 hs11_ld hs11_pc (hs11_reg _ ▸ hs10_reg _ ▸ hs9_reg _ ▸ hs8_reg _ ▸ hs7_reg _ ▸ hs6_reg _ ▸ hs5_reg _ ▸ hs4_reg _ ▸ hs3_reg _ ▸ hs2_reg _ ▸ hs1_sp) (by decide) (by decide) (by decide) (by decide) (dec16_batch1 m11 hb11.misa).2.2.2.2.2.2.2.2.2.2.2 (by decide) (by omega) (by omega) (by decide)
  have hs12_outsideSaves : ∀ p, ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + 112) 88 p → s12.mem p = e.cpu.mem p := by
    intro p hp
    have nw (off : Nat) (h1 : 112 ≤ off) (h2 : off + 8 ≤ 200) : ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + off) 8 p := by
      intro hw; apply hp; unfold Within at hw ⊢; omega
    rw [hs12_pres p (nw 192 (by omega) (by omega)), hs11_pres p (nw 184 (by omega) (by omega)),
      hs10_pres p (nw 176 (by omega) (by omega)), hs9_pres p (nw 168 (by omega) (by omega)),
      hs8_pres p (nw 160 (by omega) (by omega)), hs7_pres p (nw 152 (by omega) (by omega)),
      hs6_pres p (nw 144 (by omega) (by omega)), hs5_pres p (nw 136 (by omega) (by omega)),
      hs4_pres p (nw 128 (by omega) (by omega)), hs3_pres p (nw 120 (by omega) (by omega)),
      hs2_pres p (nw 112 (by omega) (by omega)), hs1_mem]
  have slot_pres_above : ∀ {memA memB : Lantern.Reference.Memory} {k_lo k_hi : Nat},
      k_lo + 8 ≤ k_hi → k_hi + 8 ≤ 200 → 112 ≤ k_lo →
      (∀ p, ¬Within ((e.cpu.reg 2#5 - 208#64).toNat + k_hi) 8 p → memB p = memA p) →
      read64Mem memB (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 k_lo) =
      read64Mem memA (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 k_lo) := by
    intro memA memB k_lo k_hi hlt hhi hlo hpr
    apply congrArg_read64Mem; intro j hj
    rw [sp1_add_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply hpr
    intro hw; unfold Within at hw
    rw [stack_sub_add_toNat _ 832 (624 + k_lo + j) (by omega) (by omega)] at hw
    omega
  have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 - 208#64 := by
    rw [hs12_reg _, hs11_reg _, hs10_reg _, hs9_reg _, hs8_reg _, hs7_reg _, hs6_reg _, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_sp]
  have hs12_reg_ne2 : ∀ r, r ≠ 2#5 → s12.reg r = e.cpu.reg r := fun r hr2 => by
    rw [hs12_reg _, hs11_reg _, hs10_reg _, hs9_reg _, hs8_reg _, hs7_reg _, hs6_reg _, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg r hr2]
  have hps : PrologueSavedState caller e s12 :=
    { pc := hs12_pc
      sp := hs12_sp
      reg_ne2 := hs12_reg_ne2
      loaded := hs12_ld
      outsideSaves := hs12_outsideSaves
      savedRa := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, slot_pres_above (by omega) (by omega) (by omega) hs10_pres, slot_pres_above (by omega) (by omega) (by omega) hs9_pres, slot_pres_above (by omega) (by omega) (by omega) hs8_pres, slot_pres_above (by omega) (by omega) (by omega) hs7_pres, slot_pres_above (by omega) (by omega) (by omega) hs6_pres, slot_pres_above (by omega) (by omega) (by omega) hs5_pres, slot_pres_above (by omega) (by omega) (by omega) hs4_pres, slot_pres_above (by omega) (by omega) (by omega) hs3_pres, hs2_64, hs1_reg _ (by decide)]
      savedS1 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, slot_pres_above (by omega) (by omega) (by omega) hs10_pres, slot_pres_above (by omega) (by omega) (by omega) hs9_pres, slot_pres_above (by omega) (by omega) (by omega) hs8_pres, slot_pres_above (by omega) (by omega) (by omega) hs7_pres, slot_pres_above (by omega) (by omega) (by omega) hs6_pres, slot_pres_above (by omega) (by omega) (by omega) hs5_pres, slot_pres_above (by omega) (by omega) (by omega) hs4_pres, hs3_72, hs2_reg _, hs1_reg _ (by decide)]
      savedS2 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, slot_pres_above (by omega) (by omega) (by omega) hs10_pres, slot_pres_above (by omega) (by omega) (by omega) hs9_pres, slot_pres_above (by omega) (by omega) (by omega) hs8_pres, slot_pres_above (by omega) (by omega) (by omega) hs7_pres, slot_pres_above (by omega) (by omega) (by omega) hs6_pres, slot_pres_above (by omega) (by omega) (by omega) hs5_pres, hs4_80, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)]
      savedS3 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, slot_pres_above (by omega) (by omega) (by omega) hs10_pres, slot_pres_above (by omega) (by omega) (by omega) hs9_pres, slot_pres_above (by omega) (by omega) (by omega) hs8_pres, slot_pres_above (by omega) (by omega) (by omega) hs7_pres, slot_pres_above (by omega) (by omega) (by omega) hs6_pres, hs5_88, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)]
      savedS4 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, slot_pres_above (by omega) (by omega) (by omega) hs10_pres, slot_pres_above (by omega) (by omega) (by omega) hs9_pres, slot_pres_above (by omega) (by omega) (by omega) hs8_pres, slot_pres_above (by omega) (by omega) (by omega) hs7_pres, hs6_96, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)]
      savedS5 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, slot_pres_above (by omega) (by omega) (by omega) hs10_pres, slot_pres_above (by omega) (by omega) (by omega) hs9_pres, slot_pres_above (by omega) (by omega) (by omega) hs8_pres, hs7_104, hs6_reg _, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)]
      savedS6 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, slot_pres_above (by omega) (by omega) (by omega) hs10_pres, slot_pres_above (by omega) (by omega) (by omega) hs9_pres, hs8_112, hs7_reg _, hs6_reg _, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)]
      savedS7 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, slot_pres_above (by omega) (by omega) (by omega) hs10_pres, hs9_120, hs8_reg _, hs7_reg _, hs6_reg _, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)]
      savedS8 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, slot_pres_above (by omega) (by omega) (by omega) hs11_pres, hs10_128, hs9_reg _, hs8_reg _, hs7_reg _, hs6_reg _, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)]
      savedS9 := by rw [slot_pres_above (by omega) (by omega) (by omega) hs12_pres, hs11_136, hs10_reg _, hs9_reg _, hs8_reg _, hs7_reg _, hs6_reg _, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)]
      savedS10 := by rw [hs12_144, hs11_reg _, hs10_reg _, hs9_reg _, hs8_reg _, hs7_reg _, hs6_reg _, hs5_reg _, hs4_reg _, hs3_reg _, hs2_reg _, hs1_reg _ (by decide)] }
  refine ⟨m12, s12, hb12, hag12, hps, fun mf sf evsTail htail => ?_⟩
  have w0 :=
    SailWalk.step' (by rw [hpc0]; exact hne_sha 0 (by decide)) hs0 rfl hs1_def hag1
      (SailWalk.step' (by rw [hs1_pc]; exact hne_sha 0x02 (by decide)) hs1 rfl hs2_def hag2
        (SailWalk.step' (by rw [hs2_pc]; exact hne_sha 0x04 (by decide)) hs2 rfl hs3_def hag3
          (SailWalk.step' (by rw [hs3_pc]; exact hne_sha 0x06 (by decide)) hs3 rfl hs4_def hag4
            (SailWalk.step' (by rw [hs4_pc]; exact hne_sha 0x08 (by decide)) hs4 rfl hs5_def hag5
              (SailWalk.step' (by rw [hs5_pc]; exact hne_sha 0x0a (by decide)) hs5 rfl hs6_def hag6
                (SailWalk.step' (by rw [hs6_pc]; exact hne_sha 0x0c (by decide)) hs6 rfl hs7_def hag7
                  (SailWalk.step' (by rw [hs7_pc]; exact hne_sha 0x0e (by decide)) hs7 rfl hs8_def hag8
                    (SailWalk.step' (by rw [hs8_pc]; exact hne_sha 0x10 (by decide)) hs8 rfl hs9_def hag9
                      (SailWalk.step' (by rw [hs9_pc]; exact hne_sha 0x12 (by decide)) hs9 rfl hs10_def hag10
                        (SailWalk.step' (by rw [hs10_pc]; exact hne_sha 0x14 (by decide)) hs10 rfl hs11_def hag11
                          (SailWalk.step' (by rw [hs11_pc]; exact hne_sha 0x16 (by decide)) hs11 rfl hs12_def hag12 htail)))))))))))
  simpa only [prologueSavesEvents, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11,
    List.cons_append, List.nil_append] using w0

end Lantern.Proofs.RISCV64.lantern_merkle_add
