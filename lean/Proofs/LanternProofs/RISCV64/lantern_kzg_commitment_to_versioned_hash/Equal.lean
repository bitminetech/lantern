import LanternReference.KzgCommitmentToVersionedHash
import LanternProofs.RISCV64.lantern_kzg_commitment_to_versioned_hash.Linked

/-! Equivalence of the linked RV64GC KZG caller and the pinned ETHLIB reference. -/

noncomputable section

namespace Lantern.RISCV64.lantern_kzg_commitment_to_versioned_hash

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_kzg_commitment_to_versioned_hash
open Lantern.Reference
open Lantern.Reference.KzgCommitmentToVersionedHash
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_kzg_commitment_to_versioned_hash
open Lantern.RISCV64.lantern_sha256_short (shaAddress shaOffset shaImageSize callDisp)


abbrev spec := Lantern.Reference.KzgCommitmentToVersionedHash.spec
abbrev shaShortSpec := Lantern.Reference.Sha256Short.spec
abbrev ShaShortArgs := Lantern.Reference.Sha256Short.Args

def argsList (a : Args) : List Nat := KzgCommitmentToVersionedHash.argsList a

/-! ## Linked caller bytes -/

def codeSize : Nat := 40

-- The Sail fetch interface also asks for a 4-byte window at halfword sites.
private def fetchWindowSize : Nat := 42

private theorem fetchWindowSize_eq : fetchWindowSize = 42 := rfl

private def caller (e : Lantern.Proofs.RISCV64.Contract.Env) : Addr :=
  e.base + BitVec.ofNat 64 e.entryOffset

private def rawCodeBytes : List (BitVec 8) :=
  bytes0.data.toList.map UInt8.toBitVec

private def StaticLoaded (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  ∀ j, j < codeSize → (j < 16 ∨ 24 ≤ j) → mem (base + BitVec.ofNat 64 j) = rawCodeBytes[j]!

private theorem CallerLoaded.static {base short : Addr} {mem : Lantern.Reference.Memory}
    (hc : CallerLoaded base short mem) : StaticLoaded base mem := by
  intro j hj hout
  exact (hc j hj).trans ((callerStaticByte _ j hout).trans (objectByte j))

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private def expectedHalfAt (off : Nat) : BitVec 16 :=
  (rawCodeBytes[off + 1]! ++ rawCodeBytes[off]!).setWidth 16

private def expectedWordAt (off : Nat) : BitVec 32 :=
  (rawCodeBytes[off + 3]! ++ rawCodeBytes[off + 2]! ++
   rawCodeBytes[off + 1]! ++ rawCodeBytes[off]!).setWidth 32

private theorem append4_eq (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).setWidth 32 = b3 ++ b2 ++ b1 ++ b0 := rfl

private theorem readValue2_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : StaticLoaded base mem) (hfit : off + 2 ≤ codeSize)
    (outside : off + 2 ≤ 16 ∨ 24 ≤ off) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  change off + 2 ≤ 40 at hfit
  rw [readValue, readValue, h1,
    hload off (by change _ < 40; omega) (by omega), hload (off + 1) (by change _ < 40; omega) (by omega)]
  rfl

private theorem readValue4_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : StaticLoaded base mem) (hfit : off + 4 ≤ codeSize)
    (outside : off + 4 ≤ 16 ∨ 24 ≤ off) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = expectedWordAt off := by
  have hnext (k : Nat) : base + BitVec.ofNat 64 (off + k) + 1#64 =
      base + BitVec.ofNat 64 (off + k + 1) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have h0 := hnext 0
  simp only [Nat.add_zero] at h0
  change off + 4 ≤ 40 at hfit
  rw [readValue, readValue, readValue, readValue, h0, hnext 1, hnext 2,
    hload off (by change _ < 40; omega) (by omega), hload (off + 1) (by change _ < 40; omega) (by omega),
    hload (off + 2) (by change _ < 40; omega) (by omega), hload (off + 3) (by change _ < 40; omega) (by omega)]
  unfold expectedWordAt
  rfl

/-! ## Section 2: Instruction Constants & Exact Sail Decodes -/

abbrev i00 : instruction := .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5))
abbrev i02 : instruction := .Make_instruction_C (.C_SDSP (0x02#6, .Regidx 1#5))
abbrev i04 : instruction := .Make_instruction_C (.C_SDSP (0x00#6, .Regidx 11#5))
abbrev i06 : instruction := .Make_instruction_C (.C_MV (.Regidx 12#5, .Regidx 11#5))
abbrev i08 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 0#5, .Regidx 11#5, .ADDI))
abbrev iLengthStore : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 11#5))
abbrev iLengthPtr : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 2#8))

abbrev i0c (disp : Addr) : instruction := .Make_instruction_U (.UTYPE (upper disp, .Regidx 1#5, .AUIPC))
abbrev i10 (disp : Addr) : instruction := .Make_instruction_J (.JALR (lower disp, .Regidx 1#5, .Regidx 1#5))
abbrev i14 : instruction := .Make_instruction_C (.C_LDSP (0x00#6, .Regidx 11#5))
abbrev i16 : instruction := .Make_instruction_C (.C_LI (0x01#6, .Regidx 5#5))
abbrev i18 : instruction := .Make_instruction_S (.STORE (0x000#12, .Regidx 5#5, .Regidx 11#5, 1))
abbrev i1c : instruction := .Make_instruction_C (.C_LI (0x00#6, .Regidx 10#5))
abbrev i1e : instruction := .Make_instruction_C (.C_LDSP (0x02#6, .Regidx 1#5))
abbrev i20 : instruction := .Make_instruction_C (.C_ADDI16SP 0x02#6)
abbrev i22 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem hhalf_00 : expectedHalfAt 0  = 0x1101#16 := by decide
private theorem hhalf_02 : expectedHalfAt 2  = 0xe806#16 := by decide
private theorem hhalf_04 : expectedHalfAt 4  = 0xe02e#16 := by decide
private theorem hhalf_06 : expectedHalfAt 6  = 0x862e#16 := by decide
private theorem hword_08 : expectedWordAt 8  = 0x03000593#32 := by decide
private theorem hbase_08 : isRVC (expectedHalfAt 8)  = false := by decide
private theorem hhalf_lenStore : expectedHalfAt 12 = 0xe42e#16 := by decide
private theorem hhalf_lenPtr : expectedHalfAt 14 = 0x002c#16 := by decide
private theorem hhalf_14 : expectedHalfAt 24 = 0x6582#16 := by decide
private theorem hhalf_16 : expectedHalfAt 26 = 0x4285#16 := by decide
private theorem hword_18 : expectedWordAt 28 = 0x00558023#32 := by decide
private theorem hbase_18 : isRVC (expectedHalfAt 28) = false := by decide
private theorem hhalf_1c : expectedHalfAt 32 = 0x4501#16 := by decide
private theorem hhalf_1e : expectedHalfAt 34 = 0x60c2#16 := by decide
private theorem hhalf_20 : expectedHalfAt 36 = 0x6105#16 := by decide
private theorem hhalf_22 : expectedHalfAt 38 = 0x8082#16 := by decide

private theorem reg_dec (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_beq (r q : BitVec 5) : ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

private theorem run_currentlyEnabled_zca (s : SailMachine)
    (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readRegister s hm]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_currentlyEnabled_zicfilp (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister s hs, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister s hp, hartSupports, run_andM]

set_option linter.unusedSimpArgs false in
private theorem dec16_all (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x1101#16).run s = .ok i00 s ∧
    (ext_decode_compressed 0xe806#16).run s = .ok i02 s ∧
    (ext_decode_compressed 0xe02e#16).run s = .ok i04 s ∧
    (ext_decode_compressed 0x862e#16).run s = .ok i06 s ∧
    (ext_decode_compressed 0x6582#16).run s = .ok i14 s ∧
    (ext_decode_compressed 0x4285#16).run s = .ok i16 s ∧
    (ext_decode_compressed 0x4501#16).run s = .ok i1c s ∧
    (ext_decode_compressed 0x60c2#16).run s = .ok i1e s ∧
    (ext_decode_compressed 0x6105#16).run s = .ok i20 s ∧
    (ext_decode_compressed 0x8082#16).run s = .ok i22 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem decLength (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0xe42e#16).run s = .ok iLengthStore s ∧
    (ext_decode_compressed 0x002c#16).run s = .ok iLengthPtr s := by
  constructor <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_all (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x03000593#32).run s = .ok i08 s ∧
    (ext_decode 0x00558023#32).run s = .ok i18 s := by
  constructor <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards, width_enc_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

/-! ## Section 3: Retire & Step Wrappers + Symbolic CPU Semantics -/

private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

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

private theorem exec_RTYPE_ADD_zreg (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (src dst : Reg) :
    (executeSupported (.Make_instruction_R (.RTYPE (.Regidx src, .Regidx 0#5, .Regidx dst, .ADD)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (s.reg src)) := by
  change (execute_RTYPE (.Regidx src) (.Regidx 0#5) (.Regidx dst) .ADD).run m = _
  unfold execute_RTYPE
  have hz : (rX_bits (.Regidx 0#5)).run m = .ok 0#64 m := by
    simpa [CPU.reg] using run_readGpr m s hagree 0#5
  have hs : (rX_bits (.Regidx src)).run m = .ok (s.reg src) m := run_readGpr m s hagree src
  have hw : (wX_bits (.Regidx dst) (s.reg src)).run m = .ok () (writeGpr m dst (s.reg src)) :=
    run_writeGpr m dst (s.reg src)
  simp [run_map, hz, hs, BitVec.zero_add, hw, RETIRE_SUCCESS]

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mask_lsb_zero (v : Addr) (hv : v.toNat % 2 = 0) :
    Sail.BitVec.update v 0 0#1 = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmaskBit : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmaskBit]

private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

private theorem run_JALR_imm (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  have hMask := mask_lsb_zero (s.reg x + imm.signExtend 64) ht2
  have hJump := run_jump_to m (s.reg x + imm.signExtend 64) board.bare (access0_of_mod2 ht2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr]

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let target := s.reg x + imm.signExtend 64
    let link := (cpuAdvance s 4).pc
    ∃ m', (retireScalar 4 (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut { s with pc := target } d link) := by
  intro target link
  let next := setNextPC m link
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have regsNext := agree.regs.next link
  have hexec := run_JALR_imm next s regsNext boardNext imm x d link (lookup_setNextPC m link) ht2
  let after := writeGpr (setNextPC next target) d link
  have hmem : (cpuPut { s with pc := target } d link).mem = s.mem := by
    unfold cpuPut writeRegCpu; split <;> rfl
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, link, target] at hexec ⊢
    simp only [hexec, run_bind, run_pure]
    dsimp only [after]
    rw [run_tick_pc (writeGpr (setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64)) d (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64) (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) d link).trans
        (SystemRegistersAgree.setPC after target)))
  · have hregsAfter := (RegistersAgree.put ((agree.regs.next link).next target) d link).setPC target
    by_cases hd : d = 0#5 <;> simpa [cpuPut, writeRegCpu, hd, after] using hregsAfter
  · rw [hmem]; exact agree.ram.of_mem_eq (by dsimp only [after, next]; simp [setPC, writeGpr]; split <;> rfl)

private abbrev store8Fun (mem : Lantern.Reference.Memory) (a v : BitVec 64) : Lantern.Reference.Memory :=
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

private theorem store8Fun_eq_store64Mem (mem : Lantern.Reference.Memory) (a v : BitVec 64) :
    store8Fun mem a v = store64Mem mem a v := rfl

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)) =>
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 1)) =>
      { s with pc := (cpuAdvance s 4).pc,
               mem := writeMem1 s.mem (s.reg rs1 + imm.signExtend 64) ((s.reg rs2).setWidth 8) }
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx rd, imm)) =>
      cpuPut (cpuAdvance s 2) (rd.zeroExtend 5 + 8#5) (s.reg 2#5 + (imm ++ 0#2).zeroExtend 64)
  | .Make_instruction_C (.C_ADDI16SP imm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs2)) =>
      { s with pc := (cpuAdvance s 2).pc,
               mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 }
  | _ => s

def instrAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, width)) =>
      [⟨true, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
      [⟨true, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
      [⟨false, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | _ => []

def isRetInst : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx rs1)) => rs1 == 1#5
  | _ => false

def mkEvent (s : CPU) (inst : instruction) : Event :=
  { pc := s.pc
    sp := s.reg 2#5
    accesses := instrAccesses s inst
    target := match inst with
      | .Make_instruction_J (.JALR (imm, .Regidx rs1, _)) =>
          some ((s.reg rs1 + imm.signExtend 64) &&& (~~~1#64))
      | _ => none }

/-! ## Section 4: `SailWalk` Composed with `lantern_sha256_short` & `fixEnv` -/

inductive SailWalk (textSize : Nat) (eBase shaBase cryptoBase : Addr) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {inst : instruction} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = true →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk textSize eBase shaBase cryptoBase m s m' (cpuStep s inst) [mkEvent s inst]
  | step {m m' mf : SailMachine} {s sf : CPU} {inst : instruction} {evs : List Event} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = false →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk textSize eBase shaBase cryptoBase m' (cpuStep s inst) mf sf evs →
      SailWalk textSize eBase shaBase cryptoBase m s mf sf (mkEvent s inst :: evs)
  | callSha {m mSha mf : SailMachine} {s sSha sf : CPU} {evsSha evsPost : List Event} :
      s.pc = shaBase →
      Lantern.RISCV64.lantern_sha256_short.SailWalk textSize shaBase cryptoBase m s mSha sSha evsSha →
      SailWalk textSize eBase shaBase cryptoBase mSha sSha mf sf evsPost →
      SailWalk textSize eBase shaBase cryptoBase m s mf sf (evsSha ++ evsPost)

private theorem SailWalk.last' {textSize : Nat} {eBase shaBase cryptoBase : Addr} {m m' : SailMachine} {s s1 : CPU} {inst : instruction}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = true)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1) :
    SailWalk textSize eBase shaBase cryptoBase m s m' s1 [mkEvent s inst] :=
  heq ▸ SailWalk.last hne hs hr (heq ▸ hag)

private theorem SailWalk.step' {textSize : Nat} {eBase shaBase cryptoBase : Addr} {m m' mf : SailMachine} {s s1 sf : CPU} {inst : instruction} {evs : List Event}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (rest : SailWalk textSize eBase shaBase cryptoBase m' s1 mf sf evs) :
    SailWalk textSize eBase shaBase cryptoBase m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step hne hs hr (heq ▸ hag) (heq ▸ rest)

theorem SailWalk.unique {textSize : Nat} {eBase shaBase cryptoBase : Addr} {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : SailWalk textSize eBase shaBase cryptoBase m s mf1 sf1 evs1)
    (w2 : SailWalk textSize eBase shaBase cryptoBase m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last hne1 hs1 hr1 _ =>
    cases w2 with
    | last _ hs2 _ _ => rw [hs1] at hs2; cases hs2; exact ⟨rfl, rfl, rfl⟩
    | step _ hs2 hr2 _ _ => rw [hs1] at hs2; cases hs2; exact absurd hr1 (by rw [hr2]; decide)
    | callSha heq2 _ _ => exact absurd heq2 hne1
  | step hne1 hs1 hr1 _ rest1 ih =>
    cases w2 with
    | last _ hs2 hr2 _ => rw [hs1] at hs2; cases hs2; exact absurd hr2 (by rw [hr1]; decide)
    | step _ hs2 _ _ rest2 =>
      rw [hs1] at hs2; cases hs2
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩
    | callSha heq2 _ _ => exact absurd heq2 hne1
  | callSha heq1 wsha1 rest1 ih =>
    cases w2 with
    | last hne2 _ _ _ => exact absurd heq1 hne2
    | step hne2 _ _ _ _ => exact absurd heq1 hne2
    | callSha _ wsha2 rest2 =>
      obtain ⟨hm, hs, he⟩ := Lantern.RISCV64.lantern_sha256_short.SailWalk.unique wsha1 wsha2
      subst hm; subst hs; subst he
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩

def fixEnv (e : Lantern.Proofs.RISCV64.Contract.Env) : Prop :=
  (60 ≤ e.entryOffset ∧ e.entryOffset + fetchWindowSize ≤ shaOffset e.textBytes) ∧
  (shaOffset e.textBytes % 8 = 0 ∧
    44#64 + callDisp e.textBytes = BitVec.ofNat 64 (shaOffset e.textBytes)) ∧
  (e.base.toNat % 8 = 0 ∧ (caller e).toNat % 8 = 0) ∧
  e.calleeName = (fun a =>
    if a == e.base then "lantern_sha256_short"
    else if a == shaAddress e then "crypto_sha256"
    else "") ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees ramWindowPred e.sail e.cpu ∧
  e.placed = RAMWindow e.base e.textBytes ∧
  e.imageRead = (CallerLoaded (caller e) e.base e.cpu.mem ∧
    Lantern.RISCV64.lantern_sha256_short.CodeLoaded e.base e.textBytes e.cpu.mem) ∧
  e.canRead = ramWindowPred ∧
  e.canWrite = ramWindowPred ∧
  e.execRun = SailWalk e.textBytes (caller e) e.base (shaAddress e) ∧
  computedDisp (displacement (caller e) e.base) = displacement (caller e) e.base


private theorem layoutCaller {e : Lantern.Proofs.RISCV64.Contract.Env}
    (h : fixEnv e) (span : RAMWindow e.base e.textBytes) : RAMWindow (caller e) fetchWindowSize := by
  have hroom := h.1.2
  unfold shaOffset at hroom
  exact span.offset (k := e.entryOffset) (size := fetchWindowSize) (by omega)

private theorem callerInImage {e : Lantern.Proofs.RISCV64.Contract.Env}
    (h : fixEnv e) (span : RAMWindow e.base e.textBytes) (j : Nat) (hj : j < codeSize) :
    image e (caller e + BitVec.ofNat 64 j) := by
  have hr := h.1.2
  have hn := span.noWrap
  unfold shaOffset fetchWindowSize at hr
  unfold codeSize at hj
  unfold caller image Within
  rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem callerNeShort {e : Lantern.Proofs.RISCV64.Contract.Env}
    (h : fixEnv e) (span : RAMWindow e.base e.textBytes) (j : Nat) (hj : j < codeSize) :
    caller e + BitVec.ofNat 64 j ≠ e.base := by
  have hr := h.1.2
  have hb := h.1.1
  have hn := span.noWrap
  unfold shaOffset fetchWindowSize at hr
  unfold codeSize at hj
  intro heq
  have he := congrArg BitVec.toNat heq
  unfold caller at he
  rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he
  omega

private theorem shortLoadedMove {e : Lantern.Proofs.RISCV64.Contract.Env}
    {mem mem' : Lantern.Reference.Memory} (span : RAMWindow e.base e.textBytes)
    (hc : Lantern.RISCV64.lantern_sha256_short.CodeLoaded e.base e.textBytes mem)
    (same : ∀ p, image e p → mem' p = mem p) :
    Lantern.RISCV64.lantern_sha256_short.CodeLoaded e.base e.textBytes mem' := by
  have hr := hc.room
  have hn := span.noWrap
  have hi (j : Nat) (hj : j < e.textBytes) : image e (e.base + BitVec.ofNat 64 j) := by
    unfold image Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hr, ?_, ?_⟩
  · intro j hj
    rw [same _ (hi j (by
      change j < 60 at hj
      omega))]
    exact hc.caller j hj
  · intro j hj
    rw [same _ (hi _ (by unfold shaOffset; omega))]
    exact hc.sha j hj

/-! ## Section 5: Address / Fetch / Alignment Helpers -/

private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hoff : off < fetchWindowSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hts : fetchWindowSize = 42 := fetchWindowSize_eq
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem win2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base fetchWindowSize) (hfit : off + 4 ≤ fetchWindowSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 2 :=
  hplaced.offset (k := off) (size := 2) (by omega)

private theorem win4_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base fetchWindowSize) (hfit : off + 4 ≤ fetchWindowSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 4 :=
  hplaced.offset (k := off) (size := 4) (by omega)

private theorem rvc_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (outside : off + 2 ≤ 16 ∨ 24 ≤ off)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hct : off + 4 ≤ fetchWindowSize := by unfold codeSize at hfit; rw [fetchWindowSize_eq]; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win2_at hplaced hct,
    fun _ => win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    ?_, hrvc⟩
  simpa only [hhw] using readValue2_at hload hfit outside

private theorem base_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    (outside : off + 4 ≤ 16 ∨ 24 ≤ off)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred (s.pc + 2#64) 2 = true) ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hct : off + 4 ≤ fetchWindowSize := by unfold codeSize at hfit; rw [fetchWindowSize_eq]; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (by
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := off + 2) (size := 2) (by omega)),
    ?_, ?_⟩
  · simpa only [hw] using readValue4_at hload hfit outside
  · rw [readValue2_at hload (by omega) (by omega)]; exact hrvc

/-! ## Section 6: Per-Instruction `step_iXX` Lemmas -/

private theorem step_rvc_gpr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (outside : off + 2 ≤ 16 ∨ 24 ≤ off)
    (hw : BitVec 16) (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    (inst : instruction)
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s 2) dst val) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 outside hhw hrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag'⟩

private theorem step_i00 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 0#64) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i00) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 0 hpc (by decide) (by decide) (by decide)
    0x1101#16 hhalf_00 (by decide) i00 (dec16_all m board.misa).1
    (.Make_instruction_I (.ITYPE (0xfe0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0xfe0#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0xfe0#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x20#6 : BitVec 6).signExtend 64) = (0xfe0#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i02 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 2#64)
    (hwin : RAMWindow (s.reg 2#5 + 16#64) 8)
    (hal : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i02) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i02) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) hhalf_02 (by decide)
  have himm1 : (0x010#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have himm2 : ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 i02 1#5 2#5 0x010#12
    (by simpa only [himm1] using hwin) (by simpa only [himm1] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i02
    (dec16_all m board.misa).2.1 hret, hb', ?_⟩
  simpa only [cpuStep, himm1, himm2, ← store8Fun_eq_store64Mem] using hag'

private theorem step_i04 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 4#64)
    (hwin : RAMWindow (s.reg 2#5) 8)
    (hal : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i04) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) hhalf_04 (by decide)
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 i04 11#5 2#5 0x000#12
    (by simpa only [himm, BitVec.add_zero] using hwin)
    (by simpa only [himm, BitVec.add_zero] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i04
    (dec16_all m board.misa).2.2.1 hret, hb', ?_⟩
  simpa only [cpuStep, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from by decide,
    himm, BitVec.add_zero, ← store8Fun_eq_store64Mem] using hag'

private theorem step_i06 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 6#64) :
    ∃ m', stepScalar.run m = .ok (some i06) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i06) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 6 hpc (by decide) (by decide) (by decide)
    0x862e#16 hhalf_06 (by decide) i06
    (dec16_all m board.misa).2.2.2.1
    (.Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 0#5, .Regidx 12#5, .ADD))) 12#5 (s.reg 11#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 11#5 12#5)
  simpa only [cpuStep] using hs

private theorem step_i08 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 8#64) :
    ∃ m', stepScalar.run m = .ok (some i08) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i08) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) hword_08 hbase_08
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 0x030#12 0#5 11#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 i08 11#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i08
    (dec32_all m board.privilege board.security).1 hret, hb', hag'⟩

private theorem step_i14 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 24#64)
    (hwin : RAMWindow (s.reg 2#5) 8)
    (hal : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i14) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i14) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) hhalf_14
      (by decide)
  have himm1 : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have himm2 : ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 := rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0x000#12 : BitVec 12).signExtend 64) 8 := by
    simpa only [himm1, BitVec.add_zero] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_8_expanded m s agree board 2 i14 2#5 11#5 0x000#12
    hwin' (by simpa only [himm1, BitVec.add_zero] using hal) (canReadSpan_of_ramWindow _ 8 hwin') rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i14
    (dec16_all m board.misa).2.2.2.2.1 hret, hb', ?_⟩
  simpa only [cpuStep, himm1, himm2] using hag'

private theorem step_i16 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 26#64) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i16) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 26 hpc (by decide) (by decide) (by decide)
    0x4285#16 hhalf_16 (by decide) i16
    (dec16_all m board.misa).2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x001#12, .Regidx 0#5, .Regidx 5#5, .ADDI))) 5#5 1#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x001#12 0#5 5#5 .ADDI)
  simpa only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = 1#64 from by decide] using hs

private theorem step_i18 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 28#64)
    (hwin : RAMWindow (s.reg 11#5) 1) :
    ∃ m', stepScalar.run m = .ok (some i18) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i18) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) hword_18 hbase_18
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_byte m s agree board 11#5 5#5 0x000#12
    (by simpa only [himm, BitVec.add_zero] using hwin)
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i18
    (dec32_all m board.privilege board.security).2 hret, hb', hag'⟩

private theorem step_i1c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 32#64) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1c) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 32 hpc (by decide) (by decide) (by decide)
    0x4501#16 hhalf_1c (by decide) i1c
    (dec16_all m board.misa).2.2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x000#12, .Regidx 0#5, .Regidx 10#5, .ADDI))) 10#5 0#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x000#12 0#5 10#5 .ADDI)
  simpa only [cpuStep, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i1e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 34#64)
    (hwin : RAMWindow (s.reg 2#5 + 16#64) 8)
    (hal : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i1e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1e) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) hhalf_1e
      (by decide)
  have himm1 : (0x010#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have himm2 : ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 := rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0x010#12 : BitVec 12).signExtend 64) 8 := by
    simpa only [himm1] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_8_expanded m s agree board 2 i1e 2#5 1#5 0x010#12
    hwin' (by simpa only [himm1] using hal) (canReadSpan_of_ramWindow _ 8 hwin') rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i1e
    (dec16_all m board.misa).2.2.2.2.2.2.2.1 hret, hb', ?_⟩
  simpa only [cpuStep, himm1, himm2] using hag'

private theorem step_i20 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 36#64) :
    ∃ m', stepScalar.run m = .ok (some i20) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i20) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 36 hpc (by decide) (by decide) (by decide)
    0x6105#16 hhalf_20 (by decide) i20
    (dec16_all m board.misa).2.2.2.2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x020#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0x020#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x020#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#4).signExtend 64 = (0x020#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i22 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 38#64)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i22) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) hhalf_22
      (by decide)
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
    (lookup_setNextPC m _) hra2
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s agree board 2 i22
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) rfl
    (by simpa only [show (0#12 : BitVec 12) = 0#12 from rfl] using hexec)
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i22
    (dec16_all m board.misa).2.2.2.2.2.2.2.2.2 hret, hb', hag'⟩

/-! ## Section 7: Symbolic `cpuStep` Simplification & Stack/Image Helpers -/

private theorem stepLengthStore {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 12#64)
    (hwin : RAMWindow (s.reg 2#5 + 8#64) 8)
    (hal : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iLengthStore) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s iLengthStore) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) hhalf_lenStore (by decide)
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 iLengthStore 11#5 2#5 8#12
    hwin hal rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr iLengthStore
    (decLength m board.misa).1 hret, hb', ?_⟩
  exact hag'

private theorem stepLengthPtr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hload : StaticLoaded base s.mem) (hpc : s.pc = base + 14#64) :
    ∃ m', stepScalar.run m = .ok (some iLengthPtr) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s iLengthPtr) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 14 hpc (by decide) (by decide) (by decide)
    0x002c#16 hhalf_lenPtr (by decide) iLengthPtr (decLength m board.misa).2
    (.Make_instruction_I (.ITYPE (8#12, .Regidx 2#5, .Regidx 11#5, .ADDI))) 11#5
    (s.reg 2#5 + 8#64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 8#12 2#5 11#5 .ADDI)
  exact hs

private theorem stepLinkedBase {base : Addr} {m m' : SailMachine} {s : CPU} {off : Nat}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ fetchWindowSize)
    (hoff2 : off % 2 = 0) (w : BitVec 32)
    (hword : readValue s.mem (base + BitVec.ofNat 64 off) 4 = w)
    (hwidth : isRVC (readValue s.mem (base + BitVec.ofNat 64 off) 2) = false)
    (inst : instruction) (hdec : (ext_decode w).run m = .ok inst m)
    (hret : (retireScalar 4 inst).run m = .ok true m') :
    stepScalar.run m = .ok (some inst) m' := by
  refine stepScalar_base m m' s agree board ?_ ?_ ?_ ?_ ?_ w ?_ ?_ inst hdec hret
  · rw [hpc]; exact pc_mod2_at hplaced hbase8 (by omega) hoff2
  · rw [hpc]; exact win4_at hplaced hfit
  · intro _; rw [hpc]; exact canReadSpan_of_ramWindow _ 4 (win4_at hplaced hfit)
  · intro _; rw [hpc]; exact canReadSpan_of_ramWindow _ 2 (win2_at hplaced hfit)
  · intro _; rw [hpc, BitVec.add_assoc, bv_ofNat_add]
    exact canReadSpan_of_ramWindow _ 2 (hplaced.offset (k := off + 2) (size := 2) (by omega))
  · rwa [hpc]
  · rwa [hpc]

private theorem stepLinkedAuipc {base short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (loaded : CallerLoaded base short s.mem) (hpc : s.pc = base + 16#64) :
    let disp := displacement base short
    ∃ m', stepScalar.run m = .ok (some (i0c disp)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (i0c disp)) := by
  intro disp
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 (upper disp)
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 (i0c disp) 1#5 _ hexec
  exact ⟨m', stepLinkedBase board agree hplaced hbase8 hpc (by decide) (by decide) _
    (callerFetchCallWords base short s loaded).1 (callerFetchCallFullWidth base short s loaded).1 _
    (callWordsDecode disp m board).1 hret, hb', hag'⟩

private theorem stepLinkedJalr {base short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base fetchWindowSize) (hbase8 : base.toNat % 8 = 0)
    (loaded : CallerLoaded base short s.mem) (hpc : s.pc = base + 20#64)
    (ht2 : (s.reg 1#5 + (lower (displacement base short)).signExtend 64).toNat % 2 = 0) :
    let disp := displacement base short
    ∃ m', stepScalar.run m = .ok (some (i10 disp)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (i10 disp)) := by
  intro disp
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s agree board (lower disp) 1#5 1#5 ht2
  refine ⟨m', stepLinkedBase board agree hplaced hbase8 hpc (by decide) (by decide) _
    (callerFetchCallWords base short s loaded).2 (callerFetchCallFullWidth base short s loaded).2 _
    (callWordsDecode disp m board).2 hret, hb', ?_⟩
  have ht : (s.reg 1#5 + (lower disp).signExtend 64).toNat % 2 = 0 := ht2
  dsimp only [cpuStep]
  rw [and_not_one_eq_self _ ht]
  exact hag'

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 - 32#64) := by
  simp only [cpuStep, show (0x20#6 : BitVec 6).signExtend 64 = (-32#64 : BitVec 64) from by decide,
    BitVec.sub_eq_add_neg]

private theorem cpuStep_i02 (s : CPU) :
    cpuStep s i02 = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 1#5) } := by
  simp only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from by decide]

private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5) (s.reg 11#5) } := by
  simp only [cpuStep, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from by decide, BitVec.add_zero]

private theorem cpuStep_i06 (s : CPU) :
    cpuStep s i06 = cpuPut (cpuAdvance s 2) 12#5 (s.reg 11#5) := rfl

private theorem cpuStep_i08 (s : CPU) :
    cpuStep s i08 = cpuPut (cpuAdvance s 4) 11#5 48#64 := by
  simp only [cpuStep, CPU.reg, show (0#5 : Reg) = 0 from rfl, ↓reduceIte,
    show (0x030#12 : BitVec 12).signExtend 64 = 48#64 from by decide,
    show (0 : Addr) + 48#64 = 48#64 from by decide]

private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 2#5)) := by
  simp only [cpuStep, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from by decide, BitVec.add_zero]

private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = cpuPut (cpuAdvance s 2) 5#5 1#64 := by
  simp only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = 1#64 from by decide]

private theorem cpuStep_i18 (s : CPU) :
    cpuStep s i18 = { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 11#5) ((s.reg 5#5).setWidth 8) } := by
  simp only [cpuStep, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]

private theorem cpuStep_i1c (s : CPU) :
    cpuStep s i1c = cpuPut (cpuAdvance s 2) 10#5 0#64 := by
  simp only [cpuStep, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide]

private theorem cpuStep_i1e (s : CPU) :
    cpuStep s i1e = cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 16#64)) := by
  simp only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from by decide]

private theorem cpuStep_i20 (s : CPU) :
    cpuStep s i20 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + 32#64) := by
  simp only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#4).signExtend 64 = 32#64 from by decide]

private theorem cpuStep_i22 (s : CPU) :
    cpuStep s i22 = { s with pc := s.reg 1#5 } := rfl

private theorem cpuPut_reg_eq (s : CPU) {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]
  split
  · next h0 => exact absurd h0 hd
  · split
    · rfl
    · next hne => exact absurd rfl hne

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (hdr : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · rw [ite_eq_right (show ¬(r = (0 : Reg)) from hr0), ite_eq_right hdr]

private theorem read64Mem_store64Mem_self (mem : Lantern.Reference.Memory) (a v : Addr)
    (hfit : Fits a.toNat 8) :
    read64Mem (store64Mem mem a v) a = v := by
  have ha : a = addr a.toNat := by
    apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]
  rw [ha, read64Mem_eq_ofNat_u64At _ a.toNat hfit, u64At_store64Mem mem a.toNat v hfit,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem store64Mem_outside_addr (mem : Lantern.Reference.Memory) (a v : Addr)
    (hfit : Fits a.toNat 8) (p : Addr) (hp : ¬Within a.toNat 8 p) :
    store64Mem mem a v p = mem p := by
  have ha : a = addr a.toNat := by
    apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]
  rw [ha]; exact store64Mem_outside mem a.toNat v hfit p hp

private theorem writeMem1_outside (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8)
    (p : Addr) (hp : p ≠ a) : writeMem1 m a v p = m p := by
  unfold writeMem1
  simp [hp]

private theorem writeMem1_self (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) :
    writeMem1 m a v a = v := by
  unfold writeMem1
  simp

private theorem within_add_nat {base : Addr} {len off k : Nat}
    (hno : base.toNat + len ≤ 2 ^ 64) (hoff : off + k < len) :
    Within base.toNat len (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  unfold Within
  rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem filter_stack_range_eq_nil (e : Lantern.Proofs.RISCV64.Contract.Env)
    (base : Addr) (n : Nat) (h : ∀ j < n, stack e (base + BitVec.ofNat 64 j)) :
    List.filter (fun p => !decide (stack e p) && !decide (image e p))
      ((List.range n).map fun j => base + BitVec.ofNat 64 j) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  have hstk := h j (List.mem_range.mp hj)
  simp [hstk]

private theorem dataBytes_app (e : Lantern.Proofs.RISCV64.Contract.Env) (w : Bool) (l1 l2 : List Event) :
    dataBytes e w (l1 ++ l2) = dataBytes e w l1 ++ dataBytes e w l2 := by
  simp only [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_app (e : Lantern.Proofs.RISCV64.Contract.Env) (l1 l2 : List Event) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  simp only [calls, List.filterMap_append]

private theorem dataBytes_filter_subset (e eSub : Lantern.Proofs.RISCV64.Contract.Env) (w : Bool)
    (evs : List Event)
    (hsub_stk : ∀ p, stack eSub p → stack e p)
    (hsub_img : ∀ p, image eSub p → image e p) :
    dataBytes e w evs =
      (dataBytes eSub w evs).filter fun p => !decide (stack e p) && !decide (image e p) := by
  dsimp only [dataBytes]
  rw [List.filter_filter]
  congr 1; funext p
  by_cases hs : stack e p <;> by_cases hi : image e p
  · simp [hs, hi]
  · simp only [hs, decide_true, Bool.not_true, Bool.false_and]
  · simp only [hi, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · have hns : ¬stack eSub p := fun h => hs (hsub_stk p h)
    have hni : ¬image eSub p := fun h => hi (hsub_img p h)
    simp [hs, hi, hns, hni]

/-! ## Section 8: `mkShaEnv` & Full Function Execution + Composition -/

abbrev mkShaEnv := shortEnv

private def lengthAddress (e : Lantern.Proofs.RISCV64.Contract.Env) : Nat :=
  (e.cpu.reg 2#5).toNat - 24

private def shaArgsAt (e : Lantern.Proofs.RISCV64.Contract.Env) (a : Args) : ShaShortArgs :=
  ⟨a.kzg_commitment, lengthAddress e, a.out⟩

def preEvents (base short sp0 : Addr) : List Event :=
  let sp1 := sp0 - 32#64
  [ { pc := base + 0#64, sp := sp0, accesses := [], target := none },
    { pc := base + 2#64, sp := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none },
    { pc := base + 4#64, sp := sp1, accesses := [⟨true, sp1, 8⟩], target := none },
    { pc := base + 6#64, sp := sp1, accesses := [], target := none },
    { pc := base + 8#64, sp := sp1, accesses := [], target := none },
    { pc := base + 12#64, sp := sp1, accesses := [⟨true, sp1 + 8#64, 8⟩], target := none },
    { pc := base + 14#64, sp := sp1, accesses := [], target := none },
    { pc := base + 16#64, sp := sp1, accesses := [], target := none },
    { pc := base + 20#64, sp := sp1, accesses := [], target := some short } ]

def postEvents (base sp0 aOut : Addr) : List Event :=
  let sp1 := sp0 - 32#64
  [ { pc := base + 24#64, sp := sp1, accesses := [⟨false, sp1, 8⟩], target := none },
    { pc := base + 26#64, sp := sp1, accesses := [], target := none },
    { pc := base + 28#64, sp := sp1, accesses := [⟨true, aOut, 1⟩], target := none },
    { pc := base + 32#64, sp := sp1, accesses := [], target := none },
    { pc := base + 34#64, sp := sp1, accesses := [⟨false, sp1 + 16#64, 8⟩], target := none },
    { pc := base + 36#64, sp := sp1, accesses := [], target := none },
    { pc := base + 38#64, sp := sp0, accesses := [], target := none } ]

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat :=
  16 + 18 + 6 * 48 + 2 * (Crypto.RISCV64.callCode 48).length
private theorem le_foldl_max (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons _ tl ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem mem_le_foldl_max {l : List Nat} {init x : Nat} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) (le_foldl_max tl _)
    · exact ih htl

private theorem foldl_max_le (l : List Nat) (init bound : Nat)
    (hinit : init ≤ bound) (hl : ∀ x ∈ l, x ≤ bound) :
    l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    exact ih (max init hd) (Nat.max_le.mpr ⟨hinit, hl hd List.mem_cons_self⟩)
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem short_ne_crypto {e : Lantern.Proofs.RISCV64.Contract.Env}
    (hfix : fixEnv e) (span : RAMWindow e.base e.textBytes) : e.base ≠ shaAddress e := by
  intro h
  have hh := congrArg BitVec.toNat h
  have hroom := hfix.1.2
  have hmin := hfix.1.1
  have hn := span.noWrap
  have hpositive : 0 < shaOffset e.textBytes := by omega
  have hoff : shaOffset e.textBytes < e.textBytes := by
    unfold shaOffset
    change 0 < e.textBytes - 1344 at hpositive
    change e.textBytes - 1344 < e.textBytes
    omega
  have hadd : e.base.toNat + shaOffset e.textBytes < 2^64 := by omega
  unfold shaAddress at hh
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show shaOffset e.textBytes < 2^64 by omega),
    Nat.mod_eq_of_lt hadd] at hh
  omega

private theorem calls_target_of_sha {e eSha : Lantern.Proofs.RISCV64.Contract.Env}
    {evs : List Event} (hfix : fixEnv e)
    (name : eSha.calleeName = (fun a => if a == shaAddress e then "crypto_sha256" else ""))
    (hsep : e.base ≠ shaAddress e)
    (hcalls : ∀ c ∈ calls eSha evs, c ∈ shaShortSpec.callees) :
    calls e evs = calls eSha evs := by
  have eqOne (ev : Event) (hev : ev ∈ evs) :
      ev.target.map e.calleeName = ev.target.map eSha.calleeName := by
    cases ht : ev.target with
    | none => rfl
    | some t =>
      have hm : eSha.calleeName t ∈ calls eSha evs := by
        exact List.mem_filterMap.mpr ⟨ev, hev, by simp [ht]⟩
      have hc := hcalls _ hm
      change eSha.calleeName t ∈ ["crypto_sha256"] at hc
      rw [name] at hc
      have heq : t = shaAddress e := by
        by_contra h
        simp [h] at hc
      subst t
      simp [hfix.2.2.2.1, name, Ne.symm hsep]
  clear hcalls
  unfold calls
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    rw [List.filterMap_cons, List.filterMap_cons, eqOne ev (List.mem_cons_self)]
    rw [ih (fun ev' hev' => eqOne ev' (List.mem_cons_of_mem _ hev'))]

private theorem sailWalk_sha_stateAgrees {n : Nat} {b sb : Addr}
    {mA mB : SailMachine} {sA sB : CPU} {evs : List Event}
    (hw : Lantern.RISCV64.lantern_sha256_short.SailWalk n b sb mA sA mB sB evs) :
    StateAgrees ramWindowPred mB sB := by
  induction hw with
  | last _ _ _ hag => exact hag
  | step _ _ _ _ _ ih => exact ih
  | callSha _ _ _ _ ih => exact ih

private theorem stack_ge_bound {sp0 : Addr} (hram : 0x80000000 + 656 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000) :
    656 ≤ sp0.toNat ∧ (sp0 - 32#64).toNat = sp0.toNat - 32 := by
  have hge : 656 ≤ sp0.toNat := by omega
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hsub : (sp0 - 32#64).toNat = sp0.toNat - 32 := by
    rw [BitVec.toNat_sub, show (32#64 : BitVec 64).toNat = 32 from rfl]
    have : 2 ^ 64 - 32 + sp0.toNat = 2 ^ 64 + (sp0.toNat - 32) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hge, hsub⟩

private theorem stackRAM_of_adm {sp0 : Addr} (hram : 0x80000000 + 656 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000) :
    RAMWindow (sp0 - 656#64) 656 := by
  have hge : 656 ≤ sp0.toNat := by omega
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hsub : (sp0 - 656#64).toNat = sp0.toNat - 656 := by
    rw [BitVec.toNat_sub, show (656#64 : BitVec 64).toNat = 656 from rfl]
    have : 2 ^ 64 - 656 + sp0.toNat = 2 ^ 64 + (sp0.toNat - 656) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [hsub]; omega, by rw [hsub]; omega⟩

private structure PreCallResult (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) where
  m7 : SailMachine
  s7 : CPU
  hb7 : ScalarBoard m7
  hag7 : StateAgrees ramWindowPred m7 s7
  hwPre : ∀ mf sf evsTail,
    SailWalk e.textBytes (caller e) e.base (shaAddress e) m7 s7 mf sf evsTail →
    SailWalk e.textBytes (caller e) e.base (shaAddress e) e.sail e.cpu mf sf (preEvents (caller e) e.base (e.cpu.reg 2#5) ++ evsTail)
  hs7_pc : s7.pc = e.base
  hs7_ra : s7.reg 1#5 = caller e + 24#64
  hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 32#64
  hs7_a0 : s7.reg 10#5 = addr a.kzg_commitment
  hs7_a1 : s7.reg 11#5 = addr (lengthAddress e)
  hs7_a2 : s7.reg 12#5 = addr a.out
  hs7_pres : ∀ r, r ≠ 1#5 → r ≠ 2#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → s7.reg r = e.cpu.reg r
  hs7_count : u64At s7.mem (lengthAddress e) = 48
  hs7_slot0 : read64Mem s7.mem (e.cpu.reg 2#5 - 32#64) = addr a.out
  hs7_slot16 : read64Mem s7.mem ((e.cpu.reg 2#5 - 32#64) + 16#64) = e.cpu.reg 1#5
  hs7_sha_load : Lantern.RISCV64.lantern_sha256_short.CodeLoaded e.base e.textBytes s7.mem
  hs7_mem_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 32#64).toNat 32 p → s7.mem p = e.cpu.mem p
  hs7_load : StaticLoaded (caller e) s7.mem

private theorem run_pre_call {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hadm : machine.admissible e m a) :
    Nonempty (PreCallResult e m a) := by
  rcases hadm with ⟨hfix, hadm⟩
  have hbase8 := hfix.2.2.1.2
  have hboard0 : ScalarBoard e.sail := hfix.2.2.2.2.1 ▸ hadm.board
  have span : RAMWindow e.base e.textBytes := hfix.2.2.2.2.2.2.1 ▸ hadm.placed
  have hplaced0 := layoutCaller hfix span
  have hag0 : StateAgrees ramWindowPred e.sail e.cpu := hfix.2.2.2.2.2.1 ▸ hadm.view
  have hloads : CallerLoaded (caller e) e.base e.cpu.mem ∧
      Lantern.RISCV64.lantern_sha256_short.CodeLoaded e.base e.textBytes e.cpu.mem :=
    hfix.2.2.2.2.2.2.2.1 ▸ hadm.imageRead
  have hload0 : StaticLoaded (caller e) e.cpu.mem := CallerLoaded.static hloads.1
  have hpc0 : e.cpu.pc = caller e + 0#64 := by rw [BitVec.add_zero]; exact hadm.pc
  have hbound : e.bound = 656 := hadm.stackBound
  have hstkBounds : 0x80000000 + 656 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    have hsb : spec.stackBound .riscv64 m a = 656 := rfl
    change 0x80000000 + 656 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hstkRam : RAMWindow (e.cpu.reg 2#5 - 656#64) 656 := stackRAM_of_adm hstkBounds
  have ha0 : e.cpu.reg 10#5 = addr a.kzg_commitment := by
    have h := hadm.argRegs 0 (by dsimp only [argsList, KzgCommitmentToVersionedHash.argsList]; exact Nat.zero_lt_succ 1)
    simpa [lp64dArgRegs, argsList, KzgCommitmentToVersionedHash.argsList] using h
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    have h := hadm.argRegs 1 (by dsimp only [argsList, KzgCommitmentToVersionedHash.argsList]; exact Nat.one_lt_succ_succ 0)
    simpa [lp64dArgRegs, argsList, KzgCommitmentToVersionedHash.argsList] using h
  have hsha_ne := callerNeShort hfix span
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 32#64
  have ⟨hsp0_ge, hsp1_nat⟩ := stack_ge_bound hstkBounds
  change 656 ≤ sp0.toNat at hsp0_ge
  change sp1.toNat = sp0.toNat - 32 at hsp1_nat
  have hsp1_win : RAMWindow sp1 32 := by
    have hlo : sp0 - 656#64 + 624#64 = sp1 := by dsimp only [sp1]; bv_omega
    rw [← hlo]
    exact hstkRam.offset (k := 624) (size := 32) (by omega)
  have hsp1_ram0 : RAMWindow sp1 8 := by simpa using hsp1_win.offset (k := 0) (size := 8) (by omega)
  have hsp1_ram16 : RAMWindow (sp1 + 16#64) 8 := hsp1_win.offset (k := 16) (size := 8) (by omega)
  have hsp1_al8 : sp1.toNat % 8 = 0 := by
    have halign : sp0.toNat % 16 = 0 := hadm.spAligned
    rw [hsp1_nat]; omega
  have hsp1_16_al8 : (sp1 + 16#64).toNat % 8 = 0 := by
    have hno := hsp1_win.noWrap
    have hlt16 : sp1.toNat + 16 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt16, hsp1_nat]
    omega
  have hstk_32 : ∀ p, Within sp1.toNat 32 p → stack e p := by
    intro p hp; unfold Within at hp; unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat; dsimp only [sp0] at *; rw [hsp1_nat] at hp; omega

  -- 0. i00 @ +0 (c.addi sp, -32)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_i00 hboard0 hag0 hplaced0 hbase8 hload0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = caller e + 2#64 := by rw [hs1_eq, cpuStep_i00]; simp [cpuPut, cpuAdvance, hpc0]
  have hs1_sp : s1.reg 2#5 = sp1 := by rw [hs1_eq, cpuStep_i00, cpuPut_reg_eq _ (by decide)]
  have hs1_reg {r : Reg} (hr2 : r ≠ 2#5) : s1.reg r = e.cpu.reg r := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i00, cpuPut_mem, cpuAdvance_mem]
  have hs1_load : StaticLoaded (caller e) s1.mem := by rw [hs1_mem]; exact hload0
  have hev0 : mkEvent e.cpu i00 = { pc := caller e + 0#64, sp := sp0, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hpc0]; rfl

  -- 1. i02 @ +2 (sd ra, 16(sp))
  have hs1_win16 : RAMWindow (s1.reg 2#5 + 16#64) 8 := by rw [hs1_sp]; exact hsp1_ram16
  have hs1_al16 : (s1.reg 2#5 + 16#64).toNat % 8 = 0 := by rw [hs1_sp]; exact hsp1_16_al8
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_i02 hb1 hag1 hplaced0 hbase8 hs1_load hs1_pc hs1_win16 hs1_al16
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = caller e + 4#64 := by rw [hs2_eq, cpuStep_i02]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_sp : s2.reg 2#5 = sp1 := by rw [hs2_eq, cpuStep_i02]; exact hs1_sp
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i02]; rfl
  have hs2_mem_slot16 : read64Mem s2.mem (sp1 + 16#64) = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_i02, hs1_sp, hs1_reg (by decide), hs1_mem]
    exact read64Mem_store64Mem_self _ _ _ hsp1_ram16.noWrap
  have hs2_mem_out16 : ∀ p, ¬Within (sp1 + 16#64).toNat 8 p → s2.mem p = e.cpu.mem p := by
    intro p hp; rw [hs2_eq, cpuStep_i02, hs1_sp, hs1_mem]
    exact store64Mem_outside_addr _ _ _ hsp1_ram16.noWrap p hp
  have hs2_mem_out : ∀ p, ¬Within sp1.toNat 32 p → s2.mem p = e.cpu.mem p := by
    intro p hp; apply hs2_mem_out16; intro hw16; apply hp
    unfold Within at hw16 ⊢
    have hno := hsp1_win.noWrap
    have hlt16 : sp1.toNat + 16 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt16] at hw16
    omega
  have hs2_load : StaticLoaded (caller e) s2.mem := fun j hj hout => by
    rw [hs2_mem_out _ (fun hw => (hadm.stackApart _ (hstk_32 _ hw)).1 (callerInImage hfix span j hj))]
    exact hload0 j hj hout
  have hev1 : mkEvent s1 i02 =
      { pc := caller e + 2#64, sp := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs1_pc, hs1_sp]; rfl

  -- 2. i04 @ +4 (sd a1, 0(sp))
  have hs2_win0 : RAMWindow (s2.reg 2#5) 8 := by rw [hs2_sp]; exact hsp1_ram0
  have hs2_al0 : (s2.reg 2#5).toNat % 8 = 0 := by rw [hs2_sp]; exact hsp1_al8
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_i04 hb2 hag2 hplaced0 hbase8 hs2_load hs2_pc hs2_win0 hs2_al0
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i04 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = caller e + 6#64 := by rw [hs3_eq, cpuStep_i04]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_sp : s3.reg 2#5 = sp1 := by rw [hs3_eq, cpuStep_i04]; exact hs2_sp
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_i04]; rfl
  have hs3_mem_slot0 : read64Mem s3.mem sp1 = addr a.out := by
    rw [hs3_eq, cpuStep_i04, hs2_sp, hs2_reg, hs1_reg (by decide), ha1]
    exact read64Mem_store64Mem_self _ _ _ hsp1_ram0.noWrap
  have hs3_mem_out0 : ∀ p, ¬Within sp1.toNat 8 p → s3.mem p = s2.mem p := by
    intro p hp; rw [hs3_eq, cpuStep_i04, hs2_sp]
    exact store64Mem_outside_addr _ _ _ hsp1_ram0.noWrap p hp
  have hs3_mem_slot16 : read64Mem s3.mem (sp1 + 16#64) = e.cpu.reg 1#5 := by
    rw [← hs2_mem_slot16]
    have hbyte (j : Nat) (hj : j < 8) :
        s3.mem (sp1 + 16#64 + BitVec.ofNat 64 j) = s2.mem (sp1 + 16#64 + BitVec.ofNat 64 j) := by
      apply hs3_mem_out0
      intro hw
      unfold Within at hw
      have hno := hsp1_win.noWrap
      have hlt16 : sp1.toNat + 16 < 2 ^ 64 := by omega
      have hltj : (sp1 + 16#64).toNat + j < 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64),
          Nat.mod_eq_of_lt hlt16]; omega
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mod_eq_of_lt hlt16,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mod_eq_of_lt hlt16] at hltj; exact hltj)] at hw
      omega
    have b0 := hbyte 0 (by omega); simp only [BitVec.add_zero] at b0
    have b1 := hbyte 1 (by omega); have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
    have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega); have b6 := hbyte 6 (by omega)
    have b7 := hbyte 7 (by omega)
    simp only [read64Mem, b0, b1, b2, b3, b4, b5, b6, b7]
  have hs3_mem_out : ∀ p, ¬Within sp1.toNat 32 p → s3.mem p = e.cpu.mem p := by
    intro p hp; rw [hs3_mem_out0 p (fun hw => hp (by unfold Within at hw ⊢; omega)), hs2_mem_out p hp]
  have hs3_load : StaticLoaded (caller e) s3.mem := fun j hj hout => by
    rw [hs3_mem_out _ (fun hw => (hadm.stackApart _ (hstk_32 _ hw)).1 (callerInImage hfix span j hj))]
    exact hload0 j hj hout
  have hev2 : mkEvent s2 i04 =
      { pc := caller e + 4#64, sp := sp1, accesses := [⟨true, sp1, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs2_pc, hs2_sp,
      show BitVec.zeroExtend 64 (0#6 +++ 0#3) = 0#64 from by decide, BitVec.add_zero]

  -- 3. i06 @ +6 (mv a2, a1)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_i06 hb3 hag3 hplaced0 hbase8 hs3_load hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i06 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = caller e + 8#64 := by rw [hs4_eq, cpuStep_i06]; simp [cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_a2 : s4.reg 12#5 = addr a.out := by
    rw [hs4_eq, cpuStep_i06, cpuPut_reg_eq _ (by decide), hs3_reg, hs2_reg, hs1_reg (by decide), ha1]
  have hs4_reg {r : Reg} (hr : r ≠ 12#5) : s4.reg r = s3.reg r := by
    rw [hs4_eq, cpuStep_i06, cpuPut_reg_ne _ 12#5 r hr]; rfl
  have hs4_sp : s4.reg 2#5 = sp1 := (hs4_reg (by decide)).trans hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq, cpuStep_i06, cpuPut_mem, cpuAdvance_mem]
  have hs4_load : StaticLoaded (caller e) s4.mem := by rw [hs4_mem]; exact hs3_load
  have hev3 : mkEvent s3 i06 = { pc := caller e + 6#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs3_pc, hs3_sp]

  -- 4. i08 @ +8 (li a1, 48)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_i08 hb4 hag4 hplaced0 hbase8 hs4_load hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i08 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = caller e + 12#64 := by rw [hs5_eq, cpuStep_i08]; simp [cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_a1 : s5.reg 11#5 = 48#64 := by rw [hs5_eq, cpuStep_i08, cpuPut_reg_eq _ (by decide)]
  have hs5_reg {r : Reg} (hr : r ≠ 11#5) : s5.reg r = s4.reg r := by
    rw [hs5_eq, cpuStep_i08, cpuPut_reg_ne _ 11#5 r hr]; rfl
  have hs5_sp : s5.reg 2#5 = sp1 := (hs5_reg (by decide)).trans hs4_sp
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq, cpuStep_i08, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_load : StaticLoaded (caller e) s5.mem := by rw [hs5_mem]; exact hs3_load
  have hev4 : mkEvent s4 i08 = { pc := caller e + 8#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs4_pc, hs4_sp]

  -- The fixed count lives in the caller's frame, above the callee stack.
  let len := sp1 + 8#64
  have hlen_nat : len.toNat = lengthAddress e := by
    have hn := hsp1_win.noWrap
    change (sp1 + 8#64).toNat = sp0.toNat - 24
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), hsp1_nat]
    omega
  have hlen_addr : len = addr (lengthAddress e) := by
    rw [← hlen_nat]; unfold addr; simp
  have hlen_ram : RAMWindow len 8 := hsp1_win.offset (k := 8) (size := 8) (by omega)
  have hlen_fit : Fits (lengthAddress e) 8 := by
    rw [← hlen_nat]; exact hlen_ram.noWrap
  have hs5_len_ram : RAMWindow (s5.reg 2#5 + 8#64) 8 := by rw [hs5_sp]; exact hlen_ram
  have hs5_len_align : (s5.reg 2#5 + 8#64).toNat % 8 = 0 := by
    rw [hs5_sp]; change len.toNat % 8 = 0
    rw [hlen_nat]; change (sp0.toNat - 24) % 8 = 0
    have hsp_align : sp0.toNat % 16 = 0 := hadm.spAligned
    omega
  obtain ⟨mLen, hstepLen, hbLen, hagLen⟩ :=
    stepLengthStore hb5 hag5 hplaced0 hbase8 hs5_load hs5_pc hs5_len_ram hs5_len_align
  let sLen := cpuStep s5 iLengthStore
  have hsLen_pc : sLen.pc = caller e + 14#64 := by
    simp [sLen, cpuStep, cpuAdvance, hs5_pc, BitVec.add_assoc]
  have hsLen_mem : sLen.mem = store64Mem s3.mem len 48#64 := by
    change store64Mem s5.mem (s5.reg 2#5 + 8#64) (s5.reg 11#5) = _
    rw [hs5_mem, hs5_sp, hs5_a1]
  have hsLen_reg (r : Reg) : sLen.reg r = s5.reg r := rfl
  have hlen_out (p) (hp : ¬Within (lengthAddress e) 8 p) : sLen.mem p = s3.mem p := by
    rw [hsLen_mem]
    exact store64Mem_outside_addr _ _ _ hlen_ram.noWrap p (by rwa [hlen_nat])
  have hsLen_mem_out (p) (hp : ¬Within sp1.toNat 32 p) : sLen.mem p = e.cpu.mem p := by
    rw [hlen_out p (fun h => hp (by
      unfold Within at h ⊢; rw [hsp1_nat]
      change sp0.toNat - 24 ≤ p.toNat ∧ p.toNat < sp0.toNat - 24 + 8 at h
      omega)), hs3_mem_out p hp]
  have hsLen_load : CallerLoaded (caller e) e.base sLen.mem := fun j hj => by
    rw [hsLen_mem_out _ (fun hw => (hadm.stackApart _ (hstk_32 _ hw)).1 (callerInImage hfix span j hj))]
    exact hloads.1 j hj
  obtain ⟨mPtr, hstepPtr, hbPtr, hagPtr⟩ :=
    stepLengthPtr hbLen hagLen hplaced0 hbase8 (CallerLoaded.static hsLen_load) hsLen_pc
  let sPtr := cpuStep sLen iLengthPtr
  have hsPtr_eq : sPtr = cpuPut (cpuAdvance sLen 2) 11#5 (sLen.reg 2#5 + 8#64) := rfl
  have hsPtr_pc : sPtr.pc = caller e + 16#64 := by
    rw [hsPtr_eq]; simp [cpuPut, cpuAdvance, hsLen_pc, BitVec.add_assoc]
  have hsPtr_mem : sPtr.mem = sLen.mem := by rw [hsPtr_eq, cpuPut_mem, cpuAdvance_mem]
  have hsPtr_reg {r : Reg} (hr : r ≠ 11#5) : sPtr.reg r = s5.reg r := by
    rw [hsPtr_eq, cpuPut_reg_ne _ _ _ hr]; exact hsLen_reg r
  have hsPtr_a1 : sPtr.reg 11#5 = addr (lengthAddress e) := by
    rw [hsPtr_eq, cpuPut_reg_eq _ (by decide), hsLen_reg, hs5_sp]
    exact hlen_addr
  have hsPtr_load : CallerLoaded (caller e) e.base sPtr.mem := by rw [hsPtr_mem]; exact hsLen_load
  let disp := displacement (caller e) e.base
  obtain ⟨m6, hs6, hb6, hag6⟩ :=
    stepLinkedAuipc hbPtr hagPtr hplaced0 hbase8 hsPtr_load hsPtr_pc
  let s6 := cpuStep sPtr (i0c disp)
  have hs6_pc : s6.pc = caller e + 20#64 := by
    simp [s6, cpuStep, cpuPut, cpuAdvance, hsPtr_pc, BitVec.add_assoc]
  have hs6_reg {r : Reg} (hr : r ≠ 1#5) : s6.reg r = sPtr.reg r := by
    unfold s6 cpuStep
    rw [cpuPut_reg_ne _ _ _ hr]; rfl
  have hs6_mem : s6.mem = sLen.mem := by unfold s6 cpuStep; rw [cpuPut_mem, cpuAdvance_mem, hsPtr_mem]
  have hs6_load : CallerLoaded (caller e) e.base s6.mem := by rw [hs6_mem]; exact hsLen_load
  have hUpper (i : BitVec 20) : (i ++ 0#12).signExtend 64 = i.signExtend 64 <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.msb_append]
    by_cases small : j < 12
    · have low : j < 20 + 12 := by omega
      simp [hj, small, low]
    · by_cases low : j < 20 + 12
      · have inner : j - 12 < 20 := by omega
        have range : j - 12 < 64 := by omega
        simp [hj, small, low, inner, range]
      · have inner : ¬ j - 12 < 20 := by omega
        have range : j - 12 < 64 := by omega
        simp [hj, small, low, inner, range]
  have hcalc : computedDisp disp = disp := hfix.2.2.2.2.2.2.2.2.2.2.2
  have htarget : s6.reg 1#5 + (lower disp).signExtend 64 = e.base := by
    unfold s6 cpuStep
    rw [cpuPut_reg_eq _ (by decide), hsPtr_pc, hUpper, BitVec.add_assoc]
    change caller e + 16#64 + computedDisp disp = e.base
    rw [hcalc]
    unfold disp displacement
    bv_omega
  have hshort_even : e.base.toNat % 2 = 0 := by have := hfix.2.2.1.1; omega
  have htarget_even : (s6.reg 1#5 + (lower disp).signExtend 64).toNat % 2 = 0 := by
    rw [htarget]; exact hshort_even
  obtain ⟨m7, hs7, hb7, hag7⟩ :=
    stepLinkedJalr hb6 hag6 hplaced0 hbase8 hs6_load hs6_pc htarget_even
  let s7 := cpuStep s6 (i10 disp)
  have hs7_pc : s7.pc = e.base := by
    unfold s7 cpuStep
    rw [cpuPut_pc, htarget, and_not_one_eq_self _ hshort_even]
  have hs7_ra : s7.reg 1#5 = caller e + 24#64 := by
    unfold s7 cpuStep
    rw [cpuPut_reg_eq _ (by decide)]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
  have hs7_reg {r : Reg} (hr : r ≠ 1#5) : s7.reg r = sPtr.reg r := by
    unfold s7 cpuStep
    rw [cpuPut_reg_ne _ _ _ hr]; exact hs6_reg hr
  have hs7_sp : s7.reg 2#5 = sp1 := (hs7_reg (by decide)).trans ((hsPtr_reg (by decide)).trans hs5_sp)
  have hs7_a0 : s7.reg 10#5 = addr a.kzg_commitment := by
    rw [hs7_reg (by decide), hsPtr_reg (by decide), hs5_reg (by decide), hs4_reg (by decide),
      hs3_reg, hs2_reg, hs1_reg (by decide), ha0]
  have hs7_a1 : s7.reg 11#5 = addr (lengthAddress e) := (hs7_reg (by decide)).trans hsPtr_a1
  have hs7_a2 : s7.reg 12#5 = addr a.out := by
    rw [hs7_reg (by decide), hsPtr_reg (by decide), hs5_reg (by decide), hs4_a2]
  have hs7_pres : ∀ r, r ≠ 1#5 → r ≠ 2#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → s7.reg r = e.cpu.reg r := by
    intro r hr1 hr2 _ hr11 hr12
    rw [hs7_reg hr1, hsPtr_reg hr11, hs5_reg hr11, hs4_reg hr12, hs3_reg, hs2_reg, hs1_reg hr2]
  have hs7_mem : s7.mem = sLen.mem := by unfold s7 cpuStep; rw [cpuPut_mem, hs6_mem]
  have hs7_count : u64At s7.mem (lengthAddress e) = 48 := by
    rw [hs7_mem, hsLen_mem, hlen_addr, u64At_store64Mem _ _ _ hlen_fit]
    rfl
  have hs7_mem_out (p) (hp : ¬Within sp1.toNat 32 p) : s7.mem p = e.cpu.mem p := by
    rw [hs7_mem]; exact hsLen_mem_out p hp
  have hs7_sha_load : Lantern.RISCV64.lantern_sha256_short.CodeLoaded e.base e.textBytes s7.mem :=
    shortLoadedMove span hloads.2 (fun p hp => hs7_mem_out p (fun hw => (hadm.stackApart _ (hstk_32 _ hw)).1 hp))
  have hs7_load : StaticLoaded (caller e) s7.mem := by rw [hs7_mem]; exact CallerLoaded.static hsLen_load
  have hsaved (k : Nat) (hk : k = 0 ∨ k = 16) :
      read64Mem s7.mem (sp1 + BitVec.ofNat 64 k) = read64Mem s3.mem (sp1 + BitVec.ofNat 64 k) := by
    have hbyte (j : Nat) (hj : j < 8) :
        s7.mem (sp1 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) =
          s3.mem (sp1 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
      rw [hs7_mem]; apply hlen_out
      unfold Within
      rw [← hlen_nat, BitVec.add_assoc, bv_ofNat_add]
      have hn := hsp1_win.noWrap
      have hle : k ≤ 16 := by omega
      have hlen : len.toNat = sp1.toNat + 8 := by
        change (sp1 + 8#64).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hlen, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have b0 := hbyte 0 (by decide); simp only [BitVec.add_zero] at b0
    have b1 := hbyte 1 (by decide); have b2 := hbyte 2 (by decide); have b3 := hbyte 3 (by decide)
    have b4 := hbyte 4 (by decide); have b5 := hbyte 5 (by decide); have b6 := hbyte 6 (by decide)
    have b7 := hbyte 7 (by decide)
    simp only [read64Mem, b0, b1, b2, b3, b4, b5, b6, b7]
  have hevLen : mkEvent s5 iLengthStore =
      { pc := caller e + 12#64, sp := sp1, accesses := [⟨true, sp1 + 8#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs5_sp, hs5_pc]
    rfl
  have hevPtr : mkEvent sLen iLengthPtr =
      { pc := caller e + 14#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, hsLen_pc, hsLen_reg, hs5_sp]
    rfl
  have hevAuipc : mkEvent sPtr (i0c disp) =
      { pc := caller e + 16#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, hsPtr_pc, hsPtr_reg (r := 2#5) (by decide), hs5_sp]
    rfl
  have hevJalr : mkEvent s6 (i10 disp) =
      { pc := caller e + 20#64, sp := sp1, accesses := [], target := some e.base } := by
    rw [mkEvent, hs6_pc, hs6_reg (by decide), hsPtr_reg (by decide), hs5_sp]
    simp only [htarget, and_not_one_eq_self _ hshort_even]
    rfl
  have hwPre : ∀ mf sf evsTail,
      SailWalk e.textBytes (caller e) e.base (shaAddress e) m7 s7 mf sf evsTail →
      SailWalk e.textBytes (caller e) e.base (shaAddress e) e.sail e.cpu mf sf
        (preEvents (caller e) e.base (e.cpu.reg 2#5) ++ evsTail) := by
    intro mf sf evsTail wSha
    have w8 := SailWalk.step' (by rw [hs6_pc]; exact hsha_ne 20 (by decide)) hs7 (by rfl) rfl hag7 wSha
    have w7 := SailWalk.step' (by rw [hsPtr_pc]; exact hsha_ne 16 (by decide)) hs6 (by rfl) rfl hag6 w8
    have w6 := SailWalk.step' (by rw [hsLen_pc]; exact hsha_ne 14 (by decide)) hstepPtr (by decide) rfl hagPtr w7
    have w5 := SailWalk.step' (by rw [hs5_pc]; exact hsha_ne 12 (by decide)) hstepLen (by decide) rfl hagLen w6
    have w4 := SailWalk.step' (by rw [hs4_pc]; exact hsha_ne 8 (by decide)) hs5 (by decide) hs5_eq hag5 w5
    have w3 := SailWalk.step' (by rw [hs3_pc]; exact hsha_ne 6 (by decide)) hs4 (by decide) hs4_eq hag4 w4
    have w2 := SailWalk.step' (by rw [hs2_pc]; exact hsha_ne 4 (by decide)) hs3 (by decide) hs3_eq hag3 w3
    have w1 := SailWalk.step' (by rw [hs1_pc]; exact hsha_ne 2 (by decide)) hs2 (by decide) hs2_eq hag2 w2
    have w0 := SailWalk.step' (by rw [hpc0]; exact hsha_ne 0 (by decide)) hs1 (by decide) hs1_eq hag1 w1
    have hpre_eq : [mkEvent e.cpu i00, mkEvent s1 i02, mkEvent s2 i04, mkEvent s3 i06,
        mkEvent s4 i08, mkEvent s5 iLengthStore, mkEvent sLen iLengthPtr, mkEvent sPtr (i0c disp),
        mkEvent s6 (i10 disp)] = preEvents (caller e) e.base (e.cpu.reg 2#5) := by
      rw [hev0, hev1, hev2, hev3, hev4, hevLen, hevPtr, hevAuipc, hevJalr]; rfl
    rwa [← hpre_eq]
  have hslot0 := hsaved 0 (Or.inl rfl)
  change read64Mem s7.mem (sp1 + 0#64) = read64Mem s3.mem (sp1 + 0#64) at hslot0
  simp only [BitVec.add_zero] at hslot0
  exact ⟨⟨m7, s7, hb7, hag7, hwPre, hs7_pc, hs7_ra, hs7_sp, hs7_a0, hs7_a1, hs7_a2, hs7_pres,
    hs7_count, hslot0.trans hs3_mem_slot0, (hsaved 16 (Or.inr rfl)).trans hs3_mem_slot16,
    hs7_sha_load, hs7_mem_out, hs7_load⟩⟩

private structure PostCallResult (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) (mSha : SailMachine) (fSha : CPU) where
  fSail : SailMachine
  fCpu : CPU
  hwPost : SailWalk e.textBytes (caller e) e.base (shaAddress e) mSha fSha fSail fCpu
    (postEvents (caller e) (e.cpu.reg 2#5) (addr a.out))
  hfCpu_pc : fCpu.pc = e.cpu.reg 1#5
  hfCpu_a0 : fCpu.reg 10#5 = 0#64
  hfCpu_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  hfCpu_dig : HoldsBytes fCpu.mem a.out (versionedHashBytes m a)
  hfCpu_out : ∀ p, ¬Within a.out 32 p → ¬stack e p → fCpu.mem p = m p

private theorem run_post_call {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    {s7 : CPU} {mSha : SailMachine} {fSha : CPU}
    (hent : spec.entry m a) (hadm : machine.admissible e m a)
    (hbSha : ScalarBoard mSha) (hagSha : StateAgrees ramWindowPred mSha fSha)
    (hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 32#64)
    (hs7_pres : ∀ r, r ≠ 1#5 → r ≠ 2#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → s7.reg r = e.cpu.reg r)
    (hs7_mem_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 32#64).toNat 32 p → s7.mem p = e.cpu.mem p)
    (hs7_load : StaticLoaded (caller e) s7.mem)
    (hs7_slot0 : read64Mem s7.mem (e.cpu.reg 2#5 - 32#64) = addr a.out)
    (hs7_slot16 : read64Mem s7.mem ((e.cpu.reg 2#5 - 32#64) + 16#64) = e.cpu.reg 1#5)
    (hfsha_pc : fSha.pc = caller e + 24#64)
    (hfsha_pres : ∀ r ∈ lp64dPreservedRegs, fSha.reg (BitVec.ofNat 5 r) = s7.reg (BitVec.ofNat 5 r))
    (hfsha_dig_m : HoldsBytes fSha.mem a.out (ExternalBridge.digestToBytes
      (EthLib.Cryptography.Hash.Sha256.hash32 (bytesAt m a.kzg_commitment 48))))
    (hfsha_out : ∀ p, ¬Within a.out 32 p → ¬stack (mkShaEnv e mSha s7) p → fSha.mem p = s7.mem p) :
    Nonempty (PostCallResult e m a mSha fSha) := by
  rcases hadm with ⟨hfix, hadm⟩
  have hbase8 := hfix.2.2.1.2
  have span : RAMWindow e.base e.textBytes := hfix.2.2.2.2.2.2.1 ▸ hadm.placed
  have hplaced0 := layoutCaller hfix span
  have hcwEq := hfix.2.2.2.2.2.2.2.2.2.1
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hbound : e.bound = 656 := hadm.stackBound
  have hsha_ne := callerNeShort hfix span
  have hstkBounds : 0x80000000 + 656 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + 656 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hstkRam : RAMWindow (e.cpu.reg 2#5 - 656#64) 656 := stackRAM_of_adm hstkBounds
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 32#64
  have ⟨hsp0_ge, hsp1_nat⟩ := stack_ge_bound hstkBounds
  change 656 ≤ sp0.toNat at hsp0_ge
  change sp1.toNat = sp0.toNat - 32 at hsp1_nat
  have hsp1_win : RAMWindow sp1 32 := by
    have hlo : sp0 - 656#64 + 624#64 = sp1 := by dsimp only [sp1]; bv_omega
    rw [← hlo]
    exact hstkRam.offset (k := 624) (size := 32) (by omega)
  have hsp1_ram0 : RAMWindow sp1 8 := by simpa using hsp1_win.offset (k := 0) (size := 8) (by omega)
  have hsp1_ram16 : RAMWindow (sp1 + 16#64) 8 := hsp1_win.offset (k := 16) (size := 8) (by omega)
  have hsp1_al8 : sp1.toNat % 8 = 0 := by
    have halign : sp0.toNat % 16 = 0 := hadm.spAligned
    rw [hsp1_nat]; omega
  have hsp1_16_al8 : (sp1 + 16#64).toNat % 8 = 0 := by
    have hno := hsp1_win.noWrap
    have hlt16 : sp1.toNat + 16 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt16, hsp1_nat]
    omega
  have hstk_in : ∀ off < 32, stack e (sp1 + BitVec.ofNat 64 off) := by
    intro off hoff; unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    have hno := hsp1_win.noWrap
    change sp0.toNat - 656 ≤ (sp1 + BitVec.ofNat 64 off).toNat ∧
      (sp1 + BitVec.ofNat 64 off).toNat < sp0.toNat
    have hltoff : sp1.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hltoff, hsp1_nat]
    dsimp only [sp0]; omega
  have hstk_32 : ∀ p, Within sp1.toNat 32 p → stack e p := by
    intro p hp; unfold Within at hp; unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat; dsimp only [sp0] at *; rw [hsp1_nat] at hp; omega
  have heSha_stk_sub : ∀ p, stack (mkShaEnv e mSha s7) p → stack e p := by
    intro p hp; unfold stack at hp
    change (s7.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (s7.reg 2#5).toNat at hp
    rw [hs7_sp] at hp; change sp1.toNat - 624 ≤ p.toNat ∧ p.toNat < sp1.toNat at hp
    unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat
    rw [hsp1_nat, Nat.sub_sub] at hp
    exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.sub_le _ _)⟩
  have hfsha_sp : fSha.reg 2#5 = sp1 := by
    have h := hfsha_pres 2 (by simp [lp64dPreservedRegs])
    simpa only [show (BitVec.ofNat 5 2) = 2#5 from rfl, hs7_sp] using h
  have hfsha_caller_slots : ∀ off < 32, fSha.mem (sp1 + BitVec.ofNat 64 off) = s7.mem (sp1 + BitVec.ofNat 64 off) := by
    intro off hoff; apply hfsha_out
    · intro hw; exact (hadm.stackApart _ (hstk_in off hoff)).2.2 hw
    · intro hns; unfold stack at hns
      change (s7.reg 2#5).toNat - 624 ≤ (sp1 + BitVec.ofNat 64 off).toNat ∧
        (sp1 + BitVec.ofNat 64 off).toNat < (s7.reg 2#5).toNat at hns
      rw [hs7_sp] at hns
      have hno := hsp1_win.noWrap
      have hltoff : sp1.toNat + off < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt hltoff, hsp1_nat] at hns
      omega
  have hfsha_slot0 : read64Mem fSha.mem sp1 = addr a.out := by
    have hb (j : Nat) (hj : j < 8) :
        fSha.mem (sp1 + BitVec.ofNat 64 j) = s7.mem (sp1 + BitVec.ofNat 64 j) := hfsha_caller_slots j (by omega)
    have b0 := hb 0 (by omega); simp only [BitVec.add_zero] at b0
    have b1 := hb 1 (by omega); have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    have b4 := hb 4 (by omega); have b5 := hb 5 (by omega); have b6 := hb 6 (by omega)
    have b7 := hb 7 (by omega)
    rw [show read64Mem fSha.mem sp1 = read64Mem s7.mem sp1 by
      simp only [read64Mem, b0, b1, b2, b3, b4, b5, b6, b7]]
    exact hs7_slot0
  have hfsha_slot16 : read64Mem fSha.mem (sp1 + 16#64) = e.cpu.reg 1#5 := by
    have hb (j : Nat) (hj : j < 8) :
        fSha.mem (sp1 + 16#64 + BitVec.ofNat 64 j) = s7.mem (sp1 + 16#64 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, bv_ofNat_add]; exact hfsha_caller_slots (16 + j) (by omega)
    have b0 := hb 0 (by omega); simp only [BitVec.add_zero] at b0
    have b1 := hb 1 (by omega); have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    have b4 := hb 4 (by omega); have b5 := hb 5 (by omega); have b6 := hb 6 (by omega)
    have b7 := hb 7 (by omega)
    rw [show read64Mem fSha.mem (sp1 + 16#64) = read64Mem s7.mem (sp1 + 16#64) by
      simp only [read64Mem, b0, b1, b2, b3, b4, b5, b6, b7]]
    exact hs7_slot16
  have hfsha_load : StaticLoaded (caller e) fSha.mem := fun j hj hout => by
    have him := callerInImage hfix span j hj
    rw [hfsha_out _ (fun hw => hadm.dataApart _ hw him)
      (fun hs => (hadm.stackApart _ (heSha_stk_sub _ hs)).1 him)]
    exact hs7_load j hj hout
  -- 7. i14 @ +24 (c.ld a1, 0(sp))
  have hfsha_win0 : RAMWindow (fSha.reg 2#5) 8 := by rw [hfsha_sp]; exact hsp1_ram0
  have hfsha_al0 : (fSha.reg 2#5).toNat % 8 = 0 := by rw [hfsha_sp]; exact hsp1_al8
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_i14 hbSha hagSha hplaced0 hbase8 hfsha_load hfsha_pc hfsha_win0 hfsha_al0
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep fSha i14 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = caller e + 26#64 := by rw [hs8_eq, cpuStep_i14]; simp [cpuPut, cpuAdvance, hfsha_pc, BitVec.add_assoc]
  have hs8_a1 : s8.reg 11#5 = addr a.out := by rw [hs8_eq, cpuStep_i14, cpuPut_reg_eq _ (by decide), hfsha_sp, hfsha_slot0]
  have hs8_reg {r : Reg} (hr : r ≠ 11#5) : s8.reg r = fSha.reg r := by
    rw [hs8_eq, cpuStep_i14, cpuPut_reg_ne _ 11#5 r hr]; rfl
  have hs8_sp : s8.reg 2#5 = sp1 := (hs8_reg (by decide)).trans hfsha_sp
  have hs8_mem : s8.mem = fSha.mem := by rw [hs8_eq, cpuStep_i14, cpuPut_mem, cpuAdvance_mem]
  have hs8_load : StaticLoaded (caller e) s8.mem := by rw [hs8_mem]; exact hfsha_load
  have hev7 : mkEvent fSha i14 =
      { pc := caller e + 24#64, sp := sp1, accesses := [⟨false, sp1, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hfsha_pc, hfsha_sp,
      show BitVec.zeroExtend 64 (0#6 +++ 0#3) = 0#64 from by decide, BitVec.add_zero]

  -- 8. i16 @ +26 (c.li t0, 1)
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_i16 hb8 hag8 hplaced0 hbase8 hs8_load hs8_pc
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i16 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = caller e + 28#64 := by rw [hs9_eq, cpuStep_i16]; simp [cpuPut, cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_t0 : s9.reg 5#5 = 1#64 := by rw [hs9_eq, cpuStep_i16, cpuPut_reg_eq _ (by decide)]
  have hs9_reg {r : Reg} (hr : r ≠ 5#5) : s9.reg r = s8.reg r := by
    rw [hs9_eq, cpuStep_i16, cpuPut_reg_ne _ 5#5 r hr]; rfl
  have hs9_sp : s9.reg 2#5 = sp1 := (hs9_reg (by decide)).trans hs8_sp
  have hs9_a1 : s9.reg 11#5 = addr a.out := (hs9_reg (by decide)).trans hs8_a1
  have hs9_mem : s9.mem = fSha.mem := by rw [hs9_eq, cpuStep_i16, cpuPut_mem, cpuAdvance_mem, hs8_mem]
  have hs9_load : StaticLoaded (caller e) s9.mem := by rw [hs9_mem]; exact hfsha_load
  have hev8 : mkEvent s8 i16 = { pc := caller e + 26#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs8_pc, hs8_sp]

  -- 9. i18 @ +28 (sb t0, 0(a1))
  have hOut_in : Within a.out 32 (addr a.out) := by
    have hfit : Fits a.out 32 := hent.2.2.1
    unfold Fits at hfit; unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hs9_win_out : RAMWindow (s9.reg 11#5) 1 := by
    rw [hs9_a1]
    have hp := (hadm.writePerm (addr a.out) (by unfold spec KzgCommitmentToVersionedHash.spec writable; exact hOut_in)).2
    rw [hcwEq] at hp; unfold ramWindowPred at hp; rw [decide_eq_true_eq] at hp
    exact hp
  obtain ⟨m10, hs10, hb10, hag10⟩ := step_i18 hb9 hag9 hplaced0 hbase8 hs9_load hs9_pc hs9_win_out
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 i18 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = caller e + 32#64 := by rw [hs10_eq, cpuStep_i18]; simp [cpuAdvance, hs9_pc, BitVec.add_assoc]
  have hs10_reg (r : Reg) : s10.reg r = s9.reg r := by rw [hs10_eq, cpuStep_i18]; rfl
  have hs10_sp : s10.reg 2#5 = sp1 := (hs10_reg 2#5).trans hs9_sp
  have hs10_mem_eq : s10.mem = writeMem1 fSha.mem (addr a.out) 1#8 := by
    rw [hs10_eq, cpuStep_i18, hs9_a1, hs9_t0, hs9_mem]; rfl
  have hs10_load : StaticLoaded (caller e) s10.mem := fun j hj hout => by
    rw [hs10_mem_eq, writeMem1_outside _ _ _ _ (fun heq => by
      have him := callerInImage hfix span j hj
      rw [← heq] at hOut_in
      exact hadm.dataApart _ hOut_in him)]
    exact hfsha_load j hj hout
  have hs10_slot16 : read64Mem s10.mem (sp1 + 16#64) = e.cpu.reg 1#5 := by
    rw [← hfsha_slot16]
    have hb (j : Nat) (hj : j < 8) :
        s10.mem (sp1 + 16#64 + BitVec.ofNat 64 j) = fSha.mem (sp1 + 16#64 + BitVec.ofNat 64 j) := by
      rw [hs10_mem_eq]
      apply writeMem1_outside
      intro heq
      have hst : stack e (sp1 + 16#64 + BitVec.ofNat 64 j) := by
        rw [BitVec.add_assoc, bv_ofNat_add]; exact hstk_in (16 + j) (by omega)
      rw [heq] at hst
      exact (hadm.stackApart _ hst).2.2 hOut_in
    have b0 := hb 0 (by omega); simp only [BitVec.add_zero] at b0
    have b1 := hb 1 (by omega); have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    have b4 := hb 4 (by omega); have b5 := hb 5 (by omega); have b6 := hb 6 (by omega)
    have b7 := hb 7 (by omega)
    simp only [read64Mem, b0, b1, b2, b3, b4, b5, b6, b7]
  have hev9 : mkEvent s9 i18 =
      { pc := caller e + 28#64, sp := sp1, accesses := [⟨true, addr a.out, 1⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs9_pc, hs9_sp, hs9_a1,
      show BitVec.signExtend 64 0#12 = 0#64 from by decide, BitVec.add_zero]; rfl

  -- 10. i1c @ +32 (c.li a0, 0)
  obtain ⟨m11, hs11, hb11, hag11⟩ := step_i1c hb10 hag10 hplaced0 hbase8 hs10_load hs10_pc
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep s10 i1c := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hs11_pc : s11.pc = caller e + 34#64 := by rw [hs11_eq, cpuStep_i1c]; simp [cpuPut, cpuAdvance, hs10_pc, BitVec.add_assoc]
  have hs11_a0 : s11.reg 10#5 = 0#64 := by rw [hs11_eq, cpuStep_i1c, cpuPut_reg_eq _ (by decide)]
  have hs11_reg {r : Reg} (hr : r ≠ 10#5) : s11.reg r = s10.reg r := by
    rw [hs11_eq, cpuStep_i1c, cpuPut_reg_ne _ 10#5 r hr]; rfl
  have hs11_sp : s11.reg 2#5 = sp1 := (hs11_reg (by decide)).trans hs10_sp
  have hs11_mem : s11.mem = s10.mem := by rw [hs11_eq, cpuStep_i1c, cpuPut_mem, cpuAdvance_mem]
  have hs11_load : StaticLoaded (caller e) s11.mem := by rw [hs11_mem]; exact hs10_load
  have hev10 : mkEvent s10 i1c = { pc := caller e + 32#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs10_pc, hs10_sp]

  -- 11. i1e @ +34 (c.ld ra, 16(sp))
  have hs11_win16 : RAMWindow (s11.reg 2#5 + 16#64) 8 := by rw [hs11_sp]; exact hsp1_ram16
  have hs11_al16 : (s11.reg 2#5 + 16#64).toNat % 8 = 0 := by rw [hs11_sp]; exact hsp1_16_al8
  obtain ⟨m12, hs12, hb12, hag12⟩ := step_i1e hb11 hag11 hplaced0 hbase8 hs11_load hs11_pc hs11_win16 hs11_al16
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = cpuStep s11 i1e := ⟨_, rfl⟩
  rw [← hs12_eq] at hag12
  have hs12_pc : s12.pc = caller e + 36#64 := by rw [hs12_eq, cpuStep_i1e]; simp [cpuPut, cpuAdvance, hs11_pc, BitVec.add_assoc]
  have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs12_eq, cpuStep_i1e, cpuPut_reg_eq _ (by decide), hs11_sp, hs11_mem, hs10_slot16]
  have hs12_reg {r : Reg} (hr : r ≠ 1#5) : s12.reg r = s11.reg r := by
    rw [hs12_eq, cpuStep_i1e, cpuPut_reg_ne _ 1#5 r hr]; rfl
  have hs12_sp : s12.reg 2#5 = sp1 := (hs12_reg (by decide)).trans hs11_sp
  have hs12_mem : s12.mem = s10.mem := by rw [hs12_eq, cpuStep_i1e, cpuPut_mem, cpuAdvance_mem, hs11_mem]
  have hs12_load : StaticLoaded (caller e) s12.mem := by rw [hs12_mem]; exact hs10_load
  have hev11 : mkEvent s11 i1e =
      { pc := caller e + 34#64, sp := sp1, accesses := [⟨false, sp1 + 16#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs11_pc, hs11_sp,
      show ((2#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from by decide]

  -- 12. i20 @ +36 (c.addi16sp 32)
  obtain ⟨m13, hs13, hb13, hag13⟩ := step_i20 hb12 hag12 hplaced0 hbase8 hs12_load hs12_pc
  obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = cpuStep s12 i20 := ⟨_, rfl⟩
  rw [← hs13_eq] at hag13
  have hs13_pc : s13.pc = caller e + 38#64 := by rw [hs13_eq, cpuStep_i20]; simp [cpuPut, cpuAdvance, hs12_pc, BitVec.add_assoc]
  have hs13_sp : s13.reg 2#5 = sp0 := by
    rw [hs13_eq, cpuStep_i20, cpuPut_reg_eq _ (by decide), hs12_sp]
    dsimp only [sp1]; exact BitVec.sub_add_cancel sp0 32#64
  have hs13_reg {r : Reg} (hr : r ≠ 2#5) : s13.reg r = s12.reg r := by
    rw [hs13_eq, cpuStep_i20, cpuPut_reg_ne _ 2#5 r hr]; rfl
  have hs13_mem : s13.mem = s10.mem := by rw [hs13_eq, cpuStep_i20, cpuPut_mem, cpuAdvance_mem, hs12_mem]
  have hs13_load : StaticLoaded (caller e) s13.mem := by rw [hs13_mem]; exact hs10_load
  have hev12 : mkEvent s12 i20 = { pc := caller e + 36#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs12_pc, hs12_sp]

  -- 13. i22 @ +38 (c.jr ra)
  have hs13_ra : s13.reg 1#5 = e.cpu.reg 1#5 := by rw [hs13_reg (by decide), hs12_ra]
  have hs13_ra_mod2 : (s13.reg 1#5).toNat % 2 = 0 := by rw [hs13_ra]; exact hadm.raEven
  obtain ⟨fSail, hs14, _, hag14⟩ := step_i22 hb13 hag13 hplaced0 hbase8 hs13_load hs13_pc hs13_ra_mod2
  obtain ⟨fCpu, hf_eq⟩ : ∃ fCpu, fCpu = cpuStep s13 i22 := ⟨_, rfl⟩
  rw [← hf_eq] at hag14
  have hfCpu_pc : fCpu.pc = e.cpu.reg 1#5 := by rw [hf_eq, cpuStep_i22, hs13_ra]
  have hfCpu_reg (r : Reg) : fCpu.reg r = s13.reg r := by rw [hf_eq, cpuStep_i22]; rfl
  have hfCpu_a0 : fCpu.reg 10#5 = 0#64 := by
    rw [hfCpu_reg, hs13_reg (by decide), hs12_reg (by decide), hs11_a0]
  have hfCpu_mem : fCpu.mem = s10.mem := by rw [hf_eq, cpuStep_i22, hs13_mem]
  have hfCpu_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfCpu_reg, hs13_sp]
    all_goals
      (rw [hfCpu_reg, hs13_reg (by decide), hs12_reg (by decide), hs11_reg (by decide), hs10_reg,
         hs9_reg (by decide), hs8_reg (by decide), hfsha_pres _ (by decide)]
       exact hs7_pres _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hev13 : mkEvent s13 i22 = { pc := caller e + 38#64, sp := sp0, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs13_pc, hs13_sp]

  have w13 : SailWalk e.textBytes (caller e) e.base (shaAddress e) m13 s13 fSail fCpu [mkEvent s13 i22] :=
    SailWalk.last' (by rw [hs13_pc]; exact hsha_ne 38 (by decide)) hs14 rfl hf_eq hag14
  have w12 := SailWalk.step' (by rw [hs12_pc]; exact hsha_ne 36 (by decide)) hs13 (by decide) hs13_eq hag13 w13
  have w11 := SailWalk.step' (by rw [hs11_pc]; exact hsha_ne 34 (by decide)) hs12 (by decide) hs12_eq hag12 w12
  have w10 := SailWalk.step' (by rw [hs10_pc]; exact hsha_ne 32 (by decide)) hs11 (by decide) hs11_eq hag11 w11
  have w9  := SailWalk.step' (by rw [hs9_pc]; exact hsha_ne 28 (by decide)) hs10 (by decide) hs10_eq hag10 w10
  have w8  := SailWalk.step' (by rw [hs8_pc]; exact hsha_ne 26 (by decide)) hs9 (by decide) hs9_eq hag9 w9
  have w7  := SailWalk.step' (by rw [hfsha_pc]; exact hsha_ne 24 (by decide)) hs8 (by decide) hs8_eq hag8 w8
  have hpost_eq : [mkEvent fSha i14, mkEvent s8 i16, mkEvent s9 i18, mkEvent s10 i1c,
      mkEvent s11 i1e, mkEvent s12 i20, mkEvent s13 i22] = postEvents (caller e) (e.cpu.reg 2#5) (addr a.out) := by
    rw [hev7, hev8, hev9, hev10, hev11, hev12, hev13]; rfl
  rw [hpost_eq] at w7
  have hfCpu_dig : HoldsBytes fCpu.mem a.out (versionedHashBytes m a) := by
    refine holdsBytes_versionedHash_of_sha256_patch m fSha.mem fCpu.mem a hfsha_dig_m ?_ ?_
    · rw [hfCpu_mem, hs10_mem_eq, writeMem1_self]
    · intro i hi1 hi32
      rw [hfCpu_mem, hs10_mem_eq, writeMem1_outside _ _ _ _ (fun heq => by
        have hfit : Fits a.out 32 := hent.2.2.1
        have hlt := congrArg BitVec.toNat heq
        unfold Fits at hfit
        rw [addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt
        omega)]
  have hfCpu_out : ∀ p, ¬Within a.out 32 p → ¬stack e p → fCpu.mem p = m p := by
    intro p hnw hns
    have hne_out : p ≠ addr a.out := fun heq => hnw (by rw [heq]; exact hOut_in)
    have hns_sha : ¬stack (mkShaEnv e mSha s7) p := fun hs => hns (heSha_stk_sub p hs)
    have hns_32 : ¬Within sp1.toNat 32 p := fun hw => hns (hstk_32 p hw)
    rw [hfCpu_mem, hs10_mem_eq, writeMem1_outside _ _ _ p hne_out, hfsha_out p hnw hns_sha,
      hs7_mem_out p hns_32, hmem0 p]
  exact ⟨⟨fSail, fCpu, w7, hfCpu_pc, hfCpu_a0, hfCpu_pres, hfCpu_dig, hfCpu_out⟩⟩

private structure ExecResult (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) where
  m7 : SailMachine
  s7 : CPU
  mSha : SailMachine
  fSha : CPU
  evsSha : List Event
  fSail : SailMachine
  fCpu : CPU
  hwAll : SailWalk e.textBytes (caller e) e.base (shaAddress e) e.sail e.cpu fSail fCpu
    (preEvents (caller e) e.base (e.cpu.reg 2#5) ++ (evsSha ++ postEvents (caller e) (e.cpu.reg 2#5) (addr a.out)))
  hShaEnt : shaShortSpec.entry s7.mem (shaArgsAt e a)
  hShaAdm : Lantern.RISCV64.lantern_sha256_short.machine.admissible (mkShaEnv e m7 s7) s7.mem
    (shaArgsAt e a)
  hShaExec : Lantern.RISCV64.lantern_sha256_short.machine.exec (mkShaEnv e m7 s7) ⟨mSha, fSha⟩
    (Lantern.Proofs.RISCV64.Contract.project (mkShaEnv e m7 s7) fSha evsSha)
  hGuarSha : shaShortSpec.Guarantees .riscv64 Lantern.RISCV64.lantern_sha256_short.stepBound
    (Lantern.Proofs.RISCV64.Contract.stack (mkShaEnv e m7 s7)) s7.mem
    (shaArgsAt e a)
    (Lantern.Proofs.RISCV64.Contract.project (mkShaEnv e m7 s7) fSha evsSha)
  hFixSha : Lantern.RISCV64.lantern_sha256_short.fixEnv (mkShaEnv e m7 s7)
  hs7_pc : s7.pc = e.base
  hs7_ra : s7.reg 1#5 = caller e + 24#64
  hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 32#64
  hs7_a0 : s7.reg 10#5 = addr a.kzg_commitment
  hs7_a1 : s7.reg 11#5 = addr (lengthAddress e)
  hs7_count : u64At s7.mem (lengthAddress e) = 48
  hs7_a2 : s7.reg 12#5 = addr a.out
  hs7_pres : ∀ r, r ≠ 1#5 → r ≠ 2#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → s7.reg r = e.cpu.reg r
  hs7_mem_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 32#64).toNat 32 p → s7.mem p = e.cpu.mem p
  hfCpu_pc : fCpu.pc = e.cpu.reg 1#5
  hfCpu_a0 : fCpu.reg 10#5 = 0#64
  hfCpu_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  hfCpu_dig : HoldsBytes fCpu.mem a.out (versionedHashBytes m a)
  hfCpu_out : ∀ p, ¬Within a.out 32 p → ¬stack e p → fCpu.mem p = m p
  hStackSha_bound : ∀ ev ∈ evsSha, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 656

private theorem exec_full {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    Nonempty (ExecResult e m a) := by
  obtain ⟨pre⟩ := run_pre_call hadm
  have hfix := hadm.1
  have hadm0 := hadm.2
  have hbound : e.bound = 656 := hadm0.stackBound
  have span : RAMWindow e.base e.textBytes := hfix.2.2.2.2.2.2.1 ▸ hadm0.placed
  have hplaced0 := layoutCaller hfix span
  have hstkBounds : 0x80000000 + 656 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm0.stackRAM
    change 0x80000000 + 656 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 32#64
  have ⟨hsp0_ge, hsp1_nat⟩ := stack_ge_bound hstkBounds
  change 656 ≤ sp0.toNat at hsp0_ge
  change sp1.toNat = sp0.toNat - 32 at hsp1_nat
  have hsp1_al16 : sp1.toNat % 16 = 0 := by
    have hal : sp0.toNat % 16 = 0 := hadm0.spAligned
    rw [hsp1_nat]; omega
  have hstk_32 : ∀ p, Within sp1.toNat 32 p → stack e p := by
    intro p hp; unfold Within at hp; unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat; dsimp only [sp0] at *; rw [hsp1_nat] at hp; omega

  let shaArgs : ShaShortArgs := (shaArgsAt e a)
  let eSha := mkShaEnv e pre.m7 pre.s7
  have hlen_sp : lengthAddress e = sp0.toNat - 24 := rfl
  have hlen_fit : Fits (lengthAddress e) 8 := by unfold Fits; rw [hlen_sp]; have := sp0.isLt; omega
  have hlen_align : lengthAddress e % 8 = 0 := by
    rw [hlen_sp]
    have ha := hadm0.spAligned
    change sp0.toNat % 16 = 0 at ha
    omega
  have hlen_stk (p) (hp : Within (lengthAddress e) 8 p) : stack e p := by
    apply hstk_32 p
    unfold Within at *
    rw [hlen_sp] at hp
    rw [hsp1_nat]
    omega
  have hlen_apart : Apart (lengthAddress e) 8 a.out 32 := by
    by_contra h
    unfold Apart at h
    push Not at h
    let n := max (lengthAddress e) a.out
    have hn : n < 2^64 := by
      have hf := hent.2.2.1
      unfold Fits at *
      dsimp [n]; omega
    have had : (addr n).toNat = n := Nat.mod_eq_of_lt hn
    have hp : Within (lengthAddress e) 8 (addr n) := by unfold Within; rw [had]; dsimp [n]; omega
    have hw : Within a.out 32 (addr n) := by unfold Within; rw [had]; dsimp [n]; omega
    exact (hadm0.stackApart _ (hlen_stk _ hp)).2.2 hw
  have hShaEnt : shaShortSpec.entry pre.s7.mem shaArgs :=
    sha256Short_entry pre.s7.mem a (lengthAddress e) hent pre.hs7_count hlen_align hlen_fit hlen_apart
  have hkind (p) (hp : shaShortSpec.readable pre.s7.mem shaArgs p) :
      spec.readable m a p ∨ Within (lengthAddress e) 8 p := by
    change Within a.kzg_commitment (u64At pre.s7.mem (lengthAddress e)) p ∨
      Within (lengthAddress e) 8 p at hp
    rwa [pre.hs7_count] at hp
  have heSha_stk_sub : ∀ p, stack eSha p → stack e p := by
    intro p hp; unfold stack at hp
    change (pre.s7.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (pre.s7.reg 2#5).toNat at hp
    rw [pre.hs7_sp] at hp; unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat
    rw [hsp1_nat, Nat.sub_sub] at hp
    exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.sub_le _ _)⟩
  have heSha_img_sub : ∀ p, image eSha p → image e p := fun _ hp => hp
  have heSha_fix : Lantern.RISCV64.lantern_sha256_short.fixEnv eSha :=
    ⟨rfl, hfix.2.1, hfix.2.2.1.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hShaAdm : Lantern.RISCV64.lantern_sha256_short.machine.admissible eSha pre.s7.mem shaArgs := by
    refine ⟨heSha_fix, ?_⟩
    refine
      { board := pre.hb7
        view := pre.hag7
        placed := span
        imageRead := pre.hs7_sha_load
        memory := fun _ => rfl
        pc := by dsimp only [eSha, mkShaEnv, shortEnv]; rw [pre.hs7_pc, BitVec.add_zero]
        argCount := by simp [Lantern.Reference.Sha256Short.argsList]
        argRegs := fun i hi => by
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            change i < [shaArgs.bytes, shaArgs.length, shaArgs.digest].length at hi
            simp only [List.length_cons, List.length_nil] at hi; omega
          dsimp only [eSha, mkShaEnv, shortEnv, Lantern.Reference.Sha256Short.argsList, shaArgs]
          rcases hi3 with rfl | rfl | rfl
          · exact pre.hs7_a0
          · exact pre.hs7_a1
          · exact pre.hs7_a2
        argFit := fun x hx => by
          simp only [Lantern.Reference.Sha256Short.argsList, shaArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hadm0.argFit a.kzg_commitment (by simp [argsList, KzgCommitmentToVersionedHash.argsList])
          · exact Nat.lt_of_lt_of_le (by unfold Fits at hlen_fit; omega : lengthAddress e < 2^64) (le_refl _)
          · exact hadm0.argFit a.out (by simp [argsList, KzgCommitmentToVersionedHash.argsList])
        spAligned := by change (pre.s7.reg 2#5).toNat % 16 = 0; rw [pre.hs7_sp]; exact hsp1_al16
        stackBound := rfl
        stackRAM := by
          dsimp only [eSha, mkShaEnv, shortEnv]
          change 0x80000000 + 624 ≤ (pre.s7.reg 2#5).toNat ∧ (pre.s7.reg 2#5).toNat ≤ 0x100000000
          change 0x80000000 + 656 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000 at hstkBounds
          have hafter : (pre.s7.reg 2#5).toNat = sp1.toNat := congrArg BitVec.toNat pre.hs7_sp
          rw [hafter, hsp1_nat]; omega
        raEven := by
          change (pre.s7.reg 1#5).toNat % 2 = 0; rw [pre.hs7_ra]
          exact pc_mod2_at hplaced0 hfix.2.2.1.2 (by decide) (by decide)
        stackApart := fun p hp => by
          have hs := heSha_stk_sub p hp; have ha := hadm0.stackApart p hs
          refine ⟨fun him => ha.1 (heSha_img_sub p him), ?_, ha.2.2⟩
          intro hr
          rcases hkind p hr with hr | hlocal
          · exact ha.2.1 hr
          · have hbelow : p.toNat < (pre.s7.reg 2#5).toNat := hp.2
            rw [pre.hs7_sp] at hbelow
            change p.toNat < sp1.toNat at hbelow
            rw [hsp1_nat] at hbelow
            unfold Within at hlocal; rw [hlen_sp] at hlocal
            omega
        dataApart := fun p hp => fun him => hadm0.dataApart p hp (heSha_img_sub p him)
        stackPerm := fun p hp => by
          have h1 := hadm0.stackPerm p (heSha_stk_sub p hp)
          rw [hfix.2.2.2.2.2.2.2.2.1, hfix.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
        readPerm := fun p hp => by
          have h1 := (hkind p hp).elim (hadm0.readPerm p) (fun hr => (hadm0.stackPerm p (hlen_stk p hr)).1)
          rw [hfix.2.2.2.2.2.2.2.2.1] at h1
          exact h1
        writePerm := fun p hp => by
          have h1 := hadm0.writePerm p hp
          rw [hfix.2.2.2.2.2.2.2.2.1, hfix.2.2.2.2.2.2.2.2.2.1] at h1; exact h1 }
  obtain ⟨⟨fShaFinal, runSha, hexecSha⟩, hAllSha⟩ :=
    Lantern.RISCV64.lantern_sha256_short.equal eSha pre.s7.mem shaArgs hShaEnt hShaAdm
  have hbSha := Lantern.RISCV64.lantern_sha256_short.exec_full_board hShaEnt hShaAdm hexecSha
  have hShaPair := hAllSha fShaFinal runSha hexecSha
  rcases hexecSha with ⟨evsSha, hwSha, rfl⟩
  let mSha := fShaFinal.sail
  let fSha := fShaFinal.cpu
  have hGuarSha := hShaPair.1
  have hRetSha := hShaPair.2
  have hagSha : StateAgrees ramWindowPred mSha fSha := sailWalk_sha_stateAgrees hwSha
  have hfsha_pc : fSha.pc = caller e + 24#64 := by
    have h := hRetSha.1; change fSha.pc = eSha.cpu.reg 1 at h
    simpa only [show (1 : Reg) = 1#5 from rfl, eSha, mkShaEnv, shortEnv, pre.hs7_ra] using h
  have hfsha_pres : ∀ r ∈ lp64dPreservedRegs, fSha.reg (BitVec.ofNat 5 r) = pre.s7.reg (BitVec.ofNat 5 r) :=
    hRetSha.2
  have hfsha_out : ∀ p, ¬Within a.out 32 p → ¬stack eSha p → fSha.mem p = pre.s7.mem p :=
    fun p hnw hns => hGuarSha.unchanged p hnw (fun h => nomatch h) hns
  have hfsha_out' : ∀ p, ¬Within a.out 32 p → ¬stack (mkShaEnv e mSha pre.s7) p → fSha.mem p = pre.s7.mem p :=
    fun p hnw hns => hfsha_out p hnw hns
  have hs7_kzg_eq : ∀ p, Within a.kzg_commitment 48 p → pre.s7.mem p = m p := fun p hp => by
    rw [pre.hs7_mem_out p (fun hw => (hadm0.stackApart _ (hstk_32 _ hw)).2.1 hp), hadm0.memory p]
  have hfsha_dig_m : HoldsBytes fSha.mem a.out (ExternalBridge.digestToBytes
      (EthLib.Cryptography.Hash.Sha256.hash32 (bytesAt m a.kzg_commitment 48))) := by
    rw [← shaDigest_of_payload pre.s7.mem m a (lengthAddress e) hent.1 pre.hs7_count hs7_kzg_eq]
    exact hGuarSha.result.2
  obtain ⟨post⟩ := run_post_call hent hadm hbSha hagSha pre.hs7_sp pre.hs7_pres pre.hs7_mem_out
    pre.hs7_load pre.hs7_slot0 pre.hs7_slot16 hfsha_pc hfsha_pres hfsha_dig_m hfsha_out'
  have wSha : SailWalk e.textBytes (caller e) e.base (shaAddress e) pre.m7 pre.s7 post.fSail post.fCpu
      (evsSha ++ postEvents (caller e) (e.cpu.reg 2#5) (addr a.out)) :=
    SailWalk.callSha pre.hs7_pc hwSha post.hwPost
  have hwAll := pre.hwPre post.fSail post.fCpu _ wSha
  have hStackSha_bound : ∀ ev ∈ evsSha, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 656 := by
    intro ev hev
    have hstk := hGuarSha.stack
    dsimp only [Lantern.Proofs.RISCV64.Contract.project, Lantern.Proofs.RISCV64.Contract.stackUse] at hstk
    have hmem_sp : (eSha.cpu.reg 2 - ev.sp).toNat ∈ evsSha.map fun ev => (eSha.cpu.reg 2 - ev.sp).toNat :=
      List.mem_map.mpr ⟨ev, hev, rfl⟩
    have hle624 : (pre.s7.reg 2#5 - ev.sp).toNat ≤ 624 := by
      have h1 := mem_le_foldl_max (init := 0) hmem_sp
      change (pre.s7.reg 2#5 - ev.sp).toNat ≤ _ at h1
      have h624 : Sha256Short.spec.stackBound .riscv64 pre.s7.mem shaArgs = 624 := rfl
      rw [h624] at hstk
      omega
    have hadd : e.cpu.reg 2#5 - ev.sp = 32#64 + (pre.s7.reg 2#5 - ev.sp) := by
      rw [pre.hs7_sp]; bv_omega
    rw [hadd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨⟨pre.m7, pre.s7, mSha, fSha, evsSha, post.fSail, post.fCpu, hwAll, hShaEnt, hShaAdm,
    ⟨evsSha, hwSha, rfl⟩, hGuarSha, heSha_fix, pre.hs7_pc, pre.hs7_ra, pre.hs7_sp, pre.hs7_a0, pre.hs7_a1,
    pre.hs7_count, pre.hs7_a2, pre.hs7_pres, pre.hs7_mem_out, post.hfCpu_pc, post.hfCpu_a0, post.hfCpu_pres,
    post.hfCpu_dig, post.hfCpu_out, hStackSha_bound⟩⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  obtain ⟨ex⟩ := exec_full hent hadm
  have hfix := hadm.1
  have hadm0 := hadm.2
  have hbound : e.bound = 656 := hadm0.stackBound
  have span : RAMWindow e.base e.textBytes := hfix.2.2.2.2.2.2.1 ▸ hadm0.placed
  let evs := preEvents (caller e) e.base (e.cpu.reg 2#5) ++ (ex.evsSha ++ postEvents (caller e) (e.cpu.reg 2#5) (addr a.out))
  let f0 : Lantern.Proofs.RISCV64.Contract.Final := ⟨ex.fSail, ex.fCpu⟩
  let run0 := project e ex.fCpu evs
  have hwalk0 : SailWalk e.textBytes (caller e) e.base (shaAddress e) e.sail e.cpu f0.sail f0.cpu evs := ex.hwAll
  refine ⟨⟨f0, run0, ⟨evs, by rw [hfix.2.2.2.2.2.2.2.2.2.2.1]; exact hwalk0, rfl⟩⟩, ?_⟩
  intro f run hexec
  rcases hexec with ⟨evs', hexec', rfl⟩
  have hexec'' : SailWalk e.textBytes (caller e) e.base (shaAddress e) e.sail e.cpu f.sail f.cpu evs' := by
    rw [← hfix.2.2.2.2.2.2.2.2.2.2.1]; exact hexec'
  obtain ⟨_, hcpu, hevs⟩ := SailWalk.unique hexec'' hwalk0
  subst hevs
  have hproj : project e f.cpu evs = run0 := by rw [hcpu]
  rw [hproj]
  have hstkBounds : 0x80000000 + 656 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm0.stackRAM
    change 0x80000000 + 656 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 32#64
  have ⟨hsp0_ge, hsp1_nat⟩ := stack_ge_bound hstkBounds
  change 656 ≤ sp0.toNat at hsp0_ge
  change sp1.toNat = sp0.toNat - 32 at hsp1_nat
  have hsp1_noWrap : sp1.toNat + 32 ≤ 2 ^ 64 := by rw [hsp1_nat]; omega
  have hstk_32 : ∀ off < 32, stack e (sp1 + BitVec.ofNat 64 off) := by
    intro off hoff; unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ (sp1 + BitVec.ofNat 64 off).toNat ∧
      (sp1 + BitVec.ofNat 64 off).toNat < sp0.toNat
    have hltoff : sp1.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hltoff, hsp1_nat]
    dsimp only [sp0]; omega
  have heSha_stk_sub : ∀ p, stack (mkShaEnv e ex.m7 ex.s7) p → stack e p := by
    intro p hp; unfold stack at hp
    change (ex.s7.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (ex.s7.reg 2#5).toNat at hp
    rw [ex.hs7_sp] at hp; change sp1.toNat - 624 ≤ p.toNat ∧ p.toNat < sp1.toNat at hp
    unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat
    rw [hsp1_nat, Nat.sub_sub] at hp
    exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.sub_le _ _)⟩
  have heSha_img_sub : ∀ p, image (mkShaEnv e ex.m7 ex.s7) p → image e p := fun _ hp => hp
  have hpre_nil : ∀ w, dataBytes e w (preEvents (caller e) e.base (e.cpu.reg 2#5)) = [] := by
    intro w; cases w
    · simp [dataBytes, preEvents]
    · simp only [dataBytes, preEvents, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil, List.filter_append,
        show ((true : Bool) == true) = true from rfl, ↓reduceIte]
      dsimp only [DataAccess.addresses]
      rw [filter_stack_range_eq_nil e (sp1 + 16#64) 8 (fun j hj => by
            rw [BitVec.add_assoc, bv_ofNat_add]; exact hstk_32 (16 + j) (by omega)),
          filter_stack_range_eq_nil e sp1 8 (fun j hj => hstk_32 j (by omega)),
          filter_stack_range_eq_nil e (sp1 + 8#64) 8 (fun j hj => by
            rw [BitVec.add_assoc, bv_ofNat_add]; exact hstk_32 (8 + j) (by omega)), List.nil_append]
      rfl
  have hpost_reads_nil : dataBytes e false (postEvents (caller e) (e.cpu.reg 2#5) (addr a.out)) = [] := by
    simp only [dataBytes, postEvents, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
      List.append_nil, List.nil_append, List.filter_cons, List.filter_nil, List.filter_append,
      show ((true : Bool) == false) = false from rfl,
      show ((false : Bool) == false) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [DataAccess.addresses]
    rw [filter_stack_range_eq_nil e sp1 8 (fun j hj => hstk_32 j (by omega)),
        filter_stack_range_eq_nil e (sp1 + 16#64) 8 (fun j hj => by
          rw [BitVec.add_assoc, bv_ofNat_add]; exact hstk_32 (16 + j) (by omega)), List.nil_append]
  have hpost_writes_sub : ∀ p ∈ dataBytes e true (postEvents (caller e) (e.cpu.reg 2#5) (addr a.out)),
      Within a.out 32 p := by
    intro p hp
    simp [dataBytes, postEvents, DataAccess.addresses] at hp
    rcases hp with ⟨rfl, _⟩
    have hfit : Fits a.out 32 := hent.2.2.1
    unfold Fits at hfit; unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsha_writes_sub : ∀ p ∈ dataBytes e true ex.evsSha, Within a.out 32 p := by
    intro p hp
    rw [dataBytes_filter_subset e (mkShaEnv e ex.m7 ex.s7) true ex.evsSha heSha_stk_sub heSha_img_sub] at hp
    have hp' := (List.mem_filter.mp hp).1
    rcases ex.hGuarSha.writes p hp' with hw | hres
    · exact hw
    · cases hres
  have hsha_reads_sub : ∀ p ∈ dataBytes e false ex.evsSha,
      Within a.kzg_commitment 48 p ∨ Within a.out 32 p := by
    intro p hp
    rw [dataBytes_filter_subset e (mkShaEnv e ex.m7 ex.s7) false ex.evsSha heSha_stk_sub heSha_img_sub] at hp
    have hp' := (List.mem_filter.mp hp).1
    rcases ex.hGuarSha.reads p hp' with hr | hw | hres
    · change Within a.kzg_commitment (u64At ex.s7.mem (lengthAddress e)) p ∨
          Within (lengthAddress e) 8 p at hr
      rw [ex.hs7_count] at hr
      rcases hr with hp | hlen
      · exact Or.inl hp
      · have hs : stack e p := by
          unfold stack
          rw [hbound]
          change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat
          change sp0.toNat - 24 ≤ p.toNat ∧ p.toNat < sp0.toNat - 24 + 8 at hlen
          omega
        have hh := (List.mem_filter.mp hp).2
        simp [hs] at hh
    · exact Or.inr hw
    · cases hres
  dsimp only [run0, project, evs]
  refine ⟨?_, ?_⟩
  · refine
      { result := ⟨by simp [ex.hfCpu_a0]; rfl, ex.hfCpu_dig⟩
        writes := fun p hp => by
          dsimp only at hp
          rw [dataBytes_app, dataBytes_app, hpre_nil true, List.nil_append, List.mem_append] at hp
          rcases hp with hsha | hpost
          · exact Or.inl (hsha_writes_sub p hsha)
          · exact Or.inl (hpost_writes_sub p hpost)
        reads := fun p hp => by
          dsimp only at hp
          rw [dataBytes_app, dataBytes_app, hpre_nil false, List.nil_append, List.mem_append] at hp
          rcases hp with hsha | hpost
          · rcases hsha_reads_sub p hsha with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rw [hpost_reads_nil] at hpost; cases hpost
        unchanged := fun p hnw _ hns => ex.hfCpu_out p hnw hns
        rollback := fun _ p hp => by cases hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          rw [calls_app, calls_app, List.mem_append] at hc
          rcases hc with hpre | hc'
          · have hpre_c : calls e (preEvents (caller e) e.base (e.cpu.reg 2#5)) = ["lantern_sha256_short"] := by
              simp [calls, preEvents, hfix.2.2.2.1]
            rw [hpre_c, List.mem_singleton] at hpre
            subst hpre; decide
          · rw [List.mem_append] at hc'
            rcases hc' with hsha | hpost
            · have hsep := short_ne_crypto hfix span
              have hceq := calls_target_of_sha hfix rfl hsep ex.hGuarSha.calls
              rw [hceq] at hsha
              have hsc := ex.hGuarSha.calls c hsha
              simp only [shaShortSpec, Lantern.Reference.Sha256Short.spec, List.mem_cons,
                List.not_mem_nil, or_false] at hsc
              subst hsc; decide
            · simp [calls, postEvents] at hpost
        stack := by
          dsimp only [spec, stackUse]
          apply foldl_max_le _ _ 656 (by omega)
          intro x hx
          rcases List.mem_map.mp hx with ⟨ev, hev, rfl⟩
          rw [List.mem_append] at hev
          rcases hev with hpre | hev'
          · simp only [preEvents, List.mem_cons, List.not_mem_nil, or_false] at hpre
            rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [show (2 : Reg) = 2#5 from rfl]
            all_goals (simp [show (2 : Reg) = 2#5 from rfl]; omega)
          · rw [List.mem_append] at hev'
            rcases hev' with hsha | hpost
            · exact ex.hStackSha_bound ev hsha
            · simp only [postEvents, List.mem_cons, List.not_mem_nil, or_false] at hpost
              rcases hpost with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp [show (2 : Reg) = 2#5 from rfl]; omega
              · simp [show (2 : Reg) = 2#5 from rfl]; omega
              · simp [show (2 : Reg) = 2#5 from rfl]; omega
              · simp [show (2 : Reg) = 2#5 from rfl]; omega
              · simp [show (2 : Reg) = 2#5 from rfl]; omega
              · simp [show (2 : Reg) = 2#5 from rfl]; omega
              · simp [show (2 : Reg) = 2#5 from rfl]
        steps := by
          have hst := ex.hGuarSha.steps
          dsimp only [project, Lantern.RISCV64.lantern_sha256_short.stepBound, shaArgsAt,
            Sha256Short.Args.byteCount] at hst
          rw [ex.hs7_count] at hst
          have hpre_len : (preEvents (caller e) e.base (e.cpu.reg 2#5)).length = 9 := rfl
          have hpost_len : (postEvents (caller e) (e.cpu.reg 2#5) (addr a.out)).length = 7 := rfl
          simp only [List.length_append, hpre_len, hpost_len, stepBound]
          omega
        effects := rfl }
  · dsimp only [machine, Lantern.Proofs.RISCV64.Contract.machine, Returned]
    rw [hcpu]
    exact ⟨ex.hfCpu_pc, ex.hfCpu_pres⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hentry1 hentry2 hadm1 hadm2 hpub hMemEq hexec1 hexec2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  obtain ⟨ex1⟩ := exec_full hentry1 hadm1
  obtain ⟨ex2⟩ := exec_full hentry2 hadm2
  rcases hexec1 with ⟨evs1, hwalk1, rfl⟩
  rcases hexec2 with ⟨evs2, hwalk2, rfl⟩
  have hwalk1a : SailWalk e₁.textBytes (caller e₁) e₁.base (shaAddress e₁) e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := by
    rw [← hadm1.1.2.2.2.2.2.2.2.2.2.2.1]; exact hwalk1
  have hwalk2a : SailWalk e₂.textBytes (caller e₂) e₂.base (shaAddress e₂) e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := by
    rw [← hadm2.1.2.2.2.2.2.2.2.2.2.2.1]; exact hwalk2
  obtain ⟨_, _, hevs1⟩ := SailWalk.unique hwalk1a ex1.hwAll
  obtain ⟨_, _, hevs2⟩ := SailWalk.unique hwalk2a ex2.hwAll
  subst hevs1; subst hevs2
  have hbase_eq : e₁.base = e₂.base := hpub.1
  have hsp_eq : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have htext_eq : e₁.textBytes = e₂.textBytes := hpub.2.1
  have hcaller_eq : caller e₁ = caller e₂ := by unfold caller; rw [hbase_eq, hpub.2.2.1]
  have hlen_eq : lengthAddress e₁ = lengthAddress e₂ := by unfold lengthAddress; rw [hsp_eq]
  have hargs_eq : shaArgsAt e₁ a = shaArgsAt e₂ a := by unfold shaArgsAt; rw [hlen_eq]
  have hpre_eq : preEvents (caller e₁) e₁.base (e₁.cpu.reg 2#5) = preEvents (caller e₂) e₂.base (e₂.cpu.reg 2#5) := by
    rw [hcaller_eq, hbase_eq, hsp_eq]
  have hpost_eq : postEvents (caller e₁) (e₁.cpu.reg 2#5) (addr a.out) =
      postEvents (caller e₂) (e₂.cpu.reg 2#5) (addr a.out) := by
    rw [hcaller_eq, hsp_eq]
  have hstkBounds1 : 0x80000000 + 656 ≤ (e₁.cpu.reg 2#5).toNat ∧ (e₁.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm1.2.stackRAM
    change 0x80000000 + 656 ≤ (e₁.cpu.reg 2).toNat ∧ (e₁.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hstkBounds2 : 0x80000000 + 656 ≤ (e₂.cpu.reg 2#5).toNat ∧ (e₂.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm2.2.stackRAM
    change 0x80000000 + 656 ≤ (e₂.cpu.reg 2).toNat ∧ (e₂.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have ⟨_, hsp1_nat1⟩ := stack_ge_bound hstkBounds1
  have ⟨_, hsp1_nat2⟩ := stack_ge_bound hstkBounds2
  have hShaPub : Lantern.Proofs.RISCV64.Contract.SamePublic
      (mkShaEnv e₁ ex1.m7 ex1.s7) (mkShaEnv e₂ ex2.m7 ex2.s7) := by
    refine ⟨hbase_eq, htext_eq, rfl, rfl,
      by dsimp only [mkShaEnv, shortEnv]; rw [ex1.hs7_pc, ex2.hs7_pc, hbase_eq],
      by dsimp only [mkShaEnv, shortEnv]; rw [show (1 : Reg) = 1#5 from rfl, ex1.hs7_ra, ex2.hs7_ra, hcaller_eq],
      by dsimp only [mkShaEnv, shortEnv]; rw [show (2 : Reg) = 2#5 from rfl, ex1.hs7_sp, ex2.hs7_sp, hsp_eq],
      fun r hr => by
        dsimp only [mkShaEnv, shortEnv]
        simp only [lp64dArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show (BitVec.ofNat 5 10) = 10#5 from rfl, ex1.hs7_a0, ex2.hs7_a0]
        · rw [show (BitVec.ofNat 5 11) = 11#5 from rfl, ex1.hs7_a1, ex2.hs7_a1, hlen_eq]
        · rw [show (BitVec.ofNat 5 12) = 12#5 from rfl, ex1.hs7_a2, ex2.hs7_a2]
        all_goals
          (rw [ex1.hs7_pres _ (by decide) (by decide) (by decide) (by decide) (by decide),
               ex2.hs7_pres _ (by decide) (by decide) (by decide) (by decide) (by decide)]
           exact hpub.2.2.2.2.2.2.2 _ (by simp [lp64dArgRegs]))⟩
  have public_payload : ∀ p, spec.readable m₁ a p → ex1.s7.mem p = ex2.s7.mem p := by
    intro p hp_rd
    have hb1 : e₁.bound = 656 := hadm1.2.stackBound
    have hstk1 : ¬Within (e₁.cpu.reg 2#5 - 32#64).toNat 32 p := by
      intro hw
      have hst : stack e₁ p := by
        unfold stack; rw [hb1, show (2 : Reg) = 2#5 from rfl]
        unfold Within at hw; rw [hsp1_nat1] at hw; omega
      exact (hadm1.2.stackApart p hst).2.1 hp_rd
    have hstk2 : ¬Within (e₂.cpu.reg 2#5 - 32#64).toNat 32 p := by
      intro hw; rw [← hsp_eq] at hw
      have hst : stack e₁ p := by
        unfold stack; rw [hb1, show (2 : Reg) = 2#5 from rfl]
        unfold Within at hw; rw [hsp1_nat1] at hw; omega
      exact (hadm1.2.stackApart p hst).2.1 hp_rd
    rw [ex1.hs7_mem_out p hstk1, ex2.hs7_mem_out p hstk2, hadm1.2.memory p, hadm2.2.memory p]
    exact hMemEq p hp_rd (by simp [spec, KzgCommitmentToVersionedHash.spec])
  have hShaMemEq : ∀ p, shaShortSpec.readable ex1.s7.mem (shaArgsAt e₁ a) p →
      ¬shaShortSpec.secret ex1.s7.mem (shaArgsAt e₁ a) p →
      ex1.s7.mem p = ex2.s7.mem p := by
    intro p hp _
    have hk : Within a.kzg_commitment 48 p ∨ Within (lengthAddress e₁) 8 p := by
      change Within a.kzg_commitment (u64At ex1.s7.mem (lengthAddress e₁)) p ∨
        Within (lengthAddress e₁) 8 p at hp
      rwa [ex1.hs7_count] at hp
    rcases hk with hp_rd | hlocal
    · exact public_payload p hp_rd
    · exact lengthByte_eq ex1.hs7_count (hlen_eq.symm ▸ ex2.hs7_count) p hlocal

  have hShaEnt2 := hargs_eq.symm ▸ ex2.hShaEnt
  have hShaAdm2 := hargs_eq.symm ▸ ex2.hShaAdm
  obtain ⟨hSha_rd, hSha_wr, hSha_calls, _, hSha_steps⟩ :=
    Lantern.RISCV64.lantern_sha256_short.publicTrace (mkShaEnv e₁ ex1.m7 ex1.s7)
      (mkShaEnv e₂ ex2.m7 ex2.s7) ex1.s7.mem ex2.s7.mem
      (shaArgsAt e₁ a) ⟨ex1.mSha, ex1.fSha⟩ ⟨ex2.mSha, ex2.fSha⟩
      _ _ ex1.hShaEnt hShaEnt2 ex1.hShaAdm hShaAdm2 hShaPub hShaMemEq ex1.hShaExec ex2.hShaExec
  dsimp only [Lantern.Proofs.RISCV64.Contract.project] at hSha_rd hSha_wr hSha_calls hSha_steps
  have hpred : ∀ q : Addr,
      (!decide (stack e₁ q) && !decide (image e₁ q)) =
      (!decide (stack e₂ q) && !decide (image e₂ q)) := by
    intro q
    have hb1 : e₁.bound = 656 := hadm1.2.stackBound
    have hb2 : e₂.bound = 656 := hadm2.2.stackBound
    have hst : stack e₁ q ↔ stack e₂ q := by
      unfold stack
      rw [show (2 : Reg) = 2#5 from rfl, hb1, hb2, hsp_eq]
    have him : image e₁ q ↔ image e₂ q := by
      unfold image
      rw [hbase_eq, htext_eq]
    have hs_dec : decide (stack e₁ q) = decide (stack e₂ q) := by
      by_cases h : stack e₁ q
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hi_dec : decide (image e₁ q) = decide (image e₂ q) := by
      by_cases h : image e₁ q
      · simp [h, him.mp h]
      · simp [h, mt him.mpr h]
    rw [hs_dec, hi_dec]
  have heSha_stk1 : ∀ p, stack (mkShaEnv e₁ ex1.m7 ex1.s7) p → stack e₁ p := by
    intro p hp; unfold stack at hp
    change (ex1.s7.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (ex1.s7.reg 2#5).toNat at hp
    rw [ex1.hs7_sp, hsp1_nat1] at hp
    unfold stack; rw [show (2 : Reg) = 2#5 from rfl]
    have hb1 : e₁.bound = 656 := hadm1.2.stackBound
    rw [hb1, Nat.sub_sub] at *
    exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.sub_le _ _)⟩
  have heSha_img1 : ∀ p, image (mkShaEnv e₁ ex1.m7 ex1.s7) p → image e₁ p := fun _ hp => hp
  have heSha_stk2 : ∀ p, stack (mkShaEnv e₂ ex2.m7 ex2.s7) p → stack e₂ p := by
    intro p hp; unfold stack at hp
    change (ex2.s7.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (ex2.s7.reg 2#5).toNat at hp
    rw [ex2.hs7_sp, hsp1_nat2] at hp
    unfold stack; rw [show (2 : Reg) = 2#5 from rfl]
    have hb2 : e₂.bound = 656 := hadm2.2.stackBound
    rw [hb2, Nat.sub_sub] at *
    exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.sub_le _ _)⟩
  have heSha_img2 : ∀ p, image (mkShaEnv e₂ ex2.m7 ex2.s7) p → image e₂ p := fun _ hp => hp
  have hdata_eq : ∀ w, dataBytes e₁ w ex1.evsSha = dataBytes e₂ w ex2.evsSha := by
    intro w
    rw [dataBytes_filter_subset e₁ (mkShaEnv e₁ ex1.m7 ex1.s7) w ex1.evsSha heSha_stk1 heSha_img1,
        dataBytes_filter_subset e₂ (mkShaEnv e₂ ex2.m7 ex2.s7) w ex2.evsSha heSha_stk2 heSha_img2]
    cases w
    · rw [hSha_rd]; congr 1; funext q; exact hpred q
    · rw [hSha_wr]; congr 1; funext q; exact hpred q
  have hpre_data : ∀ w, dataBytes e₁ w (preEvents (caller e₁) e₁.base (e₁.cpu.reg 2#5)) =
      dataBytes e₂ w (preEvents (caller e₂) e₂.base (e₂.cpu.reg 2#5)) := by
    intro w; unfold dataBytes; rw [hpre_eq]; congr 1; funext q; exact hpred q
  have hpost_data : ∀ w, dataBytes e₁ w (postEvents (caller e₁) (e₁.cpu.reg 2#5) (addr a.out)) =
      dataBytes e₂ w (postEvents (caller e₂) (e₂.cpu.reg 2#5) (addr a.out)) := by
    intro w; unfold dataBytes; rw [hpost_eq]; congr 1; funext q; exact hpred q
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]
    rw [dataBytes_app, dataBytes_app, dataBytes_app, dataBytes_app,
      hpre_data false, hdata_eq false, hpost_data false]
  · dsimp only [project]
    rw [dataBytes_app, dataBytes_app, dataBytes_app, dataBytes_app,
      hpre_data true, hdata_eq true, hpost_data true]
  · dsimp only [project]
    rw [calls_app, calls_app, calls_app, calls_app]
    have hc_pre : calls e₁ (preEvents (caller e₁) e₁.base (e₁.cpu.reg 2#5)) =
        calls e₂ (preEvents (caller e₂) e₂.base (e₂.cpu.reg 2#5)) := by
      simp [calls, preEvents, hadm1.1.2.2.2.1, hadm2.1.2.2.2.1]
    have hc_post : calls e₁ (postEvents (caller e₁) (e₁.cpu.reg 2#5) (addr a.out)) =
        calls e₂ (postEvents (caller e₂) (e₂.cpu.reg 2#5) (addr a.out)) := by
      simp [calls, postEvents]
    have hc_sha1 := calls_target_of_sha hadm1.1 rfl (short_ne_crypto hadm1.1
      (hadm1.1.2.2.2.2.2.2.1 ▸ hadm1.2.placed)) ex1.hGuarSha.calls
    have hc_sha2 := calls_target_of_sha hadm2.1 rfl (short_ne_crypto hadm2.1
      (hadm2.1.2.2.2.2.2.2.1 ▸ hadm2.2.placed)) ex2.hGuarSha.calls
    rw [hc_pre, hc_sha1, hc_sha2, hSha_calls, hc_post]
  · dsimp only [project]
    simp only [List.length_append, hpre_eq, hpost_eq, hSha_steps]

/-! ## Section 9: Non-Vacuity Witness -/

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'


private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x81000000, 0x82000000⟩

private def nvCaller : Addr := nvBase + 64#64
private def nvCrypto : Addr := nvBase + 128#64
private def textSize : Nat := 128 + shaImageSize

private def nvShortBytes := Lantern.RISCV64.lantern_sha256_short.patchedCallerBytes textSize
private def nvCallerBytes := linkedBytes (displacement nvCaller nvBase)
private def nvCryptoBytes := Crypto.RISCV64.image.toList.map UInt8.toBitVec

private def nvPrefix := nvShortBytes ++ List.replicate 4 0#8
private def nvMiddle := nvCallerBytes ++ List.replicate 24 0#8
private def imageCodeBytes := (nvPrefix ++ nvMiddle) ++ nvCryptoBytes

private theorem nvShortLength : nvShortBytes.length = 60 := by decide
private theorem nvCallerLength : nvCallerBytes.length = 40 := linkedBytes_length _
set_option maxRecDepth 16384 in
private theorem nvCryptoLength : nvCryptoBytes.length = 1344 := by decide

private theorem nvPrefixLength : nvPrefix.length = 64 := by
  simp [nvPrefix, nvShortLength]

private theorem nvMiddleLength : nvMiddle.length = 64 := by
  simp [nvMiddle, nvCallerLength]

private theorem imageCodeBytes_length : imageCodeBytes.length = textSize := by
  rw [imageCodeBytes, List.length_append, List.length_append, nvPrefixLength,
    nvMiddleLength, nvCryptoLength]; rfl

private theorem list_getElem!_eq (xs : List (BitVec 8)) (i : Nat) (hi : i < xs.length) :
    xs[i]! = xs[i]'hi := getElem!_pos xs i hi

private theorem nvAddress (j : Nat) (hj : j < textSize) :
    (nvBase + BitVec.ofNat 64 j).toNat = 0x80000000 + j := by
  change j < 1472 at hj
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80000000 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textSize then
    imageCodeBytes[p.toNat - 0x80000000]!
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes

private def nvCpu : CPU :=
  { pc := nvCaller
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then BitVec.ofNat 64 nvArgs.kzg_commitment
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees ramWindowPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  unfold ramWindowPred at hp; rw [decide_eq_true_eq] at hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases hk : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textSize
  · have hlen : p.toNat - 0x80000000 < imageCodeBytes.length := by
      rw [imageCodeBytes_length]; omega
    have hhit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes (p.toNat - 0x80000000) hlen
    rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
    rw [hhit]
    dsimp only [nvMem]
    simp only [hk, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq imageCodeBytes (p.toNat - 0x80000000) hlen).symm
  · have hmiss := fillBytes_get?_miss (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes p.toNat (by rw [imageCodeBytes_length]; omega)
    rw [hmiss, fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hp.1, by have := hp.2; omega⟩]
    simp [nvMem, hk]

private theorem nvByte (k : Nat) (hk : k < textSize) :
    nvMem (nvBase + BitVec.ofNat 64 k) = imageCodeBytes[k]! := by
  unfold nvMem
  rw [nvAddress k hk]
  simp only [show 0x80000000 ≤ 0x80000000 + k from by omega,
    show 0x80000000 + k < 0x80000000 + textSize from by omega,
    and_self, ↓reduceIte, Nat.add_sub_cancel_left]

set_option maxRecDepth 16384 in
private theorem nvMem_codeLoaded : CallerLoaded nvCaller nvBase nvMem ∧
    Lantern.RISCV64.lantern_sha256_short.CodeLoaded nvBase textSize nvMem := by
  constructor
  · intro j hj
    change nvMem (nvBase + 64#64 + BitVec.ofNat 64 j) = nvCallerBytes[j]!
    rw [BitVec.add_assoc, bv_ofNat_add, nvByte _ (by change 64+j < 1472; omega)]
    rw [list_getElem!_eq _ _ (by rw [imageCodeBytes_length]; change 64+j < 1472; omega),
      list_getElem!_eq _ _ (by rw [nvCallerLength]; exact hj)]
    unfold imageCodeBytes
    rw [List.getElem_append_left (by rw [List.length_append, nvPrefixLength, nvMiddleLength]; omega),
      List.getElem_append_right (by rw [nvPrefixLength]; omega)]
    have hidx : 64 + j - nvPrefix.length = j := by rw [nvPrefixLength]; omega
    have he := congrArg (fun i => nvMiddle[i]!) hidx
    have ha : 64 + j - nvPrefix.length < nvMiddle.length := by rw [hidx, nvMiddleLength]; omega
    have hb : j < nvMiddle.length := by rw [nvMiddleLength]; omega
    rw [getElem!_pos nvMiddle _ ha, getElem!_pos nvMiddle _ hb] at he
    rw [he]
    unfold nvMiddle
    apply List.getElem_append_left
  · refine ⟨by decide, ?_, ?_⟩
    · intro j hj
      change j < 60 at hj
      change nvMem (nvBase + BitVec.ofNat 64 j) = nvShortBytes[j]!
      rw [nvByte j (by change j < 1472; omega)]
      rw [list_getElem!_eq _ _ (by rw [imageCodeBytes_length]; change j < 1472; omega),
        list_getElem!_eq _ _ (by rw [nvShortLength]; exact hj)]
      unfold imageCodeBytes
      rw [List.getElem_append_left (by rw [List.length_append, nvPrefixLength, nvMiddleLength]; omega),
        List.getElem_append_left (by rw [nvPrefixLength]; omega)]
      unfold nvPrefix
      rw [List.getElem_append_left (by rw [nvShortLength]; exact hj)]
    · intro j hj
      change j < 1344 at hj
      change nvMem (nvBase + BitVec.ofNat 64 (128 + j)) = Crypto.RISCV64.image[j]!.toBitVec
      rw [nvByte _ (by change 128+j < 1472; omega)]
      rw [list_getElem!_eq _ _ (by rw [imageCodeBytes_length]; change 128+j < 1472; omega)]
      unfold imageCodeBytes
      rw [List.getElem_append_right (by rw [List.length_append, nvPrefixLength, nvMiddleLength]; omega)]
      have hidx : 128 + j - (nvPrefix ++ nvMiddle).length = j := by
        rw [List.length_append, nvPrefixLength, nvMiddleLength]; omega
      have he := congrArg (fun i => nvCryptoBytes[i]!) hidx
      have ha : 128 + j - (nvPrefix ++ nvMiddle).length < nvCryptoBytes.length := by
        rw [hidx, nvCryptoLength]; exact hj
      have hb : j < nvCryptoBytes.length := by rw [nvCryptoLength]; exact hj
      rw [getElem!_pos nvCryptoBytes _ ha, getElem!_pos nvCryptoBytes _ hb] at he
      rw [he]
      have hk : j < Crypto.RISCV64.image.size := by
        have hsize : Crypto.RISCV64.image.size = 1344 := by decide
        omega
      rw [show Crypto.RISCV64.image[j]!.toBitVec =
          (Crypto.RISCV64.image[j]'hk).toBitVec from by
        rw [getElem!_pos Crypto.RISCV64.image j hk]]
      simp only [nvCryptoBytes, List.getElem_map, Array.getElem_toList]

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := textSize
    entryOffset := 64
    bound := 656
    calleeName := fun a =>
      if a == nvBase then "lantern_sha256_short"
      else if a == nvCrypto then "crypto_sha256"
      else ""
    view := StateAgrees ramWindowPred nvSail nvCpu
    board := ScalarBoard nvSail
    placed := RAMWindow nvBase textSize
    imageRead := CallerLoaded nvCaller nvBase nvCpu.mem ∧
      Lantern.RISCV64.lantern_sha256_short.CodeLoaded nvBase textSize nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk textSize nvCaller nvBase nvCrypto }

private theorem nvEnv_fix : fixEnv nvEnv :=
  ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

private theorem nvEntry : spec.entry nvMem nvArgs := by
  unfold spec KzgCommitmentToVersionedHash.spec entry Fits Apart nvArgs
  dsimp only
  refine ⟨by decide, by decide, by decide, Or.inl (by decide)⟩

private theorem nvAdm : machine.admissible nvEnv nvMem nvArgs := by
  refine ⟨nvEnv_fix, ?_⟩
  have hplaced : RAMWindow nvBase textSize := by
    unfold RAMWindow nvBase textSize; decide
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := hplaced
      imageRead := nvMem_codeLoaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i = 0 ∨ i = 1 := by
          change i < [nvArgs.kzg_commitment, nvArgs.out].length at hi
          simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi2 with rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, KzgCommitmentToVersionedHash.argsList, nvArgs,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1472 := rfl
        have hbd : nvEnv.bound = 656 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · unfold spec KzgCommitmentToVersionedHash.spec readable nvArgs Within; simp only; omega
        · unfold spec KzgCommitmentToVersionedHash.spec writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1472 := rfl
        unfold spec KzgCommitmentToVersionedHash.spec writable nvArgs Within at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 656 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩
      readPerm := fun p hp => by
        unfold spec KzgCommitmentToVersionedHash.spec readable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        change ramWindowPred p 1 = true
        unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
      writePerm := fun p hp => by
        unfold spec KzgCommitmentToVersionedHash.spec writable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by unfold ramWindowPred; rw [decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨nvEnv, nvMem, nvArgs, nvEntry, nvAdm⟩

end Lantern.RISCV64.lantern_kzg_commitment_to_versioned_hash
