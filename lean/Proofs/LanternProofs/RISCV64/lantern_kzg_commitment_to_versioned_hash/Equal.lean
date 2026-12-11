import LanternReference.KzgCommitmentToVersionedHash
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_kzg_commitment_to_versioned_hashImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_sha256_short.Equal

/-!
Formal `Lantern.Contract.Spec.Equal`, `PublicTrace`, and `NonVacuity` proofs for
`lantern_kzg_commitment_to_versioned_hash` (`docs/reference/block-processing.md`,
Role L1, `deneb..gloas` × `mainnet`/`minimal`, 1-hop caller of
`lantern_sha256_short`) on RISC-V RV64GC (`LeanRV64D`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_kzg_commitment_to_versioned_hash.ShaReplay

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.Sha256Short
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.CryptoCall
open Lantern.RISCV64.lantern_sha256_short

set_option maxRecDepth 16384 in
private theorem sha_image_size : Crypto.RISCV64.image.size = shaImageSize := by decide

private theorem sha_code_end : Crypto.RISCV64.codeEnd = 0x416 := rfl

private theorem rawCodeBytes_length : rawCodeBytes.length = codeSize := by decide

private theorem patchedCallerBytes_length : patchedCallerBytes.length = codeSize := by decide

private theorem shaCodeBytes_length : shaCodeBytes.length = shaImageSize := by
  simp only [shaCodeBytes, List.length_map, Array.length_toList, sha_image_size]

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem imageCodeBytes_lt_codeSize (i : Nat) (hi : i < codeSize) :
    imageCodeBytes[i]! = patchedCallerBytes[i]! := by
  have hi_tot : i < imageCodeBytes.length := by
    rw [imageCodeBytes_length]; unfold textSize codeSize at *; omega
  have hi_c : i < patchedCallerBytes.length := by rw [patchedCallerBytes_length]; exact hi
  rw [list_getElem!_eq _ i hi_tot, list_getElem!_eq _ i hi_c]
  simp only [imageCodeBytes, List.append_assoc, List.getElem_append_left hi_c]

private theorem imageCodeBytes_sha (j : Nat) (hj : j < shaImageSize) :
    imageCodeBytes[shaOffset + j]! = Crypto.RISCV64.image[j]!.toBitVec := by
  have hpre : (patchedCallerBytes ++ List.replicate 6 0#8).length = shaOffset := by
    simp only [List.length_append, patchedCallerBytes_length, List.length_replicate]; rfl
  have hi_tot : shaOffset + j < ((patchedCallerBytes ++ List.replicate 6 0#8) ++ shaCodeBytes).length := by
    change shaOffset + j < imageCodeBytes.length
    rw [imageCodeBytes_length]; unfold shaOffset shaImageSize textSize at *; omega
  have hge : (patchedCallerBytes ++ List.replicate 6 0#8).length ≤ shaOffset + j := by rw [hpre]; omega
  change ((patchedCallerBytes ++ List.replicate 6 0#8) ++ shaCodeBytes)[shaOffset + j]! = _
  rw [list_getElem!_eq _ _ hi_tot, List.getElem_append_right hge]
  simp only [hpre, Nat.add_sub_cancel_left, shaCodeBytes, List.getElem_map, Array.getElem_toList]
  have hj' : j < Crypto.RISCV64.image.size := by rw [sha_image_size]; exact hj
  rw [getElem!_pos Crypto.RISCV64.image j hj']

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv_ofNat_add_one (off : Nat) :
    BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) := by
  simpa using bv_ofNat_add off 1

private theorem append4_eq (b3 b2 b1 b0 : BitVec 8) :
    ((b3.append b2).append b1).append b0 = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_toNat_eq; rfl

private theorem readValue2_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 2 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have hc : codeSize ≤ textSize := by decide
  rw [readValue, readValue, h1,
    hload off (by omega), hload (off + 1) (by omega),
    imageCodeBytes_lt_codeSize off (by omega),
    imageCodeBytes_lt_codeSize (off + 1) (by omega)]
  rfl

private theorem readValue4_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = expectedWordAt off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h2 : base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h3 : base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have hc : codeSize ≤ textSize := by decide
  rw [readValue, readValue, readValue, readValue, h1, h2, h3,
    hload off (by omega), hload (off + 1) (by omega),
    hload (off + 2) (by omega), hload (off + 3) (by omega),
    imageCodeBytes_lt_codeSize off (by omega),
    imageCodeBytes_lt_codeSize (off + 1) (by omega),
    imageCodeBytes_lt_codeSize (off + 2) (by omega),
    imageCodeBytes_lt_codeSize (off + 3) (by omega)]
  unfold expectedWordAt
  rfl

private theorem readValue2_of_word {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off :=
  readValue2_at hload (by omega)

private theorem hhalf_00 : expectedHalfAt 0x00 = 0x7175#16 := by decide
private theorem hhalf_02 : expectedHalfAt 0x02 = 0xe106#16 := by decide
private theorem hhalf_08 : expectedHalfAt 0x08 = 0xe016#16 := by decide
private theorem hhalf_0a : expectedHalfAt 0x0a = 0x42e1#16 := by decide
private theorem hhalf_0c : expectedHalfAt 0x0c = 0xe416#16 := by decide
private theorem hhalf_0e : expectedHalfAt 0x0e = 0xe82e#16 := by decide
private theorem hhalf_14 : expectedHalfAt 0x14 = 0xc989#16 := by decide
private theorem hhalf_1a : expectedHalfAt 0x1a = 0x0505#16 := by decide
private theorem hhalf_20 : expectedHalfAt 0x20 = 0x0305#16 := by decide
private theorem hhalf_22 : expectedHalfAt 0x22 = 0x15fd#16 := by decide
private theorem hhalf_24 : expectedHalfAt 0x24 = 0xf9ed#16 := by decide
private theorem hhalf_26 : expectedHalfAt 0x26 = 0x850a#16 := by decide
private theorem hhalf_28 : expectedHalfAt 0x28 = 0x85b2#16 := by decide
private theorem hhalf_32 : expectedHalfAt 0x32 = 0x4501#16 := by decide
private theorem hhalf_34 : expectedHalfAt 0x34 = 0x608a#16 := by decide
private theorem hhalf_36 : expectedHalfAt 0x36 = 0x6149#16 := by decide
private theorem hhalf_38 : expectedHalfAt 0x38 = 0x8082#16 := by decide

private theorem hword_04 : expectedWordAt 0x04 = 0x01858293#32 := by decide
private theorem hword_10 : expectedWordAt 0x10 = 0x01810313#32 := by decide
private theorem hword_16 : expectedWordAt 0x16 = 0x00054383#32 := by decide
private theorem hword_1c : expectedWordAt 0x1c = 0x00730023#32 := by decide
private theorem hword_2a : expectedWordAt 0x2a = 0x00000097#32 := by decide
private theorem hword_2e : expectedWordAt 0x2e = 0x016080e7#32 := by decide

private theorem hrvc_true (hw : BitVec 16)
    (h : hw = 0x7175#16 ∨ hw = 0xe106#16 ∨ hw = 0xe016#16 ∨ hw = 0x42e1#16 ∨
         hw = 0xe416#16 ∨ hw = 0xe82e#16 ∨ hw = 0xc989#16 ∨ hw = 0x0505#16 ∨
         hw = 0x0305#16 ∨ hw = 0x15fd#16 ∨ hw = 0xf9ed#16 ∨ hw = 0x850a#16 ∨
         hw = 0x85b2#16 ∨ hw = 0x4501#16 ∨ hw = 0x608a#16 ∨ hw = 0x6149#16 ∨
         hw = 0x8082#16) :
    isRVC hw = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hbase_04 : isRVC (expectedHalfAt 0x04) = false := by decide
private theorem hbase_10 : isRVC (expectedHalfAt 0x10) = false := by decide
private theorem hbase_16 : isRVC (expectedHalfAt 0x16) = false := by decide
private theorem hbase_1c : isRVC (expectedHalfAt 0x1c) = false := by decide
private theorem hbase_2a : isRVC (expectedHalfAt 0x2a) = false := by decide
private theorem hbase_2e : isRVC (expectedHalfAt 0x2e) = false := by decide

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
private theorem dec16_part1 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x7175#16).run s = .ok i00 s ∧
    (ext_decode_compressed 0xe106#16).run s = .ok i02 s ∧
    (ext_decode_compressed 0xe016#16).run s = .ok i08 s ∧
    (ext_decode_compressed 0x42e1#16).run s = .ok i0a s ∧
    (ext_decode_compressed 0xe416#16).run s = .ok i0c s ∧
    (ext_decode_compressed 0xe82e#16).run s = .ok i0e s ∧
    (ext_decode_compressed 0xc989#16).run s = .ok i14 s ∧
    (ext_decode_compressed 0x0505#16).run s = .ok i1a s ∧
    (ext_decode_compressed 0x0305#16).run s = .ok i20 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option linter.unusedSimpArgs false in
private theorem dec16_part2 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x15fd#16).run s = .ok i22 s ∧
    (ext_decode_compressed 0xf9ed#16).run s = .ok i24 s ∧
    (ext_decode_compressed 0x850a#16).run s = .ok i26 s ∧
    (ext_decode_compressed 0x85b2#16).run s = .ok i28 s ∧
    (ext_decode_compressed 0x4501#16).run s = .ok i32 s ∧
    (ext_decode_compressed 0x608a#16).run s = .ok i34 s ∧
    (ext_decode_compressed 0x6149#16).run s = .ok i36 s ∧
    (ext_decode_compressed 0x8082#16).run s = .ok i38 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_all (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x01858293#32).run s = .ok i04 s ∧
    (ext_decode 0x01810313#32).run s = .ok i10 s ∧
    (ext_decode 0x00054383#32).run s = .ok i16 s ∧
    (ext_decode 0x00730023#32).run s = .ok i1c s ∧
    (ext_decode 0x00000097#32).run s = .ok i2a s ∧
    (ext_decode 0x016080e7#32).run s = .ok i2e s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

/-! ## Section 3: Retire & Step Wrappers + Symbolic CPU Semantics -/

private theorem retire_load_byte {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 1 = true) :
    let a := s.reg base + imm.signExtend 64
    let v : Addr := (s.mem a).zeroExtend 64
    ∃ m', (retireScalar 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst v) :=
  retire_gpr m s agree board 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 1))) dst _
    (execute_LOAD1_RAM (setNextPC m (cpuAdvance s 4).pc) s base dst imm true
      (board.of_system (SystemRegistersAgree.setNextPC m _)) (agree.regs.next _)
      (agree.ram.of_mem_eq rfl) win allowed)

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

private theorem shaPerm_isSome_iff (eBase a : Addr) :
    (shaPerm eBase a).isSome = ramWindowPred a 1 := by
  unfold shaPerm ramWindowPred
  by_cases hw : RAMWindow a 1
  · simp [hw]; split <;> rfl
  · simp [hw]

private theorem shaPerm_isSome_iff_true (eBase a : Addr) :
    (shaPerm eBase a).isSome = true ↔ RAMWindow a 1 := by
  rw [shaPerm_isSome_iff, ramWindowPred, decide_eq_true_eq]

private theorem perm_rwx_rx : Arm64.Perm.rx.rwx = Arm64.Perm.rx := rfl
private theorem perm_rwx_rw : Arm64.Perm.rw.rwx = Arm64.Perm.rw := rfl

private theorem shaPerm_mem_perm_rx (eBase : Addr) (s : CPU) (a : Addr)
    (hw : RAMWindow a 1) (hin : eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize) :
    (toCryptoCPU s (shaPerm eBase)).mem.perm a = some Arm64.Perm.rx := by
  unfold toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn
  simp [shaPerm, hw, hin, perm_rwx_rx]

private theorem shaPerm_mem_perm_rw (eBase : Addr) (s : CPU) (a : Addr)
    (hw : RAMWindow a 1) (hout : ¬(eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize)) :
    (toCryptoCPU s (shaPerm eBase)).mem.perm a = some Arm64.Perm.rw := by
  unfold toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn
  simp [shaPerm, hw, hout, perm_rwx_rw]

private theorem crypto_to_scalarBoard {m : SailMachine}
    (bc : Crypto.RISCV64.SailPort.ScalarBoard m) : ScalarBoard m :=
  ⟨bc.misa, bc.privilege, bc.status, bc.security, bc.pmpConfig, bc.pmpAddresses, bc.htif, bc.pma⟩

private theorem sailRunToReturn_det : ∀ (k1 k2 : Nat) (m m1 m2 : SailMachine),
    (sailRunToReturn k1).run m = .ok true m1 →
    (sailRunToReturn k2).run m = .ok true m2 →
    m1 = m2
  | 0, _, _, _, _, h1, _ => by simp [sailRunToReturn] at h1
  | _, 0, _, _, _, _, h2 => by simp [sailRunToReturn] at h2
  | k1 + 1, k2 + 1, m, m1, m2, h1, h2 => by
    unfold sailRunToReturn at h1 h2
    rw [run_bind] at h1 h2
    cases hs : Lantern.Models.RISCV64.stepScalar.run m with
    | error _ _ => rw [hs] at h1; cases h1
    | ok opt mMid =>
      rw [hs] at h1 h2
      dsimp only at h1 h2
      cases opt with
      | none => simp at h1
      | some ast =>
        by_cases hret : Crypto.RISCV64.SailPort.scalarOp ast = some .ret
        · simp only [hret, ↓reduceIte, run_pure, EStateM.Result.ok.injEq] at h1 h2
          exact h1.2.symm.trans h2.2
        · simp only [hret, ↓reduceIte] at h1 h2
          exact sailRunToReturn_det k1 k2 mMid m1 m2 h1 h2

private theorem step_perm (i : Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (i.step s).mem.perm p = s.mem.perm p := by
  unfold Crypto.RISCV64.Instruction.step
  cases i.op with
  | store w _ _ _ =>
    cases w <;> simp [Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.write, Arm64.Memory.write32, Arm64.Memory.write64]
  | branch test lhs rhs _ =>
    dsimp only
    cases test.taken (s.reg lhs) (s.reg rhs) <;> rfl
  | _ => rfl

private theorem run_perm (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (Crypto.RISCV64.run code s).mem.perm p = s.mem.perm p := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => exact (ih (i.step s)).trans (step_perm i s p)


private theorem SailWalk.last' {eBase shaBase : Addr} {m m' : SailMachine} {s s1 : CPU} {inst : instruction}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = true)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1) :
    SailWalk eBase shaBase m s m' s1 [mkEvent s inst] :=
  heq ▸ SailWalk.last hne hs hr (heq ▸ hag)

private theorem SailWalk.step' {eBase shaBase : Addr} {m m' mf : SailMachine} {s s1 sf : CPU} {inst : instruction} {evs : List Event}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (rest : SailWalk eBase shaBase m' s1 mf sf evs) :
    SailWalk eBase shaBase m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step hne hs hr (heq ▸ hag) (heq ▸ rest)

private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hoff : off < textSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hts : textSize = 1408 := rfl
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem win2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 2 :=
  hplaced.offset (k := off) (size := 2) (by omega)

private theorem win4_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 4 :=
  hplaced.offset (k := off) (size := 4) (by omega)

private theorem rvc_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hct : off + 4 ≤ textSize := by unfold codeSize textSize at *; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win2_at hplaced hct,
    fun _ => win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    ?_, hrvc⟩
  simpa only [hhw] using readValue2_at hload hfit

private theorem base_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred (s.pc + 2#64) 2 = true) ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hct : off + 4 ≤ textSize := by unfold codeSize textSize at *; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (by
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := off + 2) (size := 2) (by omega)),
    ?_, ?_⟩
  · simpa only [hw] using readValue4_at hload hfit
  · rw [readValue2_of_word hload hfit]; exact hrvc

/-! ## Section 6: Per-Instruction `step_iXX` Lemmas (Opaque Boundaries) -/

private theorem step_rvc_gpr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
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
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag'⟩

private theorem step_i00 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 0#64) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i00) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 0 hpc (by decide) (by decide)
    0x7175#16 hhalf_00 (hrvc_true _ (by left; rfl)) i00 (dec16_part1 m board.misa).1
    (.Make_instruction_I (.ITYPE (0xf70#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0xf70#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0xf70#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x37#6 : BitVec 6) +++ 0#4).signExtend 64 = (0xf70#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i02 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 2#64)
    (hwin : RAMWindow (s.reg 2#5 + 128#64) 8)
    (hal : (s.reg 2#5 + 128#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i02) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i02) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_02 (hrvc_true _ (by right; left; rfl))
  have himm1 : (0x080#12 : BitVec 12).signExtend 64 = 128#64 := rfl
  have himm2 : ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 i02 1#5 2#5 0x080#12
    (by simpa only [himm1] using hwin) (by simpa only [himm1] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i02
    (dec16_part1 m board.misa).2.1 hret, hb', ?_⟩
  simpa only [cpuStep, himm1, himm2, show (0x080#12 : BitVec 12).signExtend 64 = 128#64 from by decide, ← store8Fun_eq_store64Mem] using hag'

private theorem step_i04 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 4#64) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i04) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_04 hbase_04
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 0x018#12 11#5 5#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 i04 5#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i04
    (dec32_all m board.privilege board.security).1 hret, hb', hag'⟩

private theorem step_i08 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 8#64)
    (hwin : RAMWindow (s.reg 2#5) 8) (hal : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i08) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i08) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_08 (hrvc_true _ (by right; right; left; rfl))
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 i08 5#5 2#5 0x000#12
    (by simpa only [himm, BitVec.add_zero] using hwin)
    (by simpa only [himm, BitVec.add_zero] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i08
    (dec16_part1 m board.misa).2.2.1 hret, hb', ?_⟩
  simpa only [cpuStep, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from by decide, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero, ← store8Fun_eq_store64Mem] using hag'

private theorem step_i0a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 10#64) :
    ∃ m', stepScalar.run m = .ok (some i0a) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0a) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 10 hpc (by decide) (by decide)
    0x42e1#16 hhalf_0a (hrvc_true _ (by right; right; right; left; rfl)) i0a
    (dec16_part1 m board.misa).2.2.2.1
    (.Make_instruction_I (.ITYPE (0x018#12, .Regidx 0#5, .Regidx 5#5, .ADDI))) 5#5 24#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x018#12 0#5 5#5 .ADDI)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i0c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 12#64)
    (hwin : RAMWindow (s.reg 2#5 + 8#64) 8) (hal : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i0c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0c) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_0c (hrvc_true _ (by right; right; right; right; left; rfl))
  have himm : (0x008#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 i0c 5#5 2#5 0x008#12
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i0c
    (dec16_part1 m board.misa).2.2.2.2.1 hret, hb', ?_⟩
  simpa only [cpuStep, show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = (0x008#12 : BitVec 12).signExtend 64 from rfl,
    ← store8Fun_eq_store64Mem] using hag'

private theorem step_i0e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 14#64)
    (hwin : RAMWindow (s.reg 2#5 + 16#64) 8) (hal : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i0e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0e) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_0e (hrvc_true _ (by right; right; right; right; right; left; rfl))
  have himm : (0x010#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 i0e 11#5 2#5 0x010#12
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i0e
    (dec16_part1 m board.misa).2.2.2.2.2.1 hret, hb', ?_⟩
  simpa only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = (0x010#12 : BitVec 12).signExtend 64 from rfl,
    ← store8Fun_eq_store64Mem] using hag'

private theorem step_i10 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 16#64) :
    ∃ m', stepScalar.run m = .ok (some i10) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i10) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_10 hbase_10
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 0x018#12 2#5 6#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 i10 6#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i10
    (dec32_all m board.privilege board.security).2.1 hret, hb', hag'⟩

private theorem step_i14 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 20#64) :
    ∃ m', stepScalar.run m = .ok (some i14) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i14) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_14 (hrvc_true _ (by right; right; right; right; right; right; left; rfl))
  have hev : ((0x012#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 11#5 0#5 0x012#13 hev hmod2
  have hzero : s.reg 0#5 = 0#64 := rfl
  simp only [hzero] at hexec
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch_expanded m s agree board 2 i14
    (.Make_instruction_B (.BTYPE (0x012#13, .Regidx 0#5, .Regidx 11#5, .BEQ)))
    (decide (s.reg 11#5 = 0#64)) (s.pc + (0x012#13 : BitVec 13).signExtend 64) rfl
    (by by_cases hc : s.reg 11#5 = 0#64 <;> simp [hc] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i14
    (dec16_part1 m board.misa).2.2.2.2.2.2.1 hret, hb', ?_⟩
  simpa only [cpuStep, show cregReg (.Cregidx 3#3) = 11#5 from rfl,
    show ((0x09#8 : BitVec 8) +++ 0#1).signExtend 64 = (0x012#13 : BitVec 13).signExtend 64 from rfl,
    decide_eq_true_eq] using hag'

private theorem step_i16 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 22#64)
    (hwin : RAMWindow (s.reg 10#5) 1) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i16) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_16 hbase_16
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hwin' : RAMWindow (s.reg 10#5 + (0x000#12 : BitVec 12).signExtend 64) 1 := by
    simpa only [himm, BitVec.add_zero] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_byte m s agree board 10#5 7#5 0x000#12
    hwin' (canReadSpan_of_ramWindow _ 1 hwin')
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i16
    (dec32_all m board.privilege board.security).2.2.1 hret, hb', hag'⟩

private theorem step_i1a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 26#64) :
    ∃ m', stepScalar.run m = .ok (some i1a) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1a) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 26 hpc (by decide) (by decide)
    0x0505#16 hhalf_1a (hrvc_true _ (by right; right; right; right; right; right; right; left; rfl)) i1a
    (dec16_part1 m board.misa).2.2.2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x001#12, .Regidx 10#5, .Regidx 10#5, .ADDI))) 10#5
    (s.reg 10#5 + 1#64) rfl
    (by simpa using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x001#12 10#5 10#5 .ADDI)
  simpa only [cpuStep, show ((0x01#6 : BitVec 6).signExtend 64) = 1#64 from rfl] using hs

private theorem step_i1c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 28#64)
    (hwin : RAMWindow (s.reg 6#5) 1) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1c) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_1c hbase_1c
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_byte m s agree board 6#5 7#5 0x000#12
    (by simpa only [himm, BitVec.add_zero] using hwin)
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i1c
    (dec32_all m board.privilege board.security).2.2.2.1 hret, hb', hag'⟩

private theorem step_i20 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 32#64) :
    ∃ m', stepScalar.run m = .ok (some i20) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i20) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 32 hpc (by decide) (by decide)
    0x0305#16 hhalf_20 (hrvc_true _ (by right; right; right; right; right; right; right; right; left; rfl)) i20
    (dec16_part1 m board.misa).2.2.2.2.2.2.2.2
    (.Make_instruction_I (.ITYPE (0x001#12, .Regidx 6#5, .Regidx 6#5, .ADDI))) 6#5
    (s.reg 6#5 + 1#64) rfl
    (by simpa using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x001#12 6#5 6#5 .ADDI)
  simpa only [cpuStep, show ((0x01#6 : BitVec 6).signExtend 64) = 1#64 from rfl] using hs

private theorem step_i22 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 34#64) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i22) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 34 hpc (by decide) (by decide)
    0x15fd#16 hhalf_22 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; left; rfl)) i22
    (dec16_part2 m board.misa).1
    (.Make_instruction_I (.ITYPE (0xfff#12, .Regidx 11#5, .Regidx 11#5, .ADDI))) 11#5
    (s.reg 11#5 + (0xfff#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0xfff#12 11#5 11#5 .ADDI)
  simpa only [cpuStep, show ((0x3f#6 : BitVec 6).signExtend 64) = (0xfff#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i24 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 36#64) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i24) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_24
      (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; left; rfl))
  have hev : ((0x1ff2#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 11#5 0#5 0x1ff2#13 hev hmod2
  have hzero : s.reg 0#5 = 0#64 := rfl
  simp only [hzero] at hexec
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch_expanded m s agree board 2 i24
    (.Make_instruction_B (.BTYPE (0x1ff2#13, .Regidx 0#5, .Regidx 11#5, .BNE)))
    (decide (s.reg 11#5 ≠ 0#64)) (s.pc + (0x1ff2#13 : BitVec 13).signExtend 64) rfl
    (by by_cases hc : s.reg 11#5 ≠ 0#64 <;> simp [hc] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i24
    (dec16_part2 m board.misa).2.1 hret, hb', ?_⟩
  simpa only [cpuStep, show cregReg (.Cregidx 3#3) = 11#5 from rfl,
    show ((0xf9#8 : BitVec 8) +++ 0#1).signExtend 64 = (0x1ff2#13 : BitVec 13).signExtend 64 from rfl,
    decide_eq_true_eq] using hag'

private theorem step_i26 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 38#64) :
    ∃ m', stepScalar.run m = .ok (some i26) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i26) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 38 hpc (by decide) (by decide)
    0x850a#16 hhalf_26 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; left; rfl)) i26
    (dec16_part2 m board.misa).2.2.1
    (.Make_instruction_R (.RTYPE (.Regidx 2#5, .Regidx 0#5, .Regidx 10#5, .ADD))) 10#5 (s.reg 2#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 2#5 10#5)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i28 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 40#64) :
    ∃ m', stepScalar.run m = .ok (some i28) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i28) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 40 hpc (by decide) (by decide)
    0x85b2#16 hhalf_28 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; left; rfl)) i28
    (dec16_part2 m board.misa).2.2.2.1
    (.Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 0#5, .Regidx 11#5, .ADD))) 11#5 (s.reg 12#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 12#5 11#5)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i2a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 42#64) :
    ∃ m', stepScalar.run m = .ok (some i2a) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i2a) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_2a hbase_2a
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 0x00000#20
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 i2a 1#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i2a
    (dec32_all m board.privilege board.security).2.2.2.2.1 hret, hb', hag'⟩

private theorem step_i2e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 46#64)
    (ht2 : (s.reg 1#5 + (0x016#12 : BitVec 12).signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i2e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i2e) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_2e hbase_2e
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s agree board 0x016#12 1#5 1#5 ht2
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i2e
    (dec32_all m board.privilege board.security).2.2.2.2.2 hret, hb', ?_⟩
  have hlsb := and_not_one_eq_self (s.reg 1#5 + (0x016#12 : BitVec 12).signExtend 64) ht2
  simpa only [cpuStep, hlsb] using hag'

private theorem step_i32 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 50#64) :
    ∃ m', stepScalar.run m = .ok (some i32) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i32) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 50 hpc (by decide) (by decide)
    0x4501#16 hhalf_32 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl)) i32
    (dec16_part2 m board.misa).2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x000#12, .Regidx 0#5, .Regidx 10#5, .ADDI))) 10#5 0#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x000#12 0#5 10#5 .ADDI)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i34 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 52#64)
    (hwin : RAMWindow (s.reg 2#5 + 128#64) 8)
    (hal : (s.reg 2#5 + 128#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i34) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i34) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_34
      (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl))
  have himm1 : (0x080#12 : BitVec 12).signExtend 64 = 128#64 := by decide
  have himm2 : ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 := by decide
  have hwin' : RAMWindow (s.reg 2#5 + (0x080#12 : BitVec 12).signExtend 64) 8 := by
    simpa only [himm1] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_8_expanded m s agree board 2 i34 2#5 1#5 0x080#12
    hwin' (by simpa only [himm1] using hal) (canReadSpan_of_ramWindow _ 8 hwin') rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i34
    (dec16_part2 m board.misa).2.2.2.2.2.1 hret, hb', ?_⟩
  simpa only [cpuStep, himm1, himm2] using hag'

private theorem step_i36 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 54#64) :
    ∃ m', stepScalar.run m = .ok (some i36) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i36) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 54 hpc (by decide) (by decide)
    0x6149#16 hhalf_36 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl)) i36
    (dec16_part2 m board.misa).2.2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x090#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0x090#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x090#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x09#6 : BitVec 6) +++ 0#4).signExtend 64 = (0x090#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i38 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 56#64)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i38) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i38) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_38
      (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; rfl))
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
    (lookup_setNextPC m _) hra2
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s agree board 2 i38
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) rfl
    (by simpa only [show (0#12 : BitVec 12) = 0#12 from rfl] using hexec)
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i38
    (dec16_part2 m board.misa).2.2.2.2.2.2.2 hret, hb', hag'⟩

/-! ## Section 7: Symbolic `cpuStep` Simplification & Address Arithmetic -/

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 - 144#64) := by
  simp only [cpuStep, show ((0x37#6 : BitVec 6) +++ 0#4).signExtend 64 = (-144#64 : BitVec 64) from by decide, BitVec.sub_eq_add_neg]
private theorem cpuStep_i02 (s : CPU) :
    cpuStep s i02 = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5 + 128#64) (s.reg 1#5) } := by
  simp only [cpuStep, show ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 from by decide]
private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 11#5 + 24#64) := by
  simp only [cpuStep, show (0x018#12 : BitVec 12).signExtend 64 = 24#64 from by decide]
private theorem cpuStep_i08 (s : CPU) :
    cpuStep s i08 = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5) (s.reg 5#5) } := by
  simp only [cpuStep, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from by decide, BitVec.add_zero]
private theorem cpuStep_i0a (s : CPU) :
    cpuStep s i0a = cpuPut (cpuAdvance s 2) 5#5 24#64 := by
  simp only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide]
private theorem cpuStep_i0c (s : CPU) :
    cpuStep s i0c = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 5#5) } := by
  simp only [cpuStep, show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 8#64 from by decide]
private theorem cpuStep_i0e (s : CPU) :
    cpuStep s i0e = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 11#5) } := by
  simp only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from by decide]
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = cpuPut (cpuAdvance s 4) 6#5 (s.reg 2#5 + 24#64) := by
  simp only [cpuStep, show (0x018#12 : BitVec 12).signExtend 64 = 24#64 from by decide]
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = { s with pc := if s.reg 11#5 = 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc } := by
  simp only [cpuStep, show cregReg (.Cregidx 3#3) = 11#5 from rfl, show ((0x09#8 : BitVec 8) +++ 0#1).signExtend 64 = 18#64 from by decide]
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = cpuPut (cpuAdvance s 4) 7#5 ((s.mem (s.reg 10#5)).zeroExtend 64) := by
  simp only [cpuStep, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
private theorem cpuStep_i1a (s : CPU) :
    cpuStep s i1a = cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 1#64) := by
  simp only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = 1#64 from by decide]
private theorem cpuStep_i1c (s : CPU) :
    cpuStep s i1c = { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 6#5) ((s.reg 7#5).setWidth 8) } := by
  simp only [cpuStep, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
private theorem cpuStep_i20 (s : CPU) :
    cpuStep s i20 = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + 1#64) := by
  simp only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = 1#64 from by decide]
private theorem cpuStep_i22 (s : CPU) :
    cpuStep s i22 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 - 1#64) := by
  simp only [cpuStep, show (0x3f#6 : BitVec 6).signExtend 64 = (-1#64 : BitVec 64) from by decide, BitVec.sub_eq_add_neg]
private theorem cpuStep_i24 (s : CPU) :
    cpuStep s i24 = { s with pc := if s.reg 11#5 ≠ 0#64 then s.pc - 14#64 else (cpuAdvance s 2).pc } := by
  simp only [cpuStep, show cregReg (.Cregidx 3#3) = 11#5 from rfl, show ((0xf9#8 : BitVec 8) +++ 0#1).signExtend 64 = (-14#64 : BitVec 64) from by decide, BitVec.sub_eq_add_neg]
private theorem cpuStep_i26 (s : CPU) :
    cpuStep s i26 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 2#5) := by
  simp only [cpuStep]
private theorem cpuStep_i28 (s : CPU) :
    cpuStep s i28 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 12#5) := by
  simp only [cpuStep]
private theorem cpuStep_i2a (s : CPU) :
    cpuStep s i2a = cpuPut (cpuAdvance s 4) 1#5 s.pc := by
  simp only [cpuStep, show ((0x00000#20 : BitVec 20) +++ 0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
private theorem cpuStep_i2e (s : CPU) :
    cpuStep s i2e = cpuPut { s with pc := (s.reg 1#5 + 22#64) &&& (~~~1#64) } 1#5 (cpuAdvance s 4).pc := by
  simp only [cpuStep, show (0x016#12 : BitVec 12).signExtend 64 = 22#64 from by decide]
private theorem cpuStep_i32 (s : CPU) :
    cpuStep s i32 = cpuPut (cpuAdvance s 2) 10#5 0#64 := by
  simp only [cpuStep, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide]
private theorem cpuStep_i34 (s : CPU) :
    cpuStep s i34 = cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 128#64)) := by
  simp only [cpuStep, show ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 from by decide]
private theorem cpuStep_i36 (s : CPU) :
    cpuStep s i36 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + 144#64) := by
  simp only [cpuStep, show ((0x09#6 : BitVec 6) +++ 0#4).signExtend 64 = 144#64 from by decide]
private theorem cpuStep_i38 (s : CPU) :
    cpuStep s i38 = { s with pc := s.reg 1#5 } := by
  simp only [cpuStep]

private theorem cpuPut_reg_eq (s : CPU) (d : Reg) (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  simp [cpuPut, writeRegCpu, CPU.reg, hd]

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (hne : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · by_cases hd0 : d = 0#5 <;> simp [cpuPut, writeRegCpu, CPU.reg, hr0, hne, hd0]

private theorem stack_sub_toNat (sp0 : Addr) (k : Nat) (hk : k ≤ sp0.toNat) :
    (sp0 - BitVec.ofNat 64 k).toNat = sp0.toNat - k := by
  have hlt := sp0.isLt
  have hklt : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  have hle : BitVec.ofNat 64 k ≤ sp0 := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, hklt]; exact hk
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem stack_sub_add_toNat (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    (sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off).toNat = sp0.toNat - k + off := by
  have hlt := sp0.isLt
  rw [BitVec.toNat_add, stack_sub_toNat sp0 k hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem addr_add_nat_eq (a k : Nat) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  unfold addr; rw [bv_ofNat_add]

private theorem read64Mem_store64Mem_same (mem : Lantern.Reference.Memory) (a : Nat)
    (v : BitVec 64) (hfit : Fits a 8) :
    read64Mem (store64Mem mem (addr a) v) (addr a) = v := by
  rw [read64Mem_eq_ofNat_u64At _ a hfit, u64At_store64Mem mem a v hfit, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem addr_sub_add_eq (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off = addr (sp0.toNat - k + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [stack_sub_add_toNat sp0 k off hk hoff]
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]

private theorem read64Mem_store64Mem_disjoint (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (k1 k2 : Nat) (hlo : 144 ≤ sp0.toNat) (hk1 : k1 + 8 ≤ 144) (hk2 : k2 + 8 ≤ 144)
    (hdisj : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) (v : BitVec 64) :
    read64Mem (store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k1) v) (sp0 - 144#64 + BitVec.ofNat 64 k2) =
      read64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k2) := by
  have ha1 : sp0 - 144#64 + BitVec.ofNat 64 k1 = addr (sp0.toNat - 144 + k1) :=
    addr_sub_add_eq sp0 144 k1 hlo (by omega)
  have hb (j : Nat) (hj : j < 8) :
      store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k1) v
        (sp0 - 144#64 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) =
      mem (sp0 - 144#64 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) := by
    rw [ha1]
    apply store64Mem_outside
    · have := sp0.isLt; unfold Fits; omega
    · intro hw
      rcases hw with ⟨h1, h2⟩
      rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl, BitVec.add_assoc, bv_ofNat_add,
          stack_sub_add_toNat _ 144 (k2 + j) hlo (by omega)] at h1 h2
      omega
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

private theorem writeMem1_outside (mem : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8)
    (p : Addr) (hne : p ≠ a) : writeMem1 mem a v p = mem p := by
  simp [writeMem1, hne]

private theorem writeMem1_same (mem : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) :
    writeMem1 mem a v a = v := by
  simp [writeMem1]

private theorem read64Mem_writeMem1_disjoint (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (kSlot kByte : Nat) (hlo : 144 ≤ sp0.toNat) (hkSlot : kSlot + 8 ≤ 144) (hkByte : kByte < 144)
    (hdisj : kByte < kSlot ∨ kSlot + 8 ≤ kByte) (v : BitVec 8) :
    read64Mem (writeMem1 mem (sp0 - 144#64 + BitVec.ofNat 64 kByte) v)
      (sp0 - 144#64 + BitVec.ofNat 64 kSlot) =
    read64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 kSlot) := by
  have hb (j : Nat) (hj : j < 8) :
      writeMem1 mem (sp0 - 144#64 + BitVec.ofNat 64 kByte) v
        (sp0 - 144#64 + BitVec.ofNat 64 kSlot + BitVec.ofNat 64 j) =
      mem (sp0 - 144#64 + BitVec.ofNat 64 kSlot + BitVec.ofNat 64 j) := by
    apply writeMem1_outside
    intro heq
    have ht := congrArg BitVec.toNat heq
    rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl,
        BitVec.add_assoc, bv_ofNat_add,
        stack_sub_add_toNat _ 144 (kSlot + j) hlo (by omega),
        stack_sub_add_toNat _ 144 kByte hlo (by omega)] at ht
    omega
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

private theorem runEnv_stackRAM {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    0x80000000 + 624 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
  have hsb : spec.stackBound .riscv64 m a = 624 := rfl
  simpa [hsb] using hr.hadm.stackRAM

private theorem runEnv_stack144_win {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) (off size : Nat)
    (h1 : off + size ≤ 144) (hpos : 0 < size) :
    RAMWindow (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 off) size := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hto : (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 off).toNat =
      (e.cpu.reg 2#5).toNat - 144 + off :=
    stack_sub_add_toNat _ 144 off (by omega) (by omega)
  refine ⟨by omega, by omega⟩

private theorem runEnv_stack_aligned {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) (off : Nat)
    (hoff : off ≤ 144) (hoff8 : off % 8 = 0) :
    (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hsp16 := hr.hadm.spAligned
  change (e.cpu.reg 2#5).toNat % 16 = 0 at hsp16
  rw [stack_sub_add_toNat _ 144 off (by omega) hoff]
  omega

private theorem read64Mem_store64Mem_disjoint_k0 (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (k1 : Nat) (hlo : 144 ≤ sp0.toNat) (hk1 : k1 + 8 ≤ 144) (hdisj : 8 ≤ k1) (v : BitVec 64) :
    read64Mem (store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k1) v) (sp0 - 144#64) =
      read64Mem mem (sp0 - 144#64) := by
  have hadd0 : sp0 - 144#64 = sp0 - 144#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  conv_lhs => arg 2; rw [hadd0]
  rw [read64Mem_store64Mem_disjoint mem sp0 k1 0 hlo hk1 (by omega) (by omega) v, ← hadd0]

private theorem read64Mem_writeMem1_disjoint_k0 (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (kByte : Nat) (hlo : 144 ≤ sp0.toNat) (hkByte : kByte < 144) (hdisj : 8 ≤ kByte) (v : BitVec 8) :
    read64Mem (writeMem1 mem (sp0 - 144#64 + BitVec.ofNat 64 kByte) v) (sp0 - 144#64) =
      read64Mem mem (sp0 - 144#64) := by
  have hadd0 : sp0 - 144#64 = sp0 - 144#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  conv_lhs => arg 2; rw [hadd0]
  rw [read64Mem_writeMem1_disjoint mem sp0 0 kByte hlo (by omega) hkByte (by omega) v, ← hadd0]

private theorem store64Mem_outside_nat (mem : Lantern.Reference.Memory) (sp0 : Addr) (k : Nat)
    (hlo : 144 ≤ sp0.toNat) (hk : k + 8 ≤ 144) (v : BitVec 64)
    (p : Addr) (hp : ∀ j : Nat, j < 8 → sp0 - 144#64 + BitVec.ofNat 64 (k + j) ≠ p) :
    store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k) v p = mem p := by
  rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl, addr_sub_add_eq sp0 144 k hlo (by omega)]
  apply store64Mem_outside
  · have := sp0.isLt; unfold Fits; omega
  · intro hw
    rcases hw with ⟨h1, h2⟩
    have hj : p.toNat - (sp0.toNat - 144 + k) < 8 := by omega
    apply hp (p.toNat - (sp0.toNat - 144 + k)) hj
    apply BitVec.eq_of_toNat_eq
    rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl,
        stack_sub_add_toNat _ 144 (k + (p.toNat - (sp0.toNat - 144 + k))) hlo (by omega)]
    omega

private theorem codeLoaded_write64_pres {base : Addr} {sp0 : Addr} {mem : Lantern.Reference.Memory}
    (hload : CodeLoaded base mem) (hlo : 624 ≤ sp0.toNat)
    (hstkApart : ∀ p, ((sp0.toNat - 624 ≤ p.toNat ∧ p.toNat < sp0.toNat)) → ¬Within base.toNat textSize p)
    (hplaced : RAMWindow base textSize) (k : Nat) (hk : k + 8 ≤ 144) (v : BitVec 64) :
    CodeLoaded base (store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k) v) := by
  intro i hi
  rw [store64Mem_outside_nat mem sp0 k (by omega) hk v]
  · exact hload i hi
  · intro j hj heq
    have hno := hplaced.noWrap
    have hts : textSize = 1408 := rfl
    have hmem_to : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply hstkApart (base + BitVec.ofNat 64 i) _ (by unfold Within; rw [hmem_to]; omega)
    rw [← heq, stack_sub_add_toNat _ 144 (k + j) (by omega) (by omega)]
    omega

private theorem codeLoaded_writeByte_pres {base : Addr} {sp0 : Addr} {mem : Lantern.Reference.Memory}
    (hload : CodeLoaded base mem) (hlo : 624 ≤ sp0.toNat)
    (hstkApart : ∀ p, (sp0.toNat - 624 ≤ p.toNat ∧ p.toNat < sp0.toNat) → ¬Within base.toNat textSize p)
    (hplaced : RAMWindow base textSize) (k : Nat) (hk : k < 144) (v : BitVec 8) :
    CodeLoaded base (writeMem1 mem (sp0 - 144#64 + BitVec.ofNat 64 k) v) := by
  intro i hi
  rw [writeMem1_outside]
  · exact hload i hi
  · intro heq
    have hno := hplaced.noWrap
    have hts : textSize = 1408 := rfl
    have hmem_to : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply hstkApart (base + BitVec.ofNat 64 i) _ (by unfold Within; rw [hmem_to]; omega)
    rw [heq, stack_sub_add_toNat _ 144 k (by omega) (by omega)]
    omega

private theorem run_prologue {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ m9 s9, StateAgrees ramWindowPred m9 s9 ∧ ScalarBoard m9 ∧
      ProloguePost e m a s9 ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 64#64) m9 s9 mf sf evsTail →
        SailWalk e.base (e.base + 64#64) e.sail e.cpu mf sf (prologueEvents e.base (e.cpu.reg 2#5) ++ evsTail)) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have he := hr.hentry
  have hboard0 : ScalarBoard e.sail := by rw [← hf.2.2.2.2.1]; exact ha.board
  have hview0 : StateAgrees ramWindowPred e.sail e.cpu := by rw [← hf.2.2.2.2.2.1]; exact ha.view
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hload0 : CodeLoaded e.base e.cpu.mem := by rw [← hf.2.2.2.2.2.2.2.1]; exact ha.imageRead
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hpc0 : e.cpu.pc = e.base + 0#64 := by
    have hp := ha.pc; rw [hf.1] at hp; simpa using hp
  have ha0_0 : e.cpu.reg 10#5 = addr a.bytes := by
    have hlen : 0 < (argsList a).length := by simp [argsList]
    simpa [argsList] using ha.argRegs 0 hlen
  have ha1_0 : e.cpu.reg 11#5 = BitVec.ofNat 64 a.n := by
    have hlen : 1 < (argsList a).length := by simp [argsList]
    simpa [argsList] using ha.argRegs 1 hlen
  have ha2_0 : e.cpu.reg 12#5 = addr a.digest := by
    have hlen : 2 < (argsList a).length := by simp [argsList]
    simpa [argsList] using ha.argRegs 2 hlen
  have hstkRam := runEnv_stackRAM hr
  have hbd : e.bound = 624 := ha.stackBound
  have hstkApart : ∀ p, (e.cpu.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat →
      ¬Within e.base.toNat textSize p := by
    intro p hp hw
    apply (ha.stackApart p (by unfold stack; rw [hbd]; exact hp)).1
    unfold image; rw [hf.2.1]; exact hw
  have hne64 : e.base + 64#64 ≠ e.base + 0#64 := by
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    intro heq; have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hne_off (off : Nat) (hoff : off < 64) : e.base + BitVec.ofNat 64 off ≠ e.base + 64#64 := by
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    intro heq; have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  -- Step 1: i00 @ 0x00
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_i00 hboard0 hview0 hplaced hbase8 hload0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 2#64 := by rw [hs1_eq, cpuStep_i00]; simp [cpuPut, cpuAdvance, hpc0]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 - 144#64 := by rw [hs1_eq, cpuStep_i00, cpuPut_reg_eq _ 2#5 (by decide)]
  have hs1_reg {r : Reg} (hr2 : r ≠ 2#5) : s1.reg r = e.cpu.reg r := by rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i00]; rfl
  have hs1_load : CodeLoaded e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hev1 : mkEvent e.cpu i00 = { pc := e.base + 0#64, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hpc0]
  -- Step 2: i02 @ 0x02 (sd ra, 128(sp))
  have hwin128 : RAMWindow (s1.reg 2#5 + 128#64) 8 := by rw [hs1_sp]; exact runEnv_stack144_win hr 128 8 (by omega) (by omega)
  have hal128 : (s1.reg 2#5 + 128#64).toNat % 8 = 0 := by rw [hs1_sp]; exact runEnv_stack_aligned hr 128 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_i02 hb1 hag1 hplaced hbase8 hs1_load hs1_pc hwin128 hal128
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 4#64 := by rw [hs2_eq, cpuStep_i02]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i02]; rfl
  have hs2_mem : s2.mem = store64Mem s1.mem (e.cpu.reg 2#5 - 144#64 + 128#64) (e.cpu.reg 1#5) := by
    rw [hs2_eq, cpuStep_i02, hs1_sp, hs1_reg (by decide)]
  have hs2_load : CodeLoaded e.base s2.mem := by
    rw [hs2_mem, hs1_mem]
    exact codeLoaded_write64_pres hload0 (by omega) hstkApart hplaced 128 (by omega) _
  have hev2 : mkEvent s1 i02 = { pc := e.base + 2#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64 + 128#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs1_pc, hs1_sp]
  -- Step 3: i04 @ 0x04 (addi t0, a1, 24)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_i04 hb2 hag2 hplaced hbase8 hs2_load hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i04 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 8#64 := by rw [hs3_eq, cpuStep_i04]; simp [cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (a.n + 24) := by
    rw [hs3_eq, cpuStep_i04, cpuPut_reg_eq _ 5#5 (by decide), hs2_reg, hs1_reg (by decide), ha1_0,
      show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
  have hs3_reg {r : Reg} (hr5 : r ≠ 5#5) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_i04, cpuPut_reg_ne _ 5#5 r hr5]; rfl
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq, cpuStep_i04]; rfl
  have hs3_load : CodeLoaded e.base s3.mem := by rw [hs3_mem]; exact hs2_load
  have hev3 : mkEvent s2 i04 = { pc := e.base + 4#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs2_pc, hs2_reg, hs1_sp]
  -- Step 4: i08 @ 0x08 (sd t0, 0(sp))
  have hwin0 : RAMWindow (s3.reg 2#5) 8 := by
    rw [hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
    simpa only [BitVec.add_zero] using runEnv_stack144_win hr 0 8 (by omega) (by omega)
  have hal0 : (s3.reg 2#5).toNat % 8 = 0 := by
    rw [hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
    simpa only [BitVec.add_zero] using runEnv_stack_aligned hr 0 (by omega) (by decide)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_i08 hb3 hag3 hplaced hbase8 hs3_load hs3_pc hwin0 hal0
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i08 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 10#64 := by rw [hs4_eq, cpuStep_i08]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_i08]; rfl
  have hs4_mem : s4.mem = store64Mem s3.mem (e.cpu.reg 2#5 - 144#64) (BitVec.ofNat 64 (a.n + 24)) := by
    rw [hs4_eq, cpuStep_i08, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp, hs3_t0]
  have hs4_load : CodeLoaded e.base s4.mem := by
    rw [hs4_mem]
    simpa only [BitVec.add_zero] using codeLoaded_write64_pres hs3_load (by omega) hstkApart hplaced 0 (by omega) _
  have hev4 : mkEvent s3 i08 = { pc := e.base + 8#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs3_pc, hs3_reg, hs2_reg, hs1_sp]
  -- Step 5: i0a @ 0x0a (li t0, 24)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_i0a hb4 hag4 hplaced hbase8 hs4_load hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i0a := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 12#64 := by rw [hs5_eq, cpuStep_i0a]; simp [cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_t0 : s5.reg 5#5 = 24#64 := by rw [hs5_eq, cpuStep_i0a, cpuPut_reg_eq _ 5#5 (by decide)]
  have hs5_reg {r : Reg} (hr5 : r ≠ 5#5) : s5.reg r = s4.reg r := by rw [hs5_eq, cpuStep_i0a, cpuPut_reg_ne _ 5#5 r hr5]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_i0a]; rfl
  have hs5_load : CodeLoaded e.base s5.mem := by rw [hs5_mem]; exact hs4_load
  have hev5 : mkEvent s4 i0a = { pc := e.base + 10#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  -- Step 6: i0c @ 0x0c (sd t0, 8(sp))
  have hwin8 : RAMWindow (s5.reg 2#5 + 8#64) 8 := by
    rw [hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
    exact runEnv_stack144_win hr 8 8 (by omega) (by omega)
  have hal8 : (s5.reg 2#5 + 8#64).toNat % 8 = 0 := by
    rw [hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
    exact runEnv_stack_aligned hr 8 (by omega) (by decide)
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_i0c hb5 hag5 hplaced hbase8 hs5_load hs5_pc hwin8 hal8
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i0c := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + 14#64 := by rw [hs6_eq, cpuStep_i0c]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
  have hs6_reg (r : Reg) : s6.reg r = s5.reg r := by rw [hs6_eq, cpuStep_i0c]; rfl
  have hs6_mem : s6.mem = store64Mem s5.mem (e.cpu.reg 2#5 - 144#64 + 8#64) 24#64 := by
    rw [hs6_eq, cpuStep_i0c, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp, hs5_t0]
  have hs6_load : CodeLoaded e.base s6.mem := by
    rw [hs6_mem]
    exact codeLoaded_write64_pres hs5_load (by omega) hstkApart hplaced 8 (by omega) _
  have hev6 : mkEvent s5 i0c = { pc := e.base + 12#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64 + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  -- Step 7: i0e @ 0x0e (sd a1, 16(sp))
  have hwin16 : RAMWindow (s6.reg 2#5 + 16#64) 8 := by
    rw [hs6_reg, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
    exact runEnv_stack144_win hr 16 8 (by omega) (by omega)
  have hal16 : (s6.reg 2#5 + 16#64).toNat % 8 = 0 := by
    rw [hs6_reg, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
    exact runEnv_stack_aligned hr 16 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_i0e hb6 hag6 hplaced hbase8 hs6_load hs6_pc hwin16 hal16
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i0e := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + 16#64 := by rw [hs7_eq, cpuStep_i0e]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_i0e]; rfl
  have hs7_a1 : s7.reg 11#5 = BitVec.ofNat 64 a.n := by
    rw [hs7_reg, hs6_reg, hs5_reg (by decide), hs4_reg, hs3_reg (by decide : (11#5 : Reg) ≠ 5#5), hs2_reg, hs1_reg (by decide : (11#5 : Reg) ≠ 2#5), ha1_0]
  have hs7_mem : s7.mem = store64Mem s6.mem (e.cpu.reg 2#5 - 144#64 + 16#64) (BitVec.ofNat 64 a.n) := by
    rw [hs7_eq, cpuStep_i0e, hs6_reg, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp,
      hs6_reg, hs5_reg (by decide), hs4_reg, hs3_reg (by decide : (11#5 : Reg) ≠ 5#5), hs2_reg, hs1_reg (by decide : (11#5 : Reg) ≠ 2#5), ha1_0]
  have hs7_load : CodeLoaded e.base s7.mem := by
    rw [hs7_mem]
    exact codeLoaded_write64_pres hs6_load (by omega) hstkApart hplaced 16 (by omega) _
  have hev7 : mkEvent s6 i0e = { pc := e.base + 14#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64 + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs6_pc, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  -- Step 8: i10 @ 0x10 (addi t1, sp, 24)
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_i10 hb7 hag7 hplaced hbase8 hs7_load hs7_pc
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i10 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.base + 20#64 := by rw [hs8_eq, cpuStep_i10]; simp [cpuPut, cpuAdvance, hs7_pc, BitVec.add_assoc]
  have hs8_t1 : s8.reg 6#5 = e.cpu.reg 2#5 - 144#64 + 24#64 := by
    rw [hs8_eq, cpuStep_i10, cpuPut_reg_eq _ 6#5 (by decide),
      hs7_reg, hs6_reg, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
  have hs8_reg {r : Reg} (hr6 : r ≠ 6#5) : s8.reg r = s7.reg r := by rw [hs8_eq, cpuStep_i10, cpuPut_reg_ne _ 6#5 r hr6]; rfl
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq, cpuStep_i10]; rfl
  have hs8_load : CodeLoaded e.base s8.mem := by rw [hs8_mem]; exact hs7_load
  have hev8 : mkEvent s7 i10 = { pc := e.base + 16#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs7_pc, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  -- Step 9: i14 @ 0x14 (c.beqz a1, +18)
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_i14 hb8 hag8 hplaced hbase8 hs8_load hs8_pc
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 i14 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs8_a1 : s8.reg 11#5 = BitVec.ofNat 64 a.n := by rw [hs8_reg (by decide)]; exact hs7_a1
  have ha_eq0 : (BitVec.ofNat 64 a.n = 0#64) ↔ a.n = 0 := by
    have hn : a.n ≤ 96 := he.2.1
    constructor
    · intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    · intro h0; rw [h0]
  have hs9_pc : s9.pc = e.base + (if a.n = 0 then 38#64 else 22#64) := by
    rw [hs9_eq, cpuStep_i14, hs8_a1]
    by_cases h0 : a.n = 0
    · have ht : BitVec.ofNat 64 a.n = 0#64 := ha_eq0.mpr h0
      simp [h0, hs8_pc, BitVec.add_assoc]
    · have hf' : BitVec.ofNat 64 a.n ≠ 0#64 := mt ha_eq0.mp h0
      simp [h0, hf', cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_reg (r : Reg) : s9.reg r = s8.reg r := by rw [hs9_eq, cpuStep_i14]; rfl
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq, cpuStep_i14]
  have hev9 : mkEvent s8 i14 = { pc := e.base + 20#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs8_pc, hs8_reg, hs7_reg, hs6_reg,
      hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
  have hmem_pres (p : Addr) (hns : ¬stack e p) : s9.mem p = m p := by
    have hns' : ¬((e.cpu.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat) := by
      intro hp; apply hns; unfold stack; rw [hbd]; exact hp
    have hout (k : Nat) (hk : k + 8 ≤ 144) (v : BitVec 64) (mem : Lantern.Reference.Memory) :
        store64Mem mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 k) v p = mem p := by
      apply store64Mem_outside_nat mem _ k (by omega) hk v p
      intro j hj heq; apply hns'
      rw [← heq, stack_sub_add_toNat _ 144 (k + j) (by omega) (by omega)]; omega
    rw [hs9_mem, hs8_mem, hs7_mem, hout 16 (by omega), hs6_mem, hout 8 (by omega),
        hs5_mem, hs4_mem, show e.cpu.reg 2#5 - 144#64 = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 0 from by simp,
        hout 0 (by omega), hs3_mem, hs2_mem, hout 128 (by omega), hs1_mem]
    exact ha.memory p
  have hadd0 : e.cpu.reg 2#5 - 144#64 = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have hslot_ra : read64Mem s9.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5 := by
    have hfit128 : Fits (e.cpu.reg 2#5 - 144#64 + 128#64).toNat 8 := by
      rw [stack_sub_add_toNat _ 144 128 (by omega) (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    rw [hs9_mem, hs8_mem, hs7_mem,
      read64Mem_store64Mem_disjoint _ (e.cpu.reg 2#5) 16 128 (by omega) (by omega) (by omega) (by omega),
      hs6_mem, read64Mem_store64Mem_disjoint _ (e.cpu.reg 2#5) 8 128 (by omega) (by omega) (by omega) (by omega),
      hs5_mem, hs4_mem]
    conv_lhs => arg 1; arg 2; rw [hadd0]
    rw [read64Mem_store64Mem_disjoint _ (e.cpu.reg 2#5) 0 128 (by omega) (by omega) (by omega) (by omega),
      hs3_mem, hs2_mem]
    rw [show e.cpu.reg 2#5 - 144#64 + 128#64 = addr ((e.cpu.reg 2#5 - 144#64 + 128#64).toNat) from by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5 - 144#64 + 128#64).isLt; exact this)]]
    exact read64Mem_store64Mem_same _ _ (e.cpu.reg 1#5) hfit128
  have hslot_sz : read64Mem s9.mem (e.cpu.reg 2#5 - 144#64) = BitVec.ofNat 64 (a.n + 24) := by
    have hfit0 : Fits (e.cpu.reg 2#5 - 144#64).toNat 8 := by
      rw [stack_sub_toNat _ 144 (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    rw [hs9_mem, hs8_mem, hs7_mem,
      read64Mem_store64Mem_disjoint_k0 _ (e.cpu.reg 2#5) 16 (by omega) (by omega) (by omega),
      hs6_mem, read64Mem_store64Mem_disjoint_k0 _ (e.cpu.reg 2#5) 8 (by omega) (by omega) (by omega),
      hs5_mem, hs4_mem]
    rw [show e.cpu.reg 2#5 - 144#64 = addr ((e.cpu.reg 2#5 - 144#64).toNat) from by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact (e.cpu.reg 2#5 - 144#64).isLt)]]
    exact read64Mem_store64Mem_same s3.mem (e.cpu.reg 2#5 - 144#64).toNat (BitVec.ofNat 64 (a.n + 24)) hfit0
  have hslot_off : read64Mem s9.mem (e.cpu.reg 2#5 - 144#64 + 8#64) = 24#64 := by
    have hfit8 : Fits (e.cpu.reg 2#5 - 144#64 + 8#64).toNat 8 := by
      rw [stack_sub_add_toNat _ 144 8 (by omega) (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    rw [hs9_mem, hs8_mem, hs7_mem,
      read64Mem_store64Mem_disjoint _ (e.cpu.reg 2#5) 16 8 (by omega) (by omega) (by omega) (by omega),
      hs6_mem]
    rw [show e.cpu.reg 2#5 - 144#64 + 8#64 = addr ((e.cpu.reg 2#5 - 144#64 + 8#64).toNat) from by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact (e.cpu.reg 2#5 - 144#64 + 8#64).isLt)]]
    exact read64Mem_store64Mem_same s5.mem _ 24#64 hfit8
  have hslot_cnt : read64Mem s9.mem (e.cpu.reg 2#5 - 144#64 + 16#64) = BitVec.ofNat 64 a.n := by
    have hfit16 : Fits (e.cpu.reg 2#5 - 144#64 + 16#64).toNat 8 := by
      rw [stack_sub_add_toNat _ 144 16 (by omega) (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    rw [hs9_mem, hs8_mem, hs7_mem]
    rw [show e.cpu.reg 2#5 - 144#64 + 16#64 = addr ((e.cpu.reg 2#5 - 144#64 + 16#64).toNat) from by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact (e.cpu.reg 2#5 - 144#64 + 16#64).isLt)]]
    exact read64Mem_store64Mem_same s6.mem _ (BitVec.ofNat 64 a.n) hfit16
  have hpres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hs9_reg, hs8_reg (by decide : (2#5 : Reg) ≠ 6#5), hs7_reg, hs6_reg,
        hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hs2_reg, hs1_sp]
    all_goals
      (simp (discharger := decide) [hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg,
         hs4_reg, hs3_reg, hs2_reg, hs1_reg])
  have hpost : ProloguePost e m a s9 :=
    { pc := hs9_pc
      ra := by rw [hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg, hs5_reg (by decide),
        hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg (by decide)]
      sp := by rw [hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg, hs5_reg (by decide),
        hs4_reg, hs3_reg (by decide), hs2_reg, hs1_sp]
      a0 := by rw [hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg, hs5_reg (by decide),
        hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg (by decide), ha0_0]
      a1 := hs9_reg 11#5 ▸ hs8_a1
      a2 := by rw [hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg, hs5_reg (by decide),
        hs4_reg, hs3_reg (by decide), hs2_reg, hs1_reg (by decide), ha2_0]
      t1 := by rw [hs9_reg, hs8_t1]
      pres := hpres
      loaded := by rw [hs9_mem]; exact hs8_load
      outside := hmem_pres
      slotRa := hslot_ra
      slotSize := hslot_sz
      slotOff := hslot_off
      slotCnt := hslot_cnt }
  refine ⟨m9, s9, hag9, hb9, hpost, fun mf sf evsTail htail => ?_⟩
  have w8 := SailWalk.step' (by rw [hs8_pc]; exact hne_off 20 (by omega)) hs9 (by decide) hs9_eq hag9 htail
  have w7 := SailWalk.step' (by rw [hs7_pc]; exact hne_off 16 (by omega)) hs8 (by decide) hs8_eq hag8 w8
  have w6 := SailWalk.step' (by rw [hs6_pc]; exact hne_off 14 (by omega)) hs7 (by decide) hs7_eq hag7 w7
  have w5 := SailWalk.step' (by rw [hs5_pc]; exact hne_off 12 (by omega)) hs6 (by decide) hs6_eq hag6 w6
  have w4 := SailWalk.step' (by rw [hs4_pc]; exact hne_off 10 (by omega)) hs5 (by decide) hs5_eq hag5 w5
  have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne_off 8 (by omega)) hs4 (by decide) hs4_eq hag4 w4
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne_off 4 (by omega)) hs3 (by decide) hs3_eq hag3 w3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne_off 2 (by omega)) hs2 (by decide) hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hpc0]; exact hne64.symm) hs1 (by decide) hs1_eq hag1 w1
  simpa only [prologueEvents, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, List.cons_append, List.nil_append] using w0

/-! ### Copy Loop (`0x16..0x24`, `k` remaining iterations) -/

private theorem copy_loop_one {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ a.n)
    {mc : SailMachine} {sc : CPU}
    (hb : ScalarBoard mc) (hag : StateAgrees ramWindowPred mc sc)
    (inv : LoopInv e m a k sc) :
    ∃ mc' sc', ScalarBoard mc' ∧ StateAgrees ramWindowPred mc' sc' ∧
      sc'.pc = e.base + (if k - 1 = 0 then 38#64 else 22#64) ∧
      (1 < k → LoopInv e m a (k - 1) sc') ∧
      (k - 1 = 0 → LoopPost e m a sc') ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 64#64) mc' sc' mf sf evsTail →
        SailWalk e.base (e.base + 64#64) mc sc mf sf (loopIterEvents e.base (e.cpu.reg 2#5) a (a.n - k) ++ evsTail)) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have he := hr.hentry
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hn96 : a.n ≤ 96 := he.2.1
  have hstkRam := runEnv_stackRAM hr
  have hbd : e.bound = 624 := ha.stackBound
  have hstkApart : ∀ p, (e.cpu.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat →
      ¬Within e.base.toNat textSize p := by
    intro p hp hw
    apply (ha.stackApart p (by unfold stack; rw [hbd]; exact hp)).1
    unfold image; rw [hf.2.1]; exact hw
  have hne_off (off : Nat) (hoff : off < 64) : e.base + BitVec.ofNat 64 off ≠ e.base + 64#64 := by
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    intro heq; have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hidx_lt : a.n - k < a.n := by omega
  have hwin_src : RAMWindow (sc.reg 10#5) 1 := by
    rw [inv.a0]
    have hlt64 : a.bytes + (a.n - k) < 2 ^ 64 := by have hfit := he.2.2.1; unfold Fits at hfit; omega
    have hrd : e.canRead (addr (a.bytes + (a.n - k))) 1 = true :=
      ha.readPerm _ (by simp only [spec, readable, Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
    rw [hf.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at hrd
    exact hrd
  -- 1. i16 @ 0x16 (lbu t2, 0(a0))
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_i16 hb hag hplaced hbase8 inv.loaded inv.pc hwin_src
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep sc i16 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 26#64 := by rw [hs1_eq, cpuStep_i16]; simp [cpuPut, cpuAdvance, inv.pc, BitVec.add_assoc]
  have hs1_t2 : s1.reg 7#5 = (sc.mem (addr (a.bytes + (a.n - k)))).zeroExtend 64 := by
    rw [hs1_eq, cpuStep_i16, cpuPut_reg_eq _ 7#5 (by decide), inv.a0]
  have hs1_reg {r : Reg} (hr7 : r ≠ 7#5) : s1.reg r = sc.reg r := by rw [hs1_eq, cpuStep_i16, cpuPut_reg_ne _ 7#5 r hr7]; rfl
  have hs1_mem : s1.mem = sc.mem := by rw [hs1_eq, cpuStep_i16]; rfl
  have hs1_load : CodeLoaded e.base s1.mem := by rw [hs1_mem]; exact inv.loaded
  have hev1 : mkEvent sc i16 = { pc := e.base + 22#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨false, addr (a.bytes + (a.n - k)), 1⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, inv.pc, inv.sp, inv.a0]
  -- 2. i1a @ 0x1a (c.addi a0, 1)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_i1a hb1 hag1 hplaced hbase8 hs1_load hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i1a := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 28#64 := by rw [hs2_eq, cpuStep_i1a]; simp [cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_a0 : s2.reg 10#5 = addr (a.bytes + (a.n - k + 1)) := by
    rw [hs2_eq, cpuStep_i1a, cpuPut_reg_eq _ 10#5 (by decide), hs1_reg (by decide), inv.a0, addr_add_nat_eq, Nat.add_assoc]
  have hs2_reg {r : Reg} (hr10 : r ≠ 10#5) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i1a, cpuPut_reg_ne _ 10#5 r hr10]; rfl
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, cpuStep_i1a]; rfl
  have hs2_load : CodeLoaded e.base s2.mem := by rw [hs2_mem]; exact hs1_load
  have hev2 : mkEvent s1 i1a = { pc := e.base + 26#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs1_pc, hs1_reg, inv.sp]
  -- 3. i1c @ 0x1c (sb t2, 0(t1))
  have hwin_dst : RAMWindow (s2.reg 6#5) 1 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), inv.t1]
    exact runEnv_stack144_win hr (24 + (a.n - k)) 1 (by omega) (by omega)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_i1c hb2 hag2 hplaced hbase8 hs2_load hs2_pc hwin_dst
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i1c := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 32#64 := by rw [hs3_eq, cpuStep_i1c]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_i1c]; rfl
  have hsrc_not_stk : ¬stack e (addr (a.bytes + (a.n - k))) := by
    intro hst
    apply (ha.stackApart _ hst).2.1
    unfold spec readable Within
    have hlt64 : a.bytes + (a.n - k) < 2 ^ 64 := by have hfit := he.2.2.1; unfold Fits at hfit; omega
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
  have hval_byte : ((s2.reg 7#5).setWidth 8) = m (addr (a.bytes + (a.n - k))) := by
    rw [hs2_reg (by decide), hs1_t2, inv.outside _ hsrc_not_stk]
    apply BitVec.eq_of_toNat_eq
    simp
  have hs3_mem : s3.mem = writeMem1 sc.mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + (a.n - k)))
      (m (addr (a.bytes + (a.n - k)))) := by
    rw [hs3_eq, cpuStep_i1c, hs2_reg (by decide), hs1_reg (by decide), inv.t1, hval_byte, hs2_mem, hs1_mem]
  have hs3_load : CodeLoaded e.base s3.mem := by
    rw [hs3_mem]
    exact codeLoaded_writeByte_pres inv.loaded (by omega) hstkApart hplaced (24 + (a.n - k)) (by omega) _
  have hev3 : mkEvent s2 i1c = { pc := e.base + 28#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + (a.n - k)), 1⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs2_pc, hs2_reg, hs1_reg, inv.sp, inv.t1]
  -- 4. i20 @ 0x20 (c.addi t1, 1)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_i20 hb3 hag3 hplaced hbase8 hs3_load hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i20 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 34#64 := by rw [hs4_eq, cpuStep_i20]; simp [cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_t1 : s4.reg 6#5 = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + (a.n - k + 1)) := by
    rw [hs4_eq, cpuStep_i20, cpuPut_reg_eq _ 6#5 (by decide), hs3_reg, hs2_reg (by decide), hs1_reg (by decide), inv.t1,
      BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  have hs4_reg {r : Reg} (hr6 : r ≠ 6#5) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_i20, cpuPut_reg_ne _ 6#5 r hr6]; rfl
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq, cpuStep_i20]; rfl
  have hev4 : mkEvent s3 i20 = { pc := e.base + 32#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs3_pc, hs3_reg, hs2_reg, hs1_reg, inv.sp]
  -- 5. i22 @ 0x22 (c.addi a1, -1)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_i22 hb4 hag4 hplaced hbase8 (by rw [hs4_mem]; exact hs3_load) hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i22 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 36#64 := by rw [hs5_eq, cpuStep_i22]; simp [cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_a1 : s5.reg 11#5 = BitVec.ofNat 64 (k - 1) := by
    rw [hs5_eq, cpuStep_i22, cpuPut_reg_eq _ 11#5 (by decide), hs4_reg (by decide), hs3_reg, hs2_reg (by decide), hs1_reg (by decide), inv.a1]
    apply BitVec.eq_of_toNat_eq
    have hle : (1#64 : Addr) ≤ BitVec.ofNat 64 k := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      exact hk1
    simp only [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
  have hs5_reg {r : Reg} (hr11 : r ≠ 11#5) : s5.reg r = s4.reg r := by rw [hs5_eq, cpuStep_i22, cpuPut_reg_ne _ 11#5 r hr11]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_i22]; rfl
  have hev5 : mkEvent s4 i22 = { pc := e.base + 34#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_reg, inv.sp]
  -- 6. i24 @ 0x24 (c.bnez a1, -14)
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_i24 hb5 hag5 hplaced hbase8 (by rw [hs5_mem, hs4_mem]; exact hs3_load) hs5_pc
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i24 := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have ha1_ne0 : (BitVec.ofNat 64 (k - 1) ≠ 0#64) ↔ k - 1 ≠ 0 := by
    constructor
    · intro hne h0; apply hne; rw [h0]
    · intro hne heq; apply hne
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
  have hs6_pc : s6.pc = e.base + (if k - 1 = 0 then 38#64 else 22#64) := by
    rw [hs6_eq, cpuStep_i24, hs5_a1]
    by_cases h0 : k - 1 = 0
    · simp [h0, cpuAdvance, hs5_pc, BitVec.add_assoc]
    · have ht' : BitVec.ofNat 64 (k - 1) ≠ 0#64 := ha1_ne0.mpr h0
      simp [h0, ht', hs5_pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs6_reg (r : Reg) : s6.reg r = s5.reg r := by rw [hs6_eq, cpuStep_i24]; rfl
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_eq, cpuStep_i24, hs5_mem, hs4_mem]
  have hev6 : mkEvent s5 i24 = { pc := e.base + 36#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, inv.sp]
  -- Shared invariant facts on s6
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := inv.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa (discharger := decide) only [hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg] using hinv
  have hs6_out (p : Addr) (hns : ¬stack e p) : s6.mem p = m p := by
    rw [hs6_mem, hs3_mem, writeMem1_outside]
    · exact inv.outside p hns
    · intro heq; apply hns; unfold stack
      have hstk : (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + (a.n - k))).toNat =
          (e.cpu.reg 2#5).toNat - 144 + (24 + (a.n - k)) :=
        stack_sub_add_toNat _ 144 (24 + (a.n - k)) (by omega) (by omega)
      rw [hbd, show (2 : Reg) = 2#5 from rfl, heq, hstk]; omega
  have hs6_slotRa : read64Mem s6.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5 := by
    rw [hs6_mem, hs3_mem, read64Mem_writeMem1_disjoint _ _ 128 (24 + (a.n - k)) (by omega) (by omega) (by omega) (by omega)]
    exact inv.slotRa
  have hs6_slotSz : read64Mem s6.mem (e.cpu.reg 2#5 - 144#64) = BitVec.ofNat 64 (a.n + 24) := by
    rw [hs6_mem, hs3_mem,
      read64Mem_writeMem1_disjoint_k0 _ (e.cpu.reg 2#5) (24 + (a.n - k)) (by omega) (by omega) (by omega)]
    exact inv.slotSize
  have hs6_slotOff : read64Mem s6.mem (e.cpu.reg 2#5 - 144#64 + 8#64) = 24#64 := by
    rw [hs6_mem, hs3_mem, read64Mem_writeMem1_disjoint _ _ 8 (24 + (a.n - k)) (by omega) (by omega) (by omega) (by omega)]
    exact inv.slotOff
  have hs6_slotCnt : read64Mem s6.mem (e.cpu.reg 2#5 - 144#64 + 16#64) = BitVec.ofNat 64 a.n := by
    rw [hs6_mem, hs3_mem, read64Mem_writeMem1_disjoint _ _ 16 (24 + (a.n - k)) (by omega) (by omega) (by omega) (by omega)]
    exact inv.slotCnt
  have hs6_copied (j : Nat) (hj : j < a.n - (k - 1)) :
      s6.mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + j)) = m (addr (a.bytes + j)) := by
    rw [hs6_mem, hs3_mem]
    by_cases hcur : j = a.n - k
    · subst hcur; exact writeMem1_same _ _ _
    · rw [writeMem1_outside]
      · exact inv.copied j (by omega)
      · intro heq; apply hcur
        have ht := congrArg BitVec.toNat heq
        rw [stack_sub_add_toNat _ 144 (24 + j) (by omega) (by omega),
            stack_sub_add_toNat _ 144 (24 + (a.n - k)) (by omega) (by omega)] at ht
        omega
  refine ⟨m6, s6, hb6, hag6, hs6_pc, ?_, ?_, fun mf sf evsTail htail => ?_⟩
  · intro hkgt
    have hsub : a.n - k + 1 = a.n - (k - 1) := by omega
    exact
      { pc := by simp [hs6_pc, show k - 1 ≠ 0 by omega]
        ra := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.ra]
        sp := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.sp]
        a0 := by rw [hs6_reg, hs5_reg (by decide), hs4_reg (by decide), hs3_reg, hs2_a0, hsub]
        a1 := by rw [hs6_reg, hs5_a1]
        a2 := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.a2]
        t1 := by rw [hs6_reg, hs5_reg (by decide), hs4_t1, hsub]
        pres := hs6_pres
        loaded := by rw [hs6_mem]; exact hs3_load
        outside := hs6_out
        slotRa := hs6_slotRa
        slotSize := hs6_slotSz
        slotOff := hs6_slotOff
        slotCnt := hs6_slotCnt
        copied := hs6_copied }
  · intro hk0
    exact
      { pc := by simp [hs6_pc, hk0]
        ra := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.ra]
        sp := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.sp]
        a2 := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.a2]
        pres := hs6_pres
        loaded := by rw [hs6_mem]; exact hs3_load
        outside := hs6_out
        slotRa := hs6_slotRa
        slotSize := hs6_slotSz
        slotOff := hs6_slotOff
        slotCnt := hs6_slotCnt
        copied := fun j hj => hs6_copied j (by omega) }
  · have w5 := SailWalk.step' (by rw [hs5_pc]; exact hne_off 36 (by omega)) hs6 (by decide) hs6_eq hag6 htail
    have w4 := SailWalk.step' (by rw [hs4_pc]; exact hne_off 34 (by omega)) hs5 (by decide) hs5_eq hag5 w5
    have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne_off 32 (by omega)) hs4 (by decide) hs4_eq hag4 w4
    have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne_off 28 (by omega)) hs3 (by decide) hs3_eq hag3 w3
    have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne_off 26 (by omega)) hs2 (by decide) hs2_eq hag2 w2
    have w0 := SailWalk.step' (by rw [inv.pc]; exact hne_off 22 (by omega)) hs1 (by decide) hs1_eq hag1 w1
    simpa only [loopIterEvents, hev1, hev2, hev3, hev4, hev5, hev6, List.cons_append, List.nil_append] using w0

private theorem copy_loop_run {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∀ k : Nat, 1 ≤ k → k ≤ a.n → ∀ mc sc, ScalarBoard mc → StateAgrees ramWindowPred mc sc →
      LoopInv e m a k sc →
      ∃ mc' sc', ScalarBoard mc' ∧ StateAgrees ramWindowPred mc' sc' ∧
        LoopPost e m a sc' ∧
        (∀ mf sf evsTail, SailWalk e.base (e.base + 64#64) mc' sc' mf sf evsTail →
          SailWalk e.base (e.base + 64#64) mc sc mf sf (loopEvents e.base (e.cpu.reg 2#5) a k ++ evsTail)) := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k' ih =>
    intro hk1 hk2 mc sc hb hag inv
    obtain ⟨mc1, sc1, hb1, hag1, _, hinv1, hpost1, hwalk1⟩ := copy_loop_one hr hk1 hk2 hb hag inv
    cases k' with
    | zero =>
      refine ⟨mc1, sc1, hb1, hag1, hpost1 rfl, fun mf sf evsTail htail => ?_⟩
      have hev : loopEvents e.base (e.cpu.reg 2#5) a 1 =
          loopIterEvents e.base (e.cpu.reg 2#5) a (a.n - 1) := by
        simp [loopEvents, List.range_one]
      rw [hev]
      exact hwalk1 mf sf evsTail htail
    | succ m' =>
      obtain ⟨mcEnd, scEnd, hbEnd, hagEnd, hpostEnd, hwalkEnd⟩ :=
        ih (by omega) (by omega) mc1 sc1 hb1 hag1 (hinv1 (by omega))
      refine ⟨mcEnd, scEnd, hbEnd, hagEnd, hpostEnd, fun mf sf evsTail htail => ?_⟩
      have hev : loopEvents e.base (e.cpu.reg 2#5) a (m' + 2) =
          loopIterEvents e.base (e.cpu.reg 2#5) a (a.n - (m' + 2)) ++
            loopEvents e.base (e.cpu.reg 2#5) a (m' + 1) := by
        dsimp only [loopEvents]
        rw [show m' + 2 = 1 + (m' + 1) from by omega, List.range_add, List.flatMap_append]
        simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero]
        have hfl (f g : Nat → List Event) (n : Nat) :
            (∀ t < n, f t = g t) → (List.range n).flatMap f = (List.range n).flatMap g := by
          intro h; induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_append,
              ih (fun t ht => h t (by omega))]
            dsimp only [List.flatMap]
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil, h n (by omega)]
        rw [List.flatMap_map]
        congr 1
        refine hfl _ (fun t => loopIterEvents e.base (e.cpu.reg 2#5) a (a.n - (m' + 1) + t)) (m' + 1) ?_
        intro t ht
        congr 1; omega
      rw [hev, List.append_assoc]
      exact hwalk1 mf sf _ (hwalkEnd mf sf evsTail htail)

private theorem run_to_loopPost {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ mc sc, ScalarBoard mc ∧ StateAgrees ramWindowPred mc sc ∧
      LoopPost e m a sc ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 64#64) mc sc mf sf evsTail →
        SailWalk e.base (e.base + 64#64) e.sail e.cpu mf sf
          (prologueEvents e.base (e.cpu.reg 2#5) ++ loopEvents e.base (e.cpu.reg 2#5) a a.n ++ evsTail)) := by
  obtain ⟨m9, s9, hag9, hb9, hp9, hw9⟩ := run_prologue hr
  by_cases h0 : a.n = 0
  · have hp : LoopPost e m a s9 :=
      { pc := by simpa [h0] using hp9.pc
        ra := hp9.ra
        sp := hp9.sp
        a2 := hp9.a2
        pres := hp9.pres
        loaded := hp9.loaded
        outside := hp9.outside
        slotRa := hp9.slotRa
        slotSize := hp9.slotSize
        slotOff := hp9.slotOff
        slotCnt := hp9.slotCnt
        copied := fun j hj => by omega }
    refine ⟨m9, s9, hb9, hag9, hp, fun mf sf evsTail htail => ?_⟩
    simpa [h0, loopEvents] using hw9 mf sf evsTail htail
  · have hinv : LoopInv e m a a.n s9 :=
      { pc := by simpa [h0] using hp9.pc
        ra := hp9.ra
        sp := hp9.sp
        a0 := by simpa [Nat.sub_self, Nat.add_zero] using hp9.a0
        a1 := hp9.a1
        a2 := hp9.a2
        t1 := by simpa [Nat.sub_self, Nat.add_zero] using hp9.t1
        pres := hp9.pres
        loaded := hp9.loaded
        outside := hp9.outside
        slotRa := hp9.slotRa
        slotSize := hp9.slotSize
        slotOff := hp9.slotOff
        slotCnt := hp9.slotCnt
        copied := fun j hj => by omega }
    obtain ⟨mc, sc, hbc, hagc, hpostc, hwc⟩ := copy_loop_run hr a.n (by omega) (le_refl _) m9 s9 hb9 hag9 hinv
    refine ⟨mc, sc, hbc, hagc, hpostc, fun mf sf evsTail htail => ?_⟩
    rw [List.append_assoc]
    exact hw9 mf sf _ (hwc mf sf evsTail htail)

private theorem run_mid_setup {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mc : SailMachine} {sc : CPU} (hb : ScalarBoard mc) (hag : StateAgrees ramWindowPred mc sc)
    (hp : LoopPost e m a sc) :
    ∃ mc' sc', ScalarBoard mc' ∧ StateAgrees ramWindowPred mc' sc' ∧
      ShaEntryState e m a sc' ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 64#64) mc' sc' mf sf evsTail →
        SailWalk e.base (e.base + 64#64) mc sc mf sf (midSetupEvents e.base (e.cpu.reg 2#5) ++ evsTail)) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hne_off (off : Nat) (hoff : off < 64) : e.base + BitVec.ofNat 64 off ≠ e.base + 64#64 := by
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    intro heq; have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  -- 1. i26 @ 0x26 (c.mv a0, sp)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_i26 hb hag hplaced hbase8 hp.loaded hp.pc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep sc i26 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 40#64 := by rw [hs1_eq, cpuStep_i26]; simp [cpuPut, cpuAdvance, hp.pc, BitVec.add_assoc]
  have hs1_a0 : s1.reg 10#5 = e.cpu.reg 2#5 - 144#64 := by rw [hs1_eq, cpuStep_i26, cpuPut_reg_eq _ 10#5 (by decide), hp.sp]
  have hs1_reg {r : Reg} (hr10 : r ≠ 10#5) : s1.reg r = sc.reg r := by rw [hs1_eq, cpuStep_i26, cpuPut_reg_ne _ 10#5 r hr10]; rfl
  have hs1_mem : s1.mem = sc.mem := by rw [hs1_eq, cpuStep_i26]; rfl
  have hev1 : mkEvent sc i26 = { pc := e.base + 38#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hp.pc, hp.sp]
  -- 2. i28 @ 0x28 (c.mv a1, a2)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_i28 hb1 hag1 hplaced hbase8 (by rw [hs1_mem]; exact hp.loaded) hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i28 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 42#64 := by rw [hs2_eq, cpuStep_i28]; simp [cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_a1 : s2.reg 11#5 = addr a.digest := by
    rw [hs2_eq, cpuStep_i28, cpuPut_reg_eq _ 11#5 (by decide), hs1_reg (by decide), hp.a2]
  have hs2_reg {r : Reg} (hr11 : r ≠ 11#5) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i28, cpuPut_reg_ne _ 11#5 r hr11]; rfl
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, cpuStep_i28]; rfl
  have hev2 : mkEvent s1 i28 = { pc := e.base + 40#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs1_pc, hs1_reg, hp.sp]
  -- 3. i2a @ 0x2a (auipc ra, 0)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_i2a hb2 hag2 hplaced hbase8 (by rw [hs2_mem, hs1_mem]; exact hp.loaded) hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i2a := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 46#64 := by rw [hs3_eq, cpuStep_i2a]; simp [cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_ra : s3.reg 1#5 = e.base + 42#64 := by rw [hs3_eq, cpuStep_i2a, cpuPut_reg_eq _ 1#5 (by decide), hs2_pc]
  have hs3_reg {r : Reg} (hr1 : r ≠ 1#5) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_i2a, cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq, cpuStep_i2a]; rfl
  have hev3 : mkEvent s2 i2a = { pc := e.base + 42#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs2_pc, hs2_reg, hs1_reg, hp.sp]
  -- 4. i2e @ 0x2e (jalr ra, 22(ra))
  have ht2 : (s3.reg 1#5 + (0x016#12 : BitVec 12).signExtend 64).toNat % 2 = 0 := by
    rw [hs3_ra, BitVec.add_assoc, show (42#64 + (0x016#12 : BitVec 12).signExtend 64 : BitVec 64) = 64#64 from rfl]
    exact pc_mod2_at hplaced hbase8 (by decide) (by decide)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_i2e hb3 hag3 hplaced hbase8 (by rw [hs3_mem, hs2_mem, hs1_mem]; exact hp.loaded) hs3_pc ht2
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i2e := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 64#64 := by
    rw [hs4_eq, cpuStep_i2e]
    have hlsb := and_not_one_eq_self (s3.reg 1#5 + 22#64) ht2
    change (((cpuPut { s3 with pc := (s3.reg 1#5 + 22#64) &&& (~~~1#64) } 1#5 (cpuAdvance s3 4).pc).pc)) = _
    rw [cpuPut, hlsb, hs3_ra, BitVec.add_assoc]; rfl
  have hs4_ra : s4.reg 1#5 = e.base + 50#64 := by
    rw [hs4_eq, cpuStep_i2e, cpuPut_reg_eq _ 1#5 (by decide), cpuAdvance, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_reg {r : Reg} (hr1 : r ≠ 1#5) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_i2e, cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hs4_mem : s4.mem = sc.mem := by rw [hs4_eq, cpuStep_i2e, hs3_mem, hs2_mem, hs1_mem]; rfl
  have hev4 : mkEvent s3 i2e = { pc := e.base + 46#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := some (e.base + 64#64) } := by
    have hlsb := and_not_one_eq_self (s3.reg 1#5 + 22#64) ht2
    have hsp4 : s3.reg 2#5 = e.cpu.reg 2#5 - 144#64 := by
      rw [hs3_reg (by decide), hs2_reg (by decide), hs1_reg (by decide), hp.sp]
    have htar4 : ((s3.reg 1#5 + (0x016#12 : BitVec 12).signExtend 64) &&& (~~~1#64)) = e.base + 64#64 := by
      rw [show (0x016#12 : BitVec 12).signExtend 64 = 22#64 from rfl, hlsb, hs3_ra, BitVec.add_assoc]; rfl
    simp only [mkEvent, instrAccesses, hs3_pc, hsp4, htar4]
  have hpres4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := hp.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa (discharger := decide) only [hs4_reg, hs3_reg, hs2_reg, hs1_reg] using hinv
  have hst : ShaEntryState e m a s4 :=
    { pc := hs4_pc
      ra := hs4_ra
      sp := by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg (by decide), hs1_reg (by decide), hp.sp]
      a0 := by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg (by decide), hs1_a0]
      a1 := by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_a1]
      pres := hpres4
      loaded := by rw [hs4_mem]; exact hp.loaded
      outside := fun p hns => by rw [hs4_mem]; exact hp.outside p hns
      slotRa := by rw [hs4_mem]; exact hp.slotRa
      slotSize := by rw [hs4_mem]; exact hp.slotSize
      slotOff := by rw [hs4_mem]; exact hp.slotOff
      slotCnt := by rw [hs4_mem]; exact hp.slotCnt
      copied := fun j hj => by rw [hs4_mem]; exact hp.copied j hj }
  refine ⟨m4, s4, hb4, hag4, hst, fun mf sf evsTail htail => ?_⟩
  have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne_off 46 (by omega)) hs4 (by decide) hs4_eq hag4 htail
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne_off 42 (by omega)) hs3 (by decide) hs3_eq hag3 w3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne_off 40 (by omega)) hs2 (by decide) hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hp.pc]; exact hne_off 38 (by omega)) hs1 (by decide) hs1_eq hag1 w1
  simpa only [midSetupEvents, hev1, hev2, hev3, hev4, List.cons_append, List.nil_append] using w0

private theorem bytesAt_get!_local (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[k]'(by simp [hk]) = byteAt m (a + k)
  simp

private theorem sha256_sail_step {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hse : ShaEntryState e m a ss) :
    ∃ ms' ss', ScalarBoard ms' ∧ StateAgrees ramWindowPred ms' ss' ∧
      ShaExitState e m a ss' ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 64#64) ms' ss' mf sf evsTail →
        SailWalk e.base (e.base + 64#64) ms ss mf sf (cryptoEvents e.base ss (shaCallCount ss) ++ evsTail)) ∧
      Crypto.RISCV64.CallEntry (e.base + 64#64) (toCryptoCPU ss (shaPerm e.base)) (bytesAt m a.bytes a.n) ∧
      (∀ ev ∈ cryptoEvents e.base ss (shaCallCount ss),
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624 ∧ ev.target = none ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p)) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have he := hr.hentry
  have hn96 : a.n ≤ 96 := he.2.1
  obtain ⟨hstkLo, hstkHi⟩ := runEnv_stackRAM hr
  have hstkRam := runEnv_stackRAM hr
  have hbd : e.bound = 624 := ha.stackBound
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have ⟨hplLo, hplHi⟩ := hplaced
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  let shaBase := e.base + 64#64
  let cs := toCryptoCPU ss (shaPerm e.base)
  have hsp1_al8 : (e.cpu.reg 2#5 - 144#64).toNat % 8 = 0 := by
    simpa only [BitVec.add_zero] using runEnv_stack_aligned hr 0 (by omega) (by decide)
  have haddr0 : addr (e.cpu.reg 2#5 - 144#64).toNat = e.cpu.reg 2#5 - 144#64 := by
    apply BitVec.eq_of_toNat_eq; unfold addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (e.cpu.reg 2#5 - 144#64).isLt]
  have haddr8 : addr ((e.cpu.reg 2#5 - 144#64).toNat + 8) = e.cpu.reg 2#5 - 144#64 + 8#64 := by
    rw [← addr_add_nat_eq, haddr0]
  have haddr16 : addr ((e.cpu.reg 2#5 - 144#64).toNat + 16) = e.cpu.reg 2#5 - 144#64 + 16#64 := by
    rw [← addr_add_nat_eq, haddr0]
  have hu0 : u64At ss.mem (e.cpu.reg 2#5 - 144#64).toNat = a.n + 24 := by
    have hfit0 : Fits (e.cpu.reg 2#5 - 144#64).toNat 8 := by
      rw [stack_sub_toNat _ 144 (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotSize
    rw [← haddr0, read64Mem_eq_ofNat_u64At ss.mem _ hfit0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  have hu8 : u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 8) = 24 := by
    have hfit8 : Fits ((e.cpu.reg 2#5 - 144#64).toNat + 8) 8 := by
      rw [stack_sub_toNat _ 144 (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotOff
    rw [← haddr8, read64Mem_eq_ofNat_u64At ss.mem _ hfit8, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _)] at h1
    exact h1
  have hu16 : u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 16) = a.n := by
    have hfit16 : Fits ((e.cpu.reg 2#5 - 144#64).toNat + 16) 8 := by
      rw [stack_sub_toNat _ 144 (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotCnt
    rw [← haddr16, read64Mem_eq_ofNat_u64At ss.mem _ hfit16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  have hmsg_hdr : ByteListHeader ss.mem (ss.reg 10#5).toNat := by
    rw [hse.a0]
    refine ⟨hsp1_al8, ?_, ?_, ?_, ?_⟩
    · change 24 ≤ u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 8); rw [hu8]
    · change u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 8) % 8 = 0; rw [hu8]
    · change u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 8) + u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 16) ≤ u64At ss.mem (e.cpu.reg 2#5 - 144#64).toNat
      rw [hu8, hu16, hu0]; omega
    · change Fits (e.cpu.reg 2#5 - 144#64).toNat (u64At ss.mem (e.cpu.reg 2#5 - 144#64).toNat)
      rw [hu0]; have := (e.cpu.reg 2#5).isLt; unfold Fits; rw [stack_sub_toNat _ 144 (by omega)]; omega
  let msg := byteListAt ss.mem (ss.reg 10#5).toNat
  have hmsg_wf : msg.WellFormed := byteListAt_wellFormed ss.mem _ hmsg_hdr
  have hmsg_sz : msg.size = a.n + 24 := by
    dsimp only [msg]; rw [byteListAt_size]; unfold listSize; rw [hse.a0]; exact hu0
  have hmsg_off : msg.offset = 24 := by
    dsimp only [msg]; rw [byteListAt_offset]; unfold listOffset; rw [hse.a0]; exact hu8
  have hmsg_len : msg.bytes.size = a.n := by
    dsimp only [msg]; rw [byteListAt_bytes, byteListBytes, bytesAt_size]; unfold listCount; rw [hse.a0]; exact hu16
  have hmsg_eq_bytesAt : msg.bytes = bytesAt m a.bytes a.n := by
    have hcnt : listCount ss.mem (ss.reg 10#5).toNat = a.n := by unfold listCount; rw [hse.a0]; exact hu16
    have hoff : listOffset ss.mem (ss.reg 10#5).toNat = 24 := by unfold listOffset; rw [hse.a0]; exact hu8
    dsimp only [msg]
    rw [byteListAt_bytes, byteListBytes, hoff, hcnt]
    apply ByteArray.ext
    change ((List.range a.n).map fun i => byteAt ss.mem ((ss.reg 10#5).toNat + 24 + i)).toArray =
      ((List.range a.n).map fun i => byteAt m (a.bytes + i)).toArray
    apply congrArg List.toArray
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    unfold byteAt
    rw [hse.a0, show addr ((e.cpu.reg 2#5 - 144#64).toNat + 24 + i) = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + i) from by
      rw [Nat.add_assoc, ← addr_add_nat_eq, haddr0]]
    rw [hse.copied i hi]
  have hcount_eq : shaCallCount ss = a.n := by
    unfold shaCallCount
    rw [hse.a0, hse.slotCnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hshaBase_align : shaBase.toNat % 8 = 0 := by
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    rw [hts] at hno hplHi
    have hlt : e.base.toNat + 64 < 2 ^ 64 := by omega
    have hadd : (e.base + 64#64).toNat = e.base.toNat + 64 := by
      rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt hlt]
    change (e.base + 64#64).toNat % 8 = 0
    rw [hadd]; omega
  have hshaImg_win : RAMWindow shaBase Crypto.RISCV64.image.size := by
    rw [sha_image_size]; exact hplaced.offset (k := 64) (size := shaImageSize) (by unfold textSize shaImageSize; omega)
  have hwin_in128 : RAMWindow (ss.reg 10#5) 128 := by
    rw [hse.a0]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using runEnv_stack144_win hr 0 128 (by omega) (by omega)
  have hwin_out32 : RAMWindow (ss.reg 11#5) 32 := by
    rw [hse.a1]
    have hfits : Fits a.digest 32 := he.2.2.2.2.1
    have hwp (i : Nat) (hi : i < 32) : RAMWindow (addr (a.digest + i)) 1 := by
      have h1 := (ha.writePerm (addr (a.digest + i)) (by
        change Within a.digest 32 (addr (a.digest + i))
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
        omega)).2
      rw [hf.2.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at h1; exact h1
    have h0 := hwp 0 (by omega); have h31 := hwp 31 (by omega)
    unfold RAMWindow addr at h0 h31 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at h31
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
    exact ⟨h0.1, by omega⟩
  have hwin_stk480 : RAMWindow (Crypto.RISCV64.entryStack cs) 480 := by
    change RAMWindow (cs.reg 2#5 - 480#64) 480
    rw [toCryptoCPU_reg, hse.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show (-144#64 + -480#64 : BitVec 64) = -624#64 from rfl, ← BitVec.sub_eq_add_neg]
    unfold RAMWindow
    rw [stack_sub_toNat _ 624 (by omega)]; exact ⟨by omega, by omega⟩
  have hsha_perm_rx (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      cs.mem.perm (shaBase + BitVec.ofNat 64 j) = some Arm64.Perm.rx := by
    rw [sha_image_size] at hj
    unfold shaImageSize at hj
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    rw [hts] at hno
    have hj_win : RAMWindow (shaBase + BitVec.ofNat 64 j) 1 := by
      change RAMWindow (e.base + 64#64 + BitVec.ofNat 64 j) 1
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := 64 + j) (size := 1) (by omega)
    have hj_in : e.base.toNat ≤ (shaBase + BitVec.ofNat 64 j).toNat ∧
        (shaBase + BitVec.ofNat 64 j).toNat < e.base.toNat + textSize := by
      change _ ≤ (e.base + 64#64 + BitVec.ofNat 64 j).toNat ∧ _
      rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact shaPerm_mem_perm_rx e.base ss _ hj_win hj_in
  have hcs_sp_sub : Crypto.RISCV64.entryStack cs = e.cpu.reg 2#5 - 624#64 := by
    change cs.reg 2#5 - 480#64 = _
    rw [toCryptoCPU_reg, hse.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-144#64 + -480#64 : BitVec 64) = -624#64 from rfl, ← BitVec.sub_eq_add_neg]
  have hreg_valid_of_win {p : Addr} {len : Nat} (hw : RAMWindow p len) :
      Crypto.Baseline.Region.Valid ⟨p, len⟩ := by
    have := hw.noWrap; unfold Crypto.Baseline.Region.Valid; exact this
  have hstk_bounds : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      (e.cpu.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat - 144 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerStack, Crypto.Baseline.Region.Contains] at hp
    rw [hcs_sp_sub, stack_sub_toNat _ 624 (by omega)] at hp; omega
  have hin_bounds : ∀ p, (Crypto.RISCV64.callerInput cs 128).Contains p →
      (e.cpu.reg 2#5).toNat - 144 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat - 16 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerInput, Crypto.Baseline.Region.Contains] at hp
    rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, stack_sub_toNat _ 144 (by omega)] at hp
    omega
  have hout_bounds : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      a.digest ≤ p.toNat ∧ p.toNat < a.digest + 32 := by
    intro p hp
    have hfits : Fits a.digest 32 := he.2.2.2.2.1
    dsimp only [Crypto.RISCV64.callerOutput, Crypto.Baseline.Region.Contains] at hp
    rw [show (11 : Crypto.RISCV64.Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hp
    exact hp
  have himg_bounds : ∀ p, (Crypto.RISCV64.callerImage shaBase).Contains p →
      e.base.toNat + 64 ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize := by
    intro p hp
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    dsimp only [Crypto.RISCV64.callerImage, Crypto.Baseline.Region.Contains] at hp
    change (e.base + 64#64).toNat ≤ p.toNat ∧ p.toNat < (e.base + 64#64).toNat + Crypto.RISCV64.image.size at hp
    rw [sha_image_size, BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hp
    unfold shaImageSize at hp; omega
  have hdisj_stack_in : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerInput cs 128) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hstk_bounds p hp1; have h2 := hin_bounds p hp2; omega
  have hdisj_out_stk : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerStack cs) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hout_bounds p hp1; have h2 := hstk_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).2.2
      (by unfold spec writable Within; exact h1)
  have hdisj_out_in : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerInput cs 128) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hout_bounds p hp1; have h2 := hin_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).2.2
      (by unfold spec writable Within; exact h1)
  have hdisj_out_img : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hout_bounds p hp1; have h2 := himg_bounds p hp2
    exact ha.dataApart p (by unfold spec writable Within; exact h1)
      (by unfold image; rw [hf.2.1]; unfold Within; omega)
  have hdisj_stk_img : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hstk_bounds p hp1; have h2 := himg_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; rw [hf.2.1]; unfold Within; omega)
  have hperm_read {p : Addr} (hw : RAMWindow p 1) : cs.mem.canRead p 1 = true := by
    by_cases hin : e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, shaPerm, hw, hin, Arm64.Perm.rx, Arm64.Perm.rwx]
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, shaPerm, hw, hin, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hperm_write {p : Addr} (hw : RAMWindow p 1) (hout : ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize)) :
      cs.mem.canWrite p 1 = true := by
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm,
      Arm64.Memory.perm, cs, toCryptoCPU,
      Arm64.Memory.ofFn, shaPerm, hw, hout, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hin_not_img : ∀ p, (Crypto.RISCV64.callerInput cs 128).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize) := by
    intro p hp hin
    have h2 := hin_bounds p hp
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; rw [hf.2.1]; exact hin)
  have hstk_not_img : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize) := by
    intro p hp hin
    have h1 := hstk_bounds p hp
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; rw [hf.2.1]; exact hin)
  have hout_not_img : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize) := by
    intro p hp hin
    have h1 := hout_bounds p hp
    exact ha.dataApart p (by unfold spec writable Within; exact h1)
      (by unfold image; rw [hf.2.1]; exact hin)
  have hloaded_sha : Crypto.RISCV64.ImageLoaded shaBase cs.mem := by
    intro j hj
    rw [sha_image_size] at hj
    change ss.mem (shaBase + BitVec.ofNat 64 j) = Crypto.RISCV64.image[j]!.toBitVec
    have hadd : shaBase + BitVec.ofNat 64 j = e.base + BitVec.ofNat 64 (shaOffset + j) := by
      change e.base + 64#64 + BitVec.ofNat 64 j = e.base + BitVec.ofNat 64 (64 + j)
      rw [BitVec.add_assoc, bv_ofNat_add]
    rw [hadd, hse.loaded (shaOffset + j) (by unfold shaOffset shaImageSize textSize at *; omega)]
    exact imageCodeBytes_sha j hj
  have hcs_read8 (q : Addr) : cs.mem.read8 q = ss.mem q := rfl
  have hcs_read64 (p : Addr) : cs.mem.read64 p = read64Mem ss.mem p := by
    unfold Arm64.Memory.read64 read64Mem
    simp only [hcs_read8, BitVec.add_zero]
    rfl
  have hcs_no_lazy (b : Addr) (k : Nat) : cs.mem.allNoLazyFree b k = true := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Arm64.Memory.allNoLazyFree
      rw [ih]
      have hlz : cs.mem.isLazyFree b = false := by
        unfold Arm64.Memory.isLazyFree cs toCryptoCPU Arm64.Memory.ofFn shaPerm
        by_cases hw : RAMWindow b 1
        · by_cases hin : e.base.toNat ≤ b.toNat ∧ b.toNat < e.base.toNat + textSize <;>
            simp [hw, hin, Arm64.Perm.rx, Arm64.Perm.rw]
        · simp [hw]
      simp [hlz]
  have entry : Crypto.RISCV64.CallerEntry shaBase cs msg 128 :=
    { layout := hmsg_wf
      size64 := by rw [hmsg_sz]; omega
      accessible := by rw [hmsg_sz]; omega
      length := by rw [hmsg_len]; omega
      messageAligned := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0]
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          runEnv_stack_aligned hr 0 (by omega) (by decide)
      digestAligned := by
        have hfits : Fits a.digest 32 := he.2.2.2.2.1
        have hlt : a.digest < 2 ^ 64 := by unfold Fits at hfits; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact he.2.2.2.1
      stackAligned := by
        have hsp := ha.spAligned
        rw [show (2 : Reg) = 2#5 from rfl] at hsp
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stack_sub_toNat _ 144 (by omega)]
        omega
      stackAvailable := by
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stack_sub_toNat _ 144 (by omega)]; omega
      returnAligned := by
        rw [show (1 : Reg) = 1#5 from rfl, toCryptoCPU_reg, hse.ra]
        exact pc_mod2_at hplaced hbase8 (by decide) (by decide)
      inputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 10#5, 128⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_in128
      outputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 11#5, 32⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_out32
      stackValid := hreg_valid_of_win hwin_stk480
      imageValid := hreg_valid_of_win hshaImg_win
      outputInput := hdisj_out_in
      outputStack := hdisj_out_stk
      outputImage := hdisj_out_img
      stackInput := hdisj_stack_in
      stackImage := hdisj_stk_img
      inputRead := fun p hp => by
        apply hperm_read
        have h := hin_bounds p hp
        exact ⟨by omega, by omega⟩
      stackRead := fun p hp => by
        apply hperm_read
        have h := hstk_bounds p hp
        exact ⟨by omega, by omega⟩
      stackWrite := fun p hp => by
        apply hperm_write _ (hstk_not_img p hp)
        have h := hstk_bounds p hp
        exact ⟨by omega, by omega⟩
      outputWrite := fun p hp => by
        apply hperm_write _ (hout_not_img p hp)
        have ⟨hlo, hhi⟩ := hwin_out32
        have hfits : Fits a.digest 32 := he.2.2.2.2.1
        rw [hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hlo hhi
        have h := hout_bounds p hp
        exact ⟨by omega, by omega⟩
      sizeValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, hse.slotSize, hmsg_sz]
      offsetValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, show (8 : Addr) = 8#64 from rfl, hse.slotOff, hmsg_off]
      countValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, show (16 : Addr) = 16#64 from rfl, hse.slotCnt, hmsg_len]
      bytes := fun i => by
        have hi_n : i.val < a.n := by simpa [hmsg_len] using i.isLt
        have hbi : msg.bytes.get! i.val = byteAt m (a.bytes + i.val) := by
          rw [congrArg (fun b : ByteArray => b.get! i.val) hmsg_eq_bytesAt]
          exact bytesAt_get!_local m a.bytes a.n i.val hi_n
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hmsg_off, hse.a0, hcs_read8, hse.copied i.val hi_n, hbi]
        rfl
      pc := hse.pc
      loaded := hloaded_sha
      imageAligned := hshaBase_align
      imageRead := by
        unfold Arm64.Memory.canRead
        rw [hcs_no_lazy, Bool.and_true, Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj; rw [hsha_perm_rx j hj]; rfl
      textExecute := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl
      imageReadOnly := fun j hj => by rw [hsha_perm_rx j hj]; rfl }
  have place : Crypto.RISCV64.SailPort.CallerPlacement shaBase cs 128 :=
    { input := by rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg]; exact hwin_in128
      output := by rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg]; exact hwin_out32
      stack := hwin_stk480
      imageWindow := hshaImg_win
      fetchExecutable := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl }
  -- Invoke prebuilt CryptoCall.sha256_call + sha_call_path/run_image for ScalarBoard final
  have hbound61 : (byteListBytes ss.mem (ss.reg 10#5).toNat).size < 2 ^ 61 := by
    change msg.bytes.size < 2 ^ 61; rw [hmsg_len]; omega
  obtain ⟨final, out, outCrypto, hcall⟩ := sha256_call hb hag
    (fun p hp => by rw [← shaPerm_isSome_iff e.base p]; exact hp) hse.a1 hbound61 entry place
  obtain ⟨out1, path1, perms1, res1, frame1⟩ := Crypto.RISCV64.SailPort.sha_call_path entry
  have hstart1 : (cs.pc - shaBase).toNat ∈ Crypto.RISCV64.SailPort.shaStarts := by
    simpa [entry.pc] using Crypto.RISCV64.SailPort.sha_entry_boundary
  obtain ⟨final1, hrun1, hag1_c, hsys1⟩ := Crypto.RISCV64.SailPort.run_image path1 perms1
    (Crypto.RISCV64.call_has_return _) place.imageWindow entry.imageAligned place.fetchExecutable
    (place.access_trace entry) hstart1 Crypto.RISCV64.SailPort.sha_certificate
    (scalarBoard_to_crypto hb) (stateAgrees_to_crypto hag (fun p hp => by rw [← shaPerm_isSome_iff e.base p]; exact hp))
  rw [Crypto.RISCV64.call_instruction_count] at hrun1
  have hrun1_lift := runToReturn_lift (Crypto.RISCV64.callSteps msg.bytes.size) ms final1 hrun1
  have hsteps_eq : Crypto.RISCV64.callSteps msg.bytes.size =
      Crypto.RISCV64.callSteps (byteListBytes ss.mem (ss.reg 10#5).toNat).size := rfl
  have hfinal_eq : final1 = final :=
    sailRunToReturn_det _ _ ms final1 final hrun1_lift hcall.sailRun
  subst hfinal_eq
  have hb_final : ScalarBoard final1 :=
    crypto_to_scalarBoard ((scalarBoard_to_crypto hb).of_system hsys1)
  have hout1_eq : out1 = Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
    have hr1 := path1.result
    simpa [hcount_eq, hmsg_len] using hr1
  have hperm_out1 : ∀ p, ramWindowPred p 1 = true → (out1.mem.perm p).isSome = true := by
    intro p hp
    rw [hout1_eq, run_perm]
    unfold cs toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn shaPerm
    have hw : RAMWindow p 1 := decide_eq_true_eq.mp hp
    by_cases hin : e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + textSize <;>
      simp [hw, hin, perm_rwx_rx, perm_rwx_rw]
  have hag_final : StateAgrees ramWindowPred final1 (shaAfterCPU e.base ss) := by
    change StateAgrees ramWindowPred final1 (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs))
    rw [← hout1_eq]
    exact stateAgrees_of_crypto hag1_c hperm_out1
  -- Connect shaAfterCPU e.base ss (= ofCryptoCPU out1) with out (= ofCryptoCPU outCrypto) via final1
  have hreg_same (r : Reg) : (shaAfterCPU e.base ss).reg r = out.reg r := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).reg r = out.reg r
    rw [← hout1_eq]
    have heq_gpr : Crypto.RISCV64.SailPort.readGpr final1 r = Lantern.Proofs.RISCV64.Helpers.readGpr final1 r := by
      have : ∀ q : Reg, Crypto.RISCV64.SailPort.readGpr final1 q = Lantern.Proofs.RISCV64.Helpers.readGpr final1 q := by
        intro q
        refine forall_reg (P := fun q => Crypto.RISCV64.SailPort.readGpr final1 q = Lantern.Proofs.RISCV64.Helpers.readGpr final1 q) ?_ q
        intro n hn; match n with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => rfl | n+32 => omega
      exact this r
    have hsome : some ((ofCryptoCPU out1).reg r) = some (out.reg r) := by
      rw [ofCryptoCPU_reg, ← hag1_c.regs.gprs r, heq_gpr, hcall.regsAgree.gprs r]
    exact Option.some.inj hsome
  have hpc_same : (shaAfterCPU e.base ss).pc = out.pc := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).pc = out.pc
    rw [← hout1_eq]
    have hsome : some ((ofCryptoCPU out1).pc) = some out.pc := by
      rw [ofCryptoCPU_pc, ← hag1_c.regs.pc, hcall.regsAgree.pc]
    exact Option.some.inj hsome
  have hdigest_out : HoldsBytes (shaAfterCPU e.base ss).mem a.digest (sha256Digest m a) := by
    change HoldsBytes (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem
      a.digest (sha256Digest m a)
    rw [← hout1_eq]
    have hvec : Vector.ofFn (fun i : Fin 32 =>
        (byteAt (ofCryptoCPU out1).mem (a.digest + i.val)).toBitVec) =
        (Crypto.Reference.sha256 msg).2.map UInt8.toBitVec := by
      have hd := res1.digest
      rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1] at hd
      rw [← hd]
      apply Vector.ext
      intro i hi
      simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn,
        ofCryptoCPU_mem, byteAt, addr, BitVec.ofNat_add]
    have hb_dig := holdsBytes_of_digestBytes32 (ofCryptoCPU out1).mem a.digest (Crypto.Reference.sha256 msg).2 hvec
    have hbound_msg : msg.bytes.size < 2 ^ 61 := by rw [hmsg_len]; omega
    rw [crypto_sha256_digest_eq msg hbound_msg, hmsg_eq_bytesAt] at hb_dig
    exact hb_dig
  have hframe_out (p : Addr) (hd : ¬Within a.digest 32 p) (hs : ¬stack e p) :
      (shaAfterCPU e.base ss).mem p = m p := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem p = m p
    rw [← hout1_eq]
    have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains p := by
      intro hp; apply hs; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
      have h := hstk_bounds p hp; omega
    have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains p := by
      intro hp; apply hd; unfold Within; exact hout_bounds p hp
    have hcell : out1.mem.cells p = cs.mem.cells p := frame1 p hns_c hnd_c
    have hr8 : out1.mem.read8 p = cs.mem.read8 p := by
      unfold Arm64.Memory.read8; rw [hcell]
    change out1.mem.read8 p = m p
    rw [hr8]
    exact hse.outside p hs
  have hslot_ra_out : read64Mem (shaAfterCPU e.base ss).mem (e.cpu.reg 2#5 - 144#64 + 128#64) =
      e.cpu.reg 1#5 := by
    have hbyte (j : Nat) (hj : j < 8) :
        (shaAfterCPU e.base ss).mem (e.cpu.reg 2#5 - 144#64 + 128#64 + BitVec.ofNat 64 j) =
        ss.mem (e.cpu.reg 2#5 - 144#64 + 128#64 + BitVec.ofNat 64 j) := by
      let q := e.cpu.reg 2#5 - 144#64 + 128#64 + BitVec.ofNat 64 j
      have hq_to : q.toNat = (e.cpu.reg 2#5).toNat - 144 + (128 + j) := by
        dsimp only [q]; rw [BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 144 (128 + j) (by omega) (by omega)]
      have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains q := by
        intro hp; have h := hstk_bounds q hp; omega
      have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains q := by
        intro hp
        apply (ha.stackApart q ?_).2.2
        · unfold spec writable Within; exact hout_bounds q hp
        · unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl, hq_to]; omega
      change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem q = ss.mem q
      rw [← hout1_eq]
      change out1.mem.read8 q = ss.mem q
      unfold Arm64.Memory.read8; rw [frame1 q hns_c hnd_c]; rfl
    have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
    have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
    have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
    have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
    simp only [BitVec.add_zero] at b0
    rw [← hse.slotRa]
    simp only [read64Mem]
    rw [show (1#64 : Addr) = BitVec.ofNat 64 1 from rfl,
        show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl,
        show (3#64 : Addr) = BitVec.ofNat 64 3 from rfl,
        show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl,
        show (5#64 : Addr) = BitVec.ofNat 64 5 from rfl,
        show (6#64 : Addr) = BitVec.ofNat 64 6 from rfl,
        show (7#64 : Addr) = BitVec.ofNat 64 7 from rfl,
        b7, b6, b5, b4, b3, b2, b1, b0]
  have hloaded_out : CodeLoaded e.base (shaAfterCPU e.base ss).mem := by
    intro j hj
    let q := e.base + BitVec.ofNat 64 j
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    rw [hts] at hno hplHi
    have hq_to : q.toNat = e.base.toNat + j := by
      dsimp only [q]
      have h1 : e.base.toNat + j < 2 ^ 64 := by omega
      have h2 : j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1]
    have hq_ns : ¬stack e q := by
      intro hst; apply (ha.stackApart q hst).1; unfold image; rw [hf.2.1]; unfold Within; rw [hq_to]; omega
    have hq_nw : ¬Within a.digest 32 q := by
      intro hw; apply ha.dataApart q hw; unfold image; rw [hf.2.1]; unfold Within; rw [hq_to]; omega
    have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains q := by
      intro hp; apply hq_ns; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
      have h := hstk_bounds q hp; omega
    have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains q := by
      intro hp; apply hq_nw; unfold Within; exact hout_bounds q hp
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem q = imageCodeBytes[j]!
    rw [← hout1_eq]
    change out1.mem.read8 q = imageCodeBytes[j]!
    unfold Arm64.Memory.read8; rw [frame1 q hns_c hnd_c]
    exact hse.loaded j hj
  have hpres_out : ∀ r ∈ lp64dPreservedRegs, (shaAfterCPU e.base ss).reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    rw [hreg_same, hcall.preserved r hr_mem]
    exact hse.pres r hr_mem
  have hexit : ShaExitState e m a (shaAfterCPU e.base ss) :=
    { pc := by rw [hpc_same, hcall.pc, show (1 : Reg) = 1#5 from rfl, hse.ra]
      sp := hpres_out 2 (by decide)
      pres := hpres_out
      loaded := hloaded_out
      slotRa := hslot_ra_out
      digest := hdigest_out
      outside := hframe_out }
  have hevs_prop : ∀ ev ∈ cryptoEvents e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p) := by
    intro ev hev
    unfold cryptoEvents at hev
    rw [List.mem_map] at hev
    obtain ⟨cacc, hcacc_mem, rfl⟩ := hev
    have hsp_ev : (e.cpu.reg 2#5 - (ss.reg 2#5 - 480#64)).toNat = 624 := by
      rw [hse.sp]
      rw [show e.cpu.reg 2#5 - 144#64 - 480#64 = e.cpu.reg 2#5 - 624#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show (-144#64 + -480#64 : BitVec 64) = -624#64 from rfl, ← BitVec.sub_eq_add_neg]]
      have hsub_nat := stack_sub_toNat (e.cpu.reg 2#5) 624 (by omega)
      rw [BitVec.toNat_sub_of_le (by change (e.cpu.reg 2#5 - 624#64).toNat ≤ (e.cpu.reg 2#5).toNat; omega), hsub_nat]
      omega
    cases cacc with
    | fetch pc _ =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, by simp [cryptoAccessToEvent]⟩
    | read ad w =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, ?_⟩
      intro acc hacc p hp
      simp only [cryptoAccessToEvent, List.mem_singleton] at hacc
      subst acc
      have hdata : Crypto.RISCV64.Access.read ad w ∈
          Crypto.RISCV64.dataTrace (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
        rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter]
        exact ⟨by simpa [hcount_eq] using hcacc_mem, rfl⟩
      have hcd := Crypto.RISCV64.call_data_footprint shaBase cs _ entry.decoded_layout.1 (.read ad w)
        (by simpa [hcount_eq, hmsg_len] using hdata)
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨off, hoff, rfl⟩ := hp
      rcases hcd with ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [hcs_sp_sub, BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 624 (baseOff + off) (by omega) (by omega)]
        omega
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 144 (baseOff + off) (by omega) (by omega)]
        omega
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        have hpay : Crypto.RISCV64.inputPayload cs = e.cpu.reg 2#5 - 144#64 + 24#64 := by
          unfold Crypto.RISCV64.inputPayload
          rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, show (8 : Addr) = 8#64 from rfl,
              hcs_read64, hse.slotOff]
        rw [hpay, BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add,
            stack_sub_add_toNat _ 144 (24 + (baseOff + off)) (by omega) (by omega)]
        omega
      · right; left; unfold image; rw [hf.2.1]
        have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
        rw [hts] at hno hplHi
        have hsha : shaBase + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 off =
            e.base + BitVec.ofNat 64 (64 + (baseOff + off)) := by
          change e.base + 64#64 + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 off = _
          rw [BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
        rw [sha_image_size] at fit; unfold shaImageSize at fit
        have h64 : e.base.toNat + (64 + (baseOff + off)) < 2 ^ 64 := by omega
        have h64b : 64 + (baseOff + off) < 2 ^ 64 := by omega
        unfold Within
        rw [hsha, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b, Nat.mod_eq_of_lt h64]
        omega
    | write ad w =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, ?_⟩
      intro acc hacc p hp
      simp only [cryptoAccessToEvent, List.mem_singleton] at hacc
      subst acc
      have hdata : Crypto.RISCV64.Access.write ad w ∈
          Crypto.RISCV64.dataTrace (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
        rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter]
        exact ⟨by simpa [hcount_eq] using hcacc_mem, rfl⟩
      have hcd := Crypto.RISCV64.call_data_footprint shaBase cs _ entry.decoded_layout.1 (.write ad w)
        (by simpa [hcount_eq, hmsg_len] using hdata)
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨off, hoff, rfl⟩ := hp
      rcases hcd with ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [hcs_sp_sub, BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 624 (baseOff + off) (by omega) (by omega)]
        omega
      · right; right; refine ⟨rfl, ?_⟩
        unfold Within
        have hfits : Fits a.digest 32 := he.2.2.2.2.1
        have hadd_lt : a.digest + (baseOff + off) < 2 ^ 64 := by unfold Fits at hfits; omega
        have hbo_lt : baseOff + off < 2 ^ 64 := by omega
        have ha_lt : a.digest < 2 ^ 64 := by unfold Fits at hfits; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, BitVec.add_assoc, bv_ofNat_add, addr,
            BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hbo_lt, Nat.mod_eq_of_lt hadd_lt]
        omega
  have hce_out : Crypto.RISCV64.CallEntry (e.base + 64#64) (toCryptoCPU ss (shaPerm e.base)) (bytesAt m a.bytes a.n) := by
    simpa only [hmsg_eq_bytesAt] using entry.decoded_layout.1
  have hwalk_sha : ∀ mf sf evsTail, SailWalk e.base (e.base + 64#64) final1 (shaAfterCPU e.base ss) mf sf evsTail →
      SailWalk e.base (e.base + 64#64) ms ss mf sf (cryptoEvents e.base ss (shaCallCount ss) ++ evsTail) := by
    intro mf sf evsTail htail
    have hrun_sha : (sailRunToReturn (Crypto.RISCV64.callSteps (shaCallCount ss))).run ms = .ok true final1 := by
      rw [hcount_eq, ← hmsg_len]; exact hcall.sailRun
    exact SailWalk.callSha hse.pc hrun_sha hag_final htail
  exact ⟨final1, shaAfterCPU e.base ss, hb_final, hag_final, hexit, hwalk_sha, hce_out, hevs_prop⟩

private theorem run_epilogue {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hse : ShaExitState e m a ss) :
    ∃ fSail fCpu,
      ScalarBoard fSail ∧
      SailWalk e.base (e.base + 64#64) ms ss fSail fCpu (epilogueEvents e.base (e.cpu.reg 2#5)) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsBytes fCpu.mem a.digest (sha256Digest m a) ∧
      (∀ p, ¬Within a.digest 32 p → ¬stack e p → fCpu.mem p = m p) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have hplaced : RAMWindow e.base textSize := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hstkRam := runEnv_stackRAM hr
  have hne_off (off : Nat) (hoff : off < 64) : e.base + BitVec.ofNat 64 off ≠ e.base + 64#64 := by
    have hno := hplaced.noWrap; have hts : textSize = 1408 := rfl
    intro heq; have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  -- 1. i32 @ 0x32 (c.li a0, 0)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_i32 hb hag hplaced hbase8 hse.loaded hse.pc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep ss i32 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 52#64 := by rw [hs1_eq, cpuStep_i32]; simp [cpuPut, cpuAdvance, hse.pc, BitVec.add_assoc]
  have hs1_a0 : s1.reg 10#5 = 0#64 := by rw [hs1_eq, cpuStep_i32, cpuPut_reg_eq _ 10#5 (by decide)]
  have hs1_reg {r : Reg} (hr10 : r ≠ 10#5) : s1.reg r = ss.reg r := by rw [hs1_eq, cpuStep_i32, cpuPut_reg_ne _ 10#5 r hr10]; rfl
  have hs1_mem : s1.mem = ss.mem := by rw [hs1_eq, cpuStep_i32]; rfl
  have hev1 : mkEvent ss i32 = { pc := e.base + 50#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hse.pc, hse.sp]
  -- 2. i34 @ 0x34 (c.ld ra, 128(sp))
  have hwin128 : RAMWindow (s1.reg 2#5 + 128#64) 8 := by
    rw [hs1_reg (by decide), hse.sp]; exact runEnv_stack144_win hr 128 8 (by omega) (by omega)
  have hal128 : (s1.reg 2#5 + 128#64).toNat % 8 = 0 := by
    rw [hs1_reg (by decide), hse.sp]; exact runEnv_stack_aligned hr 128 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_i34 hb1 hag1 hplaced hbase8 (by rw [hs1_mem]; exact hse.loaded) hs1_pc hwin128 hal128
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i34 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 54#64 := by rw [hs2_eq, cpuStep_i34]; simp [cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_i34, cpuPut_reg_eq _ 1#5 (by decide), hs1_reg (by decide), hse.sp, hs1_mem, hse.slotRa]
  have hs2_reg {r : Reg} (hr1 : r ≠ 1#5) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i34, cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hs2_mem : s2.mem = ss.mem := by rw [hs2_eq, cpuStep_i34, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hev2 : mkEvent s1 i34 = { pc := e.base + 52#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨false, e.cpu.reg 2#5 - 144#64 + 128#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs1_pc, hs1_reg, hse.sp]
  -- 3. i36 @ 0x36 (c.addi16sp 144)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_i36 hb2 hag2 hplaced hbase8 (by rw [hs2_mem]; exact hse.loaded) hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i36 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 56#64 := by rw [hs3_eq, cpuStep_i36]; simp [cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_eq, cpuStep_i36, cpuPut_reg_eq _ 2#5 (by decide), hs2_reg (by decide), hs1_reg (by decide), hse.sp, BitVec.sub_add_cancel]
  have hs3_reg {r : Reg} (hr2 : r ≠ 2#5) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_i36, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hs3_mem : s3.mem = ss.mem := by rw [hs3_eq, cpuStep_i36, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hev3 : mkEvent s2 i36 = { pc := e.base + 54#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs2_pc, hs2_reg, hs1_reg, hse.sp]
  -- 4. i38 @ 0x38 (c.jr ra)
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_reg (by decide), hs2_ra]
  have hra2 : (s3.reg 1#5).toNat % 2 = 0 := by rw [hs3_ra]; exact ha.raEven
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_i38 hb3 hag3 hplaced hbase8 (by rw [hs3_mem]; exact hse.loaded) hs3_pc hra2
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i38 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i38, hs3_ra]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_i38]; rfl
  have hs4_mem : s4.mem = ss.mem := by rw [hs4_eq, cpuStep_i38, hs3_mem]
  have hev4 : mkEvent s3 i38 = { pc := e.base + 56#64, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs3_pc, hs3_sp]
  have hpres4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := hse.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs4_reg, hs3_sp]
    all_goals
      (simpa (discharger := decide) [hs4_reg, hs3_reg, hs2_reg, hs1_reg] using hinv)
  have w3 : SailWalk e.base (e.base + 64#64) m3 s3 m4 s4 [mkEvent s3 i38] :=
    SailWalk.last' (by rw [hs3_pc]; exact hne_off 56 (by omega)) hs4 rfl hs4_eq hag4
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne_off 54 (by omega)) hs3 (by decide) hs3_eq hag3 w3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne_off 52 (by omega)) hs2 (by decide) hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hse.pc]; exact hne_off 50 (by omega)) hs1 (by decide) hs1_eq hag1 w1
  have hevs_eq : [mkEvent ss i32, mkEvent s1 i34, mkEvent s2 i36, mkEvent s3 i38] = epilogueEvents e.base (e.cpu.reg 2#5) := by
    rw [hev1, hev2, hev3, hev4]; rfl
  rw [hevs_eq] at w0
  refine ⟨m4, s4, hb4, w0, hs4_pc, ?_, hpres4, ?_, ?_⟩
  · rw [hs4_reg, hs3_reg (by decide), hs2_reg (by decide), hs1_a0]
  · rw [hs4_mem]; exact hse.digest
  · intro p hnd hns; rw [hs4_mem]; exact hse.outside p hnd hns


theorem replay_board {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hentry : spec.entry m a) :
    ∃ fSail fCpu evs,
      SailWalk e.base (e.base + 64#64) e.sail e.cpu fSail fCpu evs ∧
      ScalarBoard fSail := by
  have hr : RunEnv e m a := ⟨hfix, hadm, hentry⟩
  obtain ⟨m1, s1, hb1, hag1, hlp, hw1⟩ := run_to_loopPost hr
  obtain ⟨m2, ss, hb2, hag2, hse, hw2⟩ := run_mid_setup hr hb1 hag1 hlp
  obtain ⟨m3, s3, hb3, hag3, hexit, hw3, _, _⟩ := sha256_sail_step hr hb2 hag2 hse
  obtain ⟨fSail, fCpu, hbf, hw4, _⟩ := run_epilogue hr hb3 hag3 hexit
  have hwalk := hw1 fSail fCpu _ (hw2 fSail fCpu _ (hw3 fSail fCpu _ hw4))
  have hwalk' : SailWalk e.base (e.base + 64#64) e.sail e.cpu fSail fCpu (fullEvents e a ss) := by
    simpa only [fullEvents, List.append_assoc] using hwalk
  exact ⟨fSail, fCpu, fullEvents e a ss, hwalk', hbf⟩

end Lantern.RISCV64.lantern_kzg_commitment_to_versioned_hash.ShaReplay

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

abbrev spec := Lantern.Reference.KzgCommitmentToVersionedHash.spec
abbrev shaShortSpec := Lantern.Reference.Sha256Short.spec
abbrev ShaShortArgs := Lantern.Reference.Sha256Short.Args

def argsList (a : Args) : List Nat := KzgCommitmentToVersionedHash.argsList a

/-! ## Section 1: Relocated Code Image (`caller` 36B + 4B pad + `lantern_sha256_short` 1408B) -/

def codeSize : Nat := 36
def shaOffset : Nat := 40
def shaImageSize : Nat := Lantern.RISCV64.lantern_sha256_short.textSize
def textSize : Nat := 40 + shaImageSize

private theorem sha_offset_val : shaOffset = 40 := rfl
private theorem sha_image_size_val : shaImageSize = 1408 := rfl
private theorem text_size_val : textSize = 1448 := rfl

def rawCodeBytes : List (BitVec 8) :=
  bytes0.data.toList.map UInt8.toBitVec

private theorem rawCodeBytes_length : rawCodeBytes.length = codeSize := by decide

private def patch32 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) : List (BitVec 8) :=
  (((bs.set off (w.extractLsb' 0 8))
    |>.set (off + 1) (w.extractLsb' 8 8))
    |>.set (off + 2) (w.extractLsb' 16 8))
    |>.set (off + 3) (w.extractLsb' 24 8)

/-- Relocated caller machine bytes:
- `0x0c..0x13` (`R_RISCV_CALL_PLT` -> `lantern_sha256_short` at `+40`):
  `auipc ra, 0` (`0x00000097#32`) + `jalr ra, 28(ra)` (`0x01c080e7#32`). -/
def patchedCallerBytes : List (BitVec 8) :=
  let b1 := patch32 rawCodeBytes 0x0c 0x00000097#32
  patch32 b1 0x10 0x01c080e7#32

private theorem patchedCallerBytes_length : patchedCallerBytes.length = codeSize := by
  simp only [patchedCallerBytes, patch32, List.length_set, rawCodeBytes_length]

def shaCodeBytes : List (BitVec 8) :=
  Lantern.RISCV64.lantern_sha256_short.imageCodeBytes

private theorem shaCodeBytes_length : shaCodeBytes.length = shaImageSize :=
  Lantern.RISCV64.lantern_sha256_short.imageCodeBytes_length

def imageCodeBytes : List (BitVec 8) :=
  patchedCallerBytes ++ List.replicate 4 0#8 ++ shaCodeBytes

theorem imageCodeBytes_length : imageCodeBytes.length = textSize := by
  simp only [imageCodeBytes, List.length_append, patchedCallerBytes_length,
    List.length_replicate, shaCodeBytes_length]
  rfl

def CodeLoaded (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  ∀ j, j < textSize → mem (base + BitVec.ofNat 64 j) = imageCodeBytes[j]!

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem imageCodeBytes_lt_codeSize (i : Nat) (hi : i < codeSize) :
    imageCodeBytes[i]! = patchedCallerBytes[i]! := by
  have hi_tot : i < imageCodeBytes.length := by
    rw [imageCodeBytes_length, text_size_val]; unfold codeSize at hi; omega
  have hi_c : i < patchedCallerBytes.length := by rw [patchedCallerBytes_length]; exact hi
  rw [list_getElem!_eq _ i hi_tot, list_getElem!_eq _ i hi_c]
  simp only [imageCodeBytes, List.append_assoc, List.getElem_append_left hi_c]

private theorem imageCodeBytes_sha (j : Nat) (hj : j < shaImageSize) :
    imageCodeBytes[shaOffset + j]! = Lantern.RISCV64.lantern_sha256_short.imageCodeBytes[j]! := by
  rw [sha_image_size_val] at hj
  have hpre : (patchedCallerBytes ++ List.replicate 4 0#8).length = shaOffset := by
    simp only [List.length_append, patchedCallerBytes_length, List.length_replicate]; rfl
  have hi_tot : shaOffset + j < ((patchedCallerBytes ++ List.replicate 4 0#8) ++ shaCodeBytes).length := by
    change shaOffset + j < imageCodeBytes.length
    rw [imageCodeBytes_length, sha_offset_val, text_size_val]; omega
  have hge : (patchedCallerBytes ++ List.replicate 4 0#8).length ≤ shaOffset + j := by rw [hpre]; omega
  change ((patchedCallerBytes ++ List.replicate 4 0#8) ++ shaCodeBytes)[shaOffset + j]! = _
  rw [list_getElem!_eq _ _ hi_tot, List.getElem_append_right hge]
  simp only [hpre, Nat.add_sub_cancel_left, shaCodeBytes]
  have hj' : j < Lantern.RISCV64.lantern_sha256_short.imageCodeBytes.length := by
    rw [Lantern.RISCV64.lantern_sha256_short.imageCodeBytes_length]; exact hj
  rw [list_getElem!_eq _ j hj']

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private def expectedHalfAt (off : Nat) : BitVec 16 :=
  (patchedCallerBytes[off + 1]! ++ patchedCallerBytes[off]!).setWidth 16

private def expectedWordAt (off : Nat) : BitVec 32 :=
  (patchedCallerBytes[off + 3]! ++ patchedCallerBytes[off + 2]! ++
   patchedCallerBytes[off + 1]! ++ patchedCallerBytes[off]!).setWidth 32

private theorem append4_eq (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).setWidth 32 = b3 ++ b2 ++ b1 ++ b0 := rfl

private theorem readValue2_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 2 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off := by
  have hts : textSize = 1448 := text_size_val
  have hcs : codeSize = 36 := rfl
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  rw [readValue, readValue, h1,
    hload off (by omega), hload (off + 1) (by omega),
    imageCodeBytes_lt_codeSize off (by omega), imageCodeBytes_lt_codeSize (off + 1) (by omega)]
  rfl

private theorem readValue4_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = expectedWordAt off := by
  have hts : textSize = 1448 := text_size_val
  have hcs : codeSize = 36 := rfl
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have h2 : base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have h3 : base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  rw [readValue, readValue, readValue, readValue, h1, h2, h3,
    hload off (by omega), hload (off + 1) (by omega),
    hload (off + 2) (by omega), hload (off + 3) (by omega),
    imageCodeBytes_lt_codeSize off (by omega),
    imageCodeBytes_lt_codeSize (off + 1) (by omega),
    imageCodeBytes_lt_codeSize (off + 2) (by omega),
    imageCodeBytes_lt_codeSize (off + 3) (by omega)]
  unfold expectedWordAt
  rfl

private theorem readValue2_of_word {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off :=
  readValue2_at hload (by omega)

/-! ## Section 2: Instruction Constants & Exact Sail Decodes -/

abbrev i00 : instruction := .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5))
abbrev i02 : instruction := .Make_instruction_C (.C_SDSP (0x02#6, .Regidx 1#5))
abbrev i04 : instruction := .Make_instruction_C (.C_SDSP (0x00#6, .Regidx 11#5))
abbrev i06 : instruction := .Make_instruction_C (.C_MV (.Regidx 12#5, .Regidx 11#5))
abbrev i08 : instruction := .Make_instruction_I (.ITYPE (0x030#12, .Regidx 0#5, .Regidx 11#5, .ADDI))
abbrev i0c : instruction := .Make_instruction_U (.UTYPE (0x00000#20, .Regidx 1#5, .AUIPC))
abbrev i10 : instruction := .Make_instruction_J (.JALR (0x01c#12, .Regidx 1#5, .Regidx 1#5))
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
private theorem hword_0c : expectedWordAt 12 = 0x00000097#32 := by decide
private theorem hbase_0c : isRVC (expectedHalfAt 12) = false := by decide
private theorem hword_10 : expectedWordAt 16 = 0x01c080e7#32 := by decide
private theorem hbase_10 : isRVC (expectedHalfAt 16) = false := by decide
private theorem hhalf_14 : expectedHalfAt 20 = 0x6582#16 := by decide
private theorem hhalf_16 : expectedHalfAt 22 = 0x4285#16 := by decide
private theorem hword_18 : expectedWordAt 24 = 0x00558023#32 := by decide
private theorem hbase_18 : isRVC (expectedHalfAt 24) = false := by decide
private theorem hhalf_1c : expectedHalfAt 28 = 0x4501#16 := by decide
private theorem hhalf_1e : expectedHalfAt 30 = 0x60c2#16 := by decide
private theorem hhalf_20 : expectedHalfAt 32 = 0x6105#16 := by decide
private theorem hhalf_22 : expectedHalfAt 34 = 0x8082#16 := by decide

private theorem hrvc_true (hw : BitVec 16)
    (h : hw = 0x1101#16 ∨ hw = 0xe806#16 ∨ hw = 0xe02e#16 ∨ hw = 0x862e#16 ∨
         hw = 0x6582#16 ∨ hw = 0x4285#16 ∨ hw = 0x4501#16 ∨ hw = 0x60c2#16 ∨
         hw = 0x6105#16 ∨ hw = 0x8082#16) :
    isRVC hw = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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
private theorem dec32_all (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x03000593#32).run s = .ok i08 s ∧
    (ext_decode 0x00000097#32).run s = .ok i0c s ∧
    (ext_decode 0x01c080e7#32).run s = .ok i10 s ∧
    (ext_decode 0x00558023#32).run s = .ok i18 s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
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

inductive SailWalk (eBase shaBase : Addr) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {inst : instruction} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = true →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk eBase shaBase m s m' (cpuStep s inst) [mkEvent s inst]
  | step {m m' mf : SailMachine} {s sf : CPU} {inst : instruction} {evs : List Event} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = false →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk eBase shaBase m' (cpuStep s inst) mf sf evs →
      SailWalk eBase shaBase m s mf sf (mkEvent s inst :: evs)
  | callSha {m mSha mf : SailMachine} {s sSha sf : CPU} {evsSha evsPost : List Event} :
      s.pc = shaBase →
      Lantern.RISCV64.lantern_sha256_short.SailWalk shaBase (shaBase + 64#64) m s mSha sSha evsSha →
      SailWalk eBase shaBase mSha sSha mf sf evsPost →
      SailWalk eBase shaBase m s mf sf (evsSha ++ evsPost)

private theorem SailWalk.last' {eBase shaBase : Addr} {m m' : SailMachine} {s s1 : CPU} {inst : instruction}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = true)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1) :
    SailWalk eBase shaBase m s m' s1 [mkEvent s inst] :=
  heq ▸ SailWalk.last hne hs hr (heq ▸ hag)

private theorem SailWalk.step' {eBase shaBase : Addr} {m m' mf : SailMachine} {s s1 sf : CPU} {inst : instruction} {evs : List Event}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (rest : SailWalk eBase shaBase m' s1 mf sf evs) :
    SailWalk eBase shaBase m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step hne hs hr (heq ▸ hag) (heq ▸ rest)

theorem SailWalk.unique {eBase shaBase : Addr} {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : SailWalk eBase shaBase m s mf1 sf1 evs1)
    (w2 : SailWalk eBase shaBase m s mf2 sf2 evs2) :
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
  e.entryOffset = 0 ∧
  e.textBytes = textSize ∧
  e.base.toNat % 8 = 0 ∧
  e.calleeName = (fun a =>
    if a == e.base + 40#64 then "lantern_sha256_short"
    else if a == e.base + 104#64 then "crypto_sha256"
    else "") ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees ramWindowPred e.sail e.cpu ∧
  e.placed = RAMWindow e.base textSize ∧
  e.imageRead = CodeLoaded e.base e.cpu.mem ∧
  e.canRead = ramWindowPred ∧
  e.canWrite = ramWindowPred ∧
  e.execRun = SailWalk e.base (e.base + 40#64)

/-! ## Section 5: Address / Fetch / Alignment Helpers -/

private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hoff : off < textSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hts : textSize = 1448 := text_size_val
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem win2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 2 :=
  hplaced.offset (k := off) (size := 2) (by omega)

private theorem win4_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 4 :=
  hplaced.offset (k := off) (size := 4) (by omega)

private theorem rvc_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hct : off + 4 ≤ textSize := by unfold codeSize at hfit; rw [text_size_val]; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win2_at hplaced hct,
    fun _ => win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    ?_, hrvc⟩
  simpa only [hhw] using readValue2_at hload hfit

private theorem base_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred (s.pc + 2#64) 2 = true) ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hct : off + 4 ≤ textSize := by unfold codeSize at hfit; rw [text_size_val]; omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (by
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := off + 2) (size := 2) (by omega)),
    ?_, ?_⟩
  · simpa only [hw] using readValue4_at hload hfit
  · rw [readValue2_of_word hload hfit]; exact hrvc

/-! ## Section 6: Per-Instruction `step_iXX` Lemmas -/

private theorem step_rvc_gpr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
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
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag'⟩

private theorem step_i00 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 0#64) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i00) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 0 hpc (by decide) (by decide)
    0x1101#16 hhalf_00 (hrvc_true _ (by left; rfl)) i00 (dec16_all m board.misa).1
    (.Make_instruction_I (.ITYPE (0xfe0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0xfe0#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0xfe0#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x20#6 : BitVec 6).signExtend 64) = (0xfe0#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i02 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 2#64)
    (hwin : RAMWindow (s.reg 2#5 + 16#64) 8)
    (hal : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i02) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i02) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_02 (hrvc_true _ (by right; left; rfl))
  have himm1 : (0x010#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  have himm2 : ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 i02 1#5 2#5 0x010#12
    (by simpa only [himm1] using hwin) (by simpa only [himm1] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i02
    (dec16_all m board.misa).2.1 hret, hb', ?_⟩
  simpa only [cpuStep, himm1, himm2, ← store8Fun_eq_store64Mem] using hag'

private theorem step_i04 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 4#64)
    (hwin : RAMWindow (s.reg 2#5) 8)
    (hal : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i04) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_04 (hrvc_true _ (by right; right; left; rfl))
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
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 6#64) :
    ∃ m', stepScalar.run m = .ok (some i06) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i06) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 6 hpc (by decide) (by decide)
    0x862e#16 hhalf_06 (hrvc_true _ (by right; right; right; left; rfl)) i06
    (dec16_all m board.misa).2.2.2.1
    (.Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 0#5, .Regidx 12#5, .ADD))) 12#5 (s.reg 11#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 11#5 12#5)
  simpa only [cpuStep] using hs

private theorem step_i08 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 8#64) :
    ∃ m', stepScalar.run m = .ok (some i08) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i08) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_08 hbase_08
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 0x030#12 0#5 11#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 i08 11#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i08
    (dec32_all m board.privilege board.security).1 hret, hb', hag'⟩

private theorem step_i0c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 12#64) :
    ∃ m', stepScalar.run m = .ok (some i0c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0c) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_0c hbase_0c
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 0x00000#20
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 i0c 1#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i0c
    (dec32_all m board.privilege board.security).2.1 hret, hb', hag'⟩

private theorem step_i10 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 16#64)
    (ht2 : (s.reg 1#5 + (0x01c#12 : BitVec 12).signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i10) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i10) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_10 hbase_10
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s agree board 0x01c#12 1#5 1#5 ht2
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i10
    (dec32_all m board.privilege board.security).2.2.1 hret, hb', ?_⟩
  have hlsb := and_not_one_eq_self (s.reg 1#5 + (0x01c#12 : BitVec 12).signExtend 64) ht2
  simpa only [cpuStep, hlsb] using hag'

private theorem step_i14 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 20#64)
    (hwin : RAMWindow (s.reg 2#5) 8)
    (hal : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i14) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i14) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_14
      (hrvc_true _ (by right; right; right; right; left; rfl))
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
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 22#64) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i16) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 22 hpc (by decide) (by decide)
    0x4285#16 hhalf_16 (hrvc_true _ (by right; right; right; right; right; left; rfl)) i16
    (dec16_all m board.misa).2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x001#12, .Regidx 0#5, .Regidx 5#5, .ADDI))) 5#5 1#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x001#12 0#5 5#5 .ADDI)
  simpa only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = 1#64 from by decide] using hs

private theorem step_i18 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 24#64)
    (hwin : RAMWindow (s.reg 11#5) 1) :
    ∃ m', stepScalar.run m = .ok (some i18) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i18) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_18 hbase_18
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_byte m s agree board 11#5 5#5 0x000#12
    (by simpa only [himm, BitVec.add_zero] using hwin)
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i18
    (dec32_all m board.privilege board.security).2.2.2 hret, hb', hag'⟩

private theorem step_i1c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 28#64) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1c) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 28 hpc (by decide) (by decide)
    0x4501#16 hhalf_1c (hrvc_true _ (by right; right; right; right; right; right; left; rfl)) i1c
    (dec16_all m board.misa).2.2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x000#12, .Regidx 0#5, .Regidx 10#5, .ADDI))) 10#5 0#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x000#12 0#5 10#5 .ADDI)
  simpa only [cpuStep, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i1e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 30#64)
    (hwin : RAMWindow (s.reg 2#5 + 16#64) 8)
    (hal : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i1e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1e) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_1e
      (hrvc_true _ (by right; right; right; right; right; right; right; left; rfl))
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
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 32#64) :
    ∃ m', stepScalar.run m = .ok (some i20) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i20) := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 32 hpc (by decide) (by decide)
    0x6105#16 hhalf_20 (hrvc_true _ (by right; right; right; right; right; right; right; right; left; rfl)) i20
    (dec16_all m board.misa).2.2.2.2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x020#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0x020#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x020#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#4).signExtend 64 = (0x020#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i22 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base s.mem) (hpc : s.pc = base + 34#64)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i22) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_22
      (hrvc_true _ (by right; right; right; right; right; right; right; right; right; rfl))
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
    (lookup_setNextPC m _) hra2
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s agree board 2 i22
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) rfl
    (by simpa only [show (0#12 : BitVec 12) = 0#12 from rfl] using hexec)
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i22
    (dec16_all m board.misa).2.2.2.2.2.2.2.2.2 hret, hb', hag'⟩

/-! ## Section 7: Symbolic `cpuStep` Simplification & Stack/Image Helpers -/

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

private theorem cpuStep_i0c (s : CPU) :
    cpuStep s i0c = cpuPut (cpuAdvance s 4) 1#5 s.pc := by
  simp only [cpuStep, show ((0x00000#20 : BitVec 20) ++ 0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]

private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = cpuPut { s with pc := (s.reg 1#5 + 28#64) &&& (~~~1#64) } 1#5 (cpuAdvance s 4).pc := by
  simp only [cpuStep, show (0x01c#12 : BitVec 12).signExtend 64 = 28#64 from by decide]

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

private theorem shaCodeLoaded_of_caller (base : Addr) (mem : Lantern.Reference.Memory)
    (hload : CodeLoaded base mem) :
    Lantern.RISCV64.lantern_sha256_short.CodeLoaded (base + 40#64) mem := by
  intro j hj
  have hts : Lantern.RISCV64.lantern_sha256_short.textSize = 1408 := rfl
  have hj1408 : j < shaImageSize := by rw [sha_image_size_val]; rw [hts] at hj; exact hj
  have hadd : (base + 40#64) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (shaOffset + j) := by
    rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 shaOffset from rfl, bv_ofNat_add]
  have hlt : shaOffset + j < textSize := by rw [sha_offset_val, text_size_val, sha_image_size_val] at *; omega
  rw [hadd, hload (shaOffset + j) hlt, imageCodeBytes_sha j hj1408]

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

def mkShaEnv (e : Lantern.Proofs.RISCV64.Contract.Env) (m6 : SailMachine) (s6 : CPU) :
    Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := m6
    cpu := s6
    base := e.base + 40#64
    textBytes := Lantern.RISCV64.lantern_sha256_short.textSize
    entryOffset := 0
    bound := 624
    calleeName := fun a => if a == (e.base + 40#64) + 64#64 then "crypto_sha256" else ""
    view := StateAgrees ramWindowPred m6 s6
    board := ScalarBoard m6
    placed := RAMWindow (e.base + 40#64) Lantern.RISCV64.lantern_sha256_short.textSize
    imageRead := Lantern.RISCV64.lantern_sha256_short.CodeLoaded (e.base + 40#64) s6.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := Lantern.RISCV64.lantern_sha256_short.SailWalk (e.base + 40#64) ((e.base + 40#64) + 64#64) }

def preEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 32#64
  [ { pc := base + 0#64, sp := sp0, accesses := [], target := none },
    { pc := base + 2#64, sp := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none },
    { pc := base + 4#64, sp := sp1, accesses := [⟨true, sp1, 8⟩], target := none },
    { pc := base + 6#64, sp := sp1, accesses := [], target := none },
    { pc := base + 8#64, sp := sp1, accesses := [], target := none },
    { pc := base + 12#64, sp := sp1, accesses := [], target := none },
    { pc := base + 16#64, sp := sp1, accesses := [], target := some (base + 40#64) } ]

def postEvents (base sp0 aOut : Addr) : List Event :=
  let sp1 := sp0 - 32#64
  [ { pc := base + 20#64, sp := sp1, accesses := [⟨false, sp1, 8⟩], target := none },
    { pc := base + 22#64, sp := sp1, accesses := [], target := none },
    { pc := base + 24#64, sp := sp1, accesses := [⟨true, aOut, 1⟩], target := none },
    { pc := base + 28#64, sp := sp1, accesses := [], target := none },
    { pc := base + 30#64, sp := sp1, accesses := [⟨false, sp1 + 16#64, 8⟩], target := none },
    { pc := base + 32#64, sp := sp1, accesses := [], target := none },
    { pc := base + 34#64, sp := sp0, accesses := [], target := none } ]

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat :=
  14 + (17 + 6 * 48 + 2 * (Crypto.RISCV64.callCode 48).length)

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

private theorem calls_target_of_sha {e eSha : Lantern.Proofs.RISCV64.Contract.Env}
    {evs : List Event}
    (hfix : fixEnv e)
    (hfixSha : Lantern.RISCV64.lantern_sha256_short.fixEnv eSha)
    (hbaseSha : eSha.base = e.base + 40#64)
    (hcalls : ∀ c ∈ calls eSha evs, c ∈ shaShortSpec.callees) :
    calls e evs = calls eSha evs := by
  unfold calls
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    have hhd : ev.target.map e.calleeName = ev.target.map eSha.calleeName := by
      cases ht : ev.target with
      | none => rfl
      | some t =>
        have hmem : eSha.calleeName t ∈ calls eSha (ev :: tl) := by
          simp only [calls, List.mem_filterMap]
          exact ⟨ev, List.mem_cons_self, by simp [ht]⟩
        have hc := hcalls _ hmem
        simp only [shaShortSpec, Lantern.Reference.Sha256Short.spec, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rw [hfixSha.2.2.2.1, hbaseSha] at hc
        have ht_eq : (t == (e.base + 40#64) + 64#64) = true := by
          by_cases h : (t == (e.base + 40#64) + 64#64) = true
          · exact h
          · simp [h] at hc
        have ht_val : t = e.base + 104#64 := by
          rw [beq_iff_eq, BitVec.add_assoc, show (40#64 : Addr) + 64#64 = 104#64 from by decide] at ht_eq
          exact ht_eq
        have hne40 : t ≠ e.base + 40#64 := by
          rw [ht_val]
          intro heq
          bv_omega
        rw [hfix.2.2.2.1, hfixSha.2.2.2.1, hbaseSha]
        simp only [ht_val]
        have hne40' : ¬((e.base + 104#64 == e.base + 40#64) = true) := by
          rw [beq_iff_eq]; intro h; have : e.base + 104#64 = e.base + 40#64 := h; bv_omega
        have h104a : (e.base + 104#64 == e.base + 104#64) = true := beq_self_eq_true _
        have h104b : (e.base + 104#64 == (e.base + 40#64) + 64#64) = true := by
          rw [BitVec.add_assoc, show (40#64 : Addr) + 64#64 = 104#64 from by decide]; exact beq_self_eq_true _
        dsimp only [Option.map]; rw [ite_eq_right hne40', ite_eq_left h104a, ite_eq_left h104b]
    have htl : calls e tl = calls eSha tl := ih (fun c hc => by
      apply hcalls
      simp only [calls, List.mem_filterMap] at hc ⊢
      rcases hc with ⟨x, hx, hfx⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩)
    simp only [List.filterMap_cons, hhd]
    cases ev.target.map eSha.calleeName with
    | none => exact htl
    | some c => exact congrArg (c :: ·) htl

private theorem sailWalk_sha_stateAgrees {b sb : Addr}
    {mA mB : SailMachine} {sA sB : CPU} {evs : List Event}
    (hw : Lantern.RISCV64.lantern_sha256_short.SailWalk b sb mA sA mB sB evs) :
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
    SailWalk e.base (e.base + 40#64) m7 s7 mf sf evsTail →
    SailWalk e.base (e.base + 40#64) e.sail e.cpu mf sf (preEvents e.base (e.cpu.reg 2#5) ++ evsTail)
  hs7_pc : s7.pc = e.base + 40#64
  hs7_ra : s7.reg 1#5 = e.base + 20#64
  hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 32#64
  hs7_a0 : s7.reg 10#5 = addr a.kzg_commitment
  hs7_a1 : s7.reg 11#5 = 48#64
  hs7_a2 : s7.reg 12#5 = addr a.out
  hs7_pres : ∀ r, r ≠ 1#5 → r ≠ 2#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → s7.reg r = e.cpu.reg r
  hs7_slot0 : read64Mem s7.mem (e.cpu.reg 2#5 - 32#64) = addr a.out
  hs7_slot16 : read64Mem s7.mem ((e.cpu.reg 2#5 - 32#64) + 16#64) = e.cpu.reg 1#5
  hs7_sha_load : Lantern.RISCV64.lantern_sha256_short.CodeLoaded (e.base + 40#64) s7.mem
  hs7_mem_out : ∀ p, ¬Within (e.cpu.reg 2#5 - 32#64).toNat 32 p → s7.mem p = e.cpu.mem p
  hs7_load : CodeLoaded e.base s7.mem

private theorem run_pre_call {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hadm : machine.admissible e m a) :
    Nonempty (PreCallResult e m a) := by
  rcases hadm with ⟨hfix, hadm⟩
  rcases hfix with ⟨hentOff, htext, hbase8, hcn, hboardEq, hviewEq, hplacedEq, himgEq, hcrEq, hcwEq, hexecEq⟩
  have hboard0 : ScalarBoard e.sail := hboardEq ▸ hadm.board
  have hplaced0 : RAMWindow e.base textSize := hplacedEq ▸ hadm.placed
  have hag0 : StateAgrees ramWindowPred e.sail e.cpu := hviewEq ▸ hadm.view
  have hload0 : CodeLoaded e.base e.cpu.mem := himgEq ▸ hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + 0#64 := by simpa [hentOff] using hadm.pc
  have hbound : e.bound = 656 := hadm.stackBound
  have hsp_align : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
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
  have hnoWrap : e.base.toNat + textSize ≤ 2 ^ 64 := hplaced0.noWrap
  have hsha_ne : ∀ off < 40, e.base + BitVec.ofNat 64 off ≠ e.base + 40#64 := by
    intro off hoff heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by rw [text_size_val] at hnoWrap; omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by rw [text_size_val] at hnoWrap; omega)] at h1
    omega
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 32#64
  have ⟨hsp0_ge, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have hsp1_win : RAMWindow sp1 32 := by
    have hlo : sp0 - 656#64 + 624#64 = sp1 := by dsimp only [sp1]; bv_omega
    rw [← hlo]
    exact hstkRam.offset (k := 624) (size := 32) (by omega)
  have hsp1_ram0 : RAMWindow sp1 8 := by simpa using hsp1_win.offset (k := 0) (size := 8) (by omega)
  have hsp1_ram16 : RAMWindow (sp1 + 16#64) 8 := hsp1_win.offset (k := 16) (size := 8) (by omega)
  have hsp1_al8 : sp1.toNat % 8 = 0 := by rw [hsp1_nat]; omega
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
  have hs1_pc : s1.pc = e.base + 2#64 := by rw [hs1_eq, cpuStep_i00]; simp [cpuPut, cpuAdvance, hpc0]
  have hs1_sp : s1.reg 2#5 = sp1 := by rw [hs1_eq, cpuStep_i00, cpuPut_reg_eq _ (by decide)]
  have hs1_reg {r : Reg} (hr2 : r ≠ 2#5) : s1.reg r = e.cpu.reg r := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i00, cpuPut_mem, cpuAdvance_mem]
  have hs1_load : CodeLoaded e.base s1.mem := by rw [hs1_mem]; exact hload0
  have hev0 : mkEvent e.cpu i00 = { pc := e.base + 0#64, sp := sp0, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hpc0]; rfl

  -- 1. i02 @ +2 (sd ra, 16(sp))
  have hs1_win16 : RAMWindow (s1.reg 2#5 + 16#64) 8 := by rw [hs1_sp]; exact hsp1_ram16
  have hs1_al16 : (s1.reg 2#5 + 16#64).toNat % 8 = 0 := by rw [hs1_sp]; exact hsp1_16_al8
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_i02 hb1 hag1 hplaced0 hbase8 hs1_load hs1_pc hs1_win16 hs1_al16
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 4#64 := by rw [hs2_eq, cpuStep_i02]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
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
  have hs2_load : CodeLoaded e.base s2.mem := fun j hj => by
    have hj' : j < 1448 := by rw [← text_size_val]; exact hj
    rw [hs2_mem_out _ (fun hw => (hadm.stackApart _ (hstk_32 _ hw)).1 (by
      unfold image Within; rw [htext]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by rw [text_size_val] at hnoWrap; omega)]
      omega))]
    exact hload0 j hj
  have hev1 : mkEvent s1 i02 =
      { pc := e.base + 2#64, sp := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs1_pc, hs1_sp]; rfl

  -- 2. i04 @ +4 (sd a1, 0(sp))
  have hs2_win0 : RAMWindow (s2.reg 2#5) 8 := by rw [hs2_sp]; exact hsp1_ram0
  have hs2_al0 : (s2.reg 2#5).toNat % 8 = 0 := by rw [hs2_sp]; exact hsp1_al8
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_i04 hb2 hag2 hplaced0 hbase8 hs2_load hs2_pc hs2_win0 hs2_al0
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i04 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 6#64 := by rw [hs3_eq, cpuStep_i04]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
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
  have hs3_load : CodeLoaded e.base s3.mem := fun j hj => by
    have hj' : j < 1448 := by rw [← text_size_val]; exact hj
    rw [hs3_mem_out _ (fun hw => (hadm.stackApart _ (hstk_32 _ hw)).1 (by
      unfold image Within; rw [htext]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by rw [text_size_val] at hnoWrap; omega)]
      omega))]
    exact hload0 j hj
  have hev2 : mkEvent s2 i04 =
      { pc := e.base + 4#64, sp := sp1, accesses := [⟨true, sp1, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs2_pc, hs2_sp,
      show BitVec.zeroExtend 64 (0#6 +++ 0#3) = 0#64 from by decide, BitVec.add_zero]

  -- 3. i06 @ +6 (mv a2, a1)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_i06 hb3 hag3 hplaced0 hbase8 hs3_load hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i06 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 8#64 := by rw [hs4_eq, cpuStep_i06]; simp [cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_a2 : s4.reg 12#5 = addr a.out := by
    rw [hs4_eq, cpuStep_i06, cpuPut_reg_eq _ (by decide), hs3_reg, hs2_reg, hs1_reg (by decide), ha1]
  have hs4_reg {r : Reg} (hr : r ≠ 12#5) : s4.reg r = s3.reg r := by
    rw [hs4_eq, cpuStep_i06, cpuPut_reg_ne _ 12#5 r hr]; rfl
  have hs4_sp : s4.reg 2#5 = sp1 := (hs4_reg (by decide)).trans hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq, cpuStep_i06, cpuPut_mem, cpuAdvance_mem]
  have hs4_load : CodeLoaded e.base s4.mem := by rw [hs4_mem]; exact hs3_load
  have hev3 : mkEvent s3 i06 = { pc := e.base + 6#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs3_pc, hs3_sp]

  -- 4. i08 @ +8 (li a1, 48)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_i08 hb4 hag4 hplaced0 hbase8 hs4_load hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i08 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 12#64 := by rw [hs5_eq, cpuStep_i08]; simp [cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_a1 : s5.reg 11#5 = 48#64 := by rw [hs5_eq, cpuStep_i08, cpuPut_reg_eq _ (by decide)]
  have hs5_reg {r : Reg} (hr : r ≠ 11#5) : s5.reg r = s4.reg r := by
    rw [hs5_eq, cpuStep_i08, cpuPut_reg_ne _ 11#5 r hr]; rfl
  have hs5_sp : s5.reg 2#5 = sp1 := (hs5_reg (by decide)).trans hs4_sp
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq, cpuStep_i08, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_load : CodeLoaded e.base s5.mem := by rw [hs5_mem]; exact hs3_load
  have hev4 : mkEvent s4 i08 = { pc := e.base + 8#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs4_pc, hs4_sp]

  -- 5. i0c @ +12 (auipc ra, 0)
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_i0c hb5 hag5 hplaced0 hbase8 hs5_load hs5_pc
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i0c := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + 16#64 := by rw [hs6_eq, cpuStep_i0c]; simp [cpuPut, cpuAdvance, hs5_pc, BitVec.add_assoc]
  have hs6_ra : s6.reg 1#5 = e.base + 12#64 := by rw [hs6_eq, cpuStep_i0c, cpuPut_reg_eq _ (by decide), hs5_pc]
  have hs6_reg {r : Reg} (hr : r ≠ 1#5) : s6.reg r = s5.reg r := by
    rw [hs6_eq, cpuStep_i0c, cpuPut_reg_ne _ 1#5 r hr]; rfl
  have hs6_sp : s6.reg 2#5 = sp1 := (hs6_reg (by decide)).trans hs5_sp
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_eq, cpuStep_i0c, cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hs6_load : CodeLoaded e.base s6.mem := by rw [hs6_mem]; exact hs3_load
  have hev5 : mkEvent s5 i0c = { pc := e.base + 12#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs5_pc, hs5_sp]

  -- 6. i10 @ +16 (jalr ra, 28(ra))
  have hs6_tgt_eq : s6.reg 1#5 + (0x01c#12 : BitVec 12).signExtend 64 = e.base + 40#64 := by
    rw [hs6_ra, show (0x01c#12 : BitVec 12).signExtend 64 = 28#64 from by decide, BitVec.add_assoc]; rfl
  have hs6_tgt_mod2 : (s6.reg 1#5 + (0x01c#12 : BitVec 12).signExtend 64).toNat % 2 = 0 := by
    rw [hs6_tgt_eq]; exact pc_mod2_at hplaced0 hbase8 (by rw [text_size_val]; omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_i10 hb6 hag6 hplaced0 hbase8 hs6_load hs6_pc hs6_tgt_mod2
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i10 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + 40#64 := by
    have h40_m2 : (e.base + 40#64).toNat % 2 = 0 :=
      pc_mod2_at hplaced0 hbase8 (by rw [text_size_val]; omega) (by decide)
    rw [hs7_eq, cpuStep_i10]
    simp only [cpuPut_pc, show (28#64 : BitVec 64) = (0x01c#12 : BitVec 12).signExtend 64 from by decide,
      hs6_tgt_eq, and_not_one_eq_self _ h40_m2]
  have hs7_ra : s7.reg 1#5 = e.base + 20#64 := by
    rw [hs7_eq, cpuStep_i10, cpuPut_reg_eq _ (by decide)]
    simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
  have hs7_sp : s7.reg 2#5 = sp1 := by
    rw [hs7_eq, cpuStep_i10, cpuPut_reg_ne _ 1#5 2#5 (by decide)]; exact hs6_sp
  have hs7_a0 : s7.reg 10#5 = addr a.kzg_commitment := by
    rw [hs7_eq, cpuStep_i10, cpuPut_reg_ne _ 1#5 10#5 (by decide)]
    exact (hs6_reg (by decide)).trans <| (hs5_reg (by decide)).trans <| (hs4_reg (by decide)).trans <|
      (hs3_reg 10#5).trans <| (hs2_reg 10#5).trans <| (hs1_reg (by decide)).trans ha0
  have hs7_a1 : s7.reg 11#5 = 48#64 := by
    rw [hs7_eq, cpuStep_i10, cpuPut_reg_ne _ 1#5 11#5 (by decide)]
    exact (hs6_reg (by decide)).trans hs5_a1
  have hs7_a2 : s7.reg 12#5 = addr a.out := by
    rw [hs7_eq, cpuStep_i10, cpuPut_reg_ne _ 1#5 12#5 (by decide)]
    exact (hs6_reg (by decide)).trans <| (hs5_reg (by decide)).trans hs4_a2
  have hs7_pres : ∀ r, r ≠ 1#5 → r ≠ 2#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → s7.reg r = e.cpu.reg r := by
    intro r hr1 hr2 hr10 hr11 hr12
    rw [hs7_eq, cpuStep_i10, cpuPut_reg_ne _ 1#5 r hr1]
    exact (hs6_reg hr1).trans <| (hs5_reg hr11).trans <| (hs4_reg hr12).trans <|
      (hs3_reg r).trans <| (hs2_reg r).trans (hs1_reg hr2)
  have hs7_mem : s7.mem = s3.mem := by rw [hs7_eq, cpuStep_i10, cpuPut_mem, hs6_mem]
  have hs7_sha_load : Lantern.RISCV64.lantern_sha256_short.CodeLoaded (e.base + 40#64) s7.mem := by
    rw [hs7_mem]; exact shaCodeLoaded_of_caller e.base s3.mem hs3_load
  have hs7_mem_out : ∀ p, ¬Within sp1.toNat 32 p → s7.mem p = e.cpu.mem p := by
    intro p hp; rw [hs7_mem]; exact hs3_mem_out p hp
  have hs7_load : CodeLoaded e.base s7.mem := by rw [hs7_mem]; exact hs3_load
  have hev6 : mkEvent s6 i10 =
      { pc := e.base + 16#64, sp := sp1, accesses := [], target := some (e.base + 40#64) } := by
    have htgt_mask : (s6.reg 1#5 + BitVec.signExtend 64 28#12) &&& ~~~1#64 = e.base + 40#64 := by
      rw [hs6_tgt_eq, and_not_one_eq_self _ (pc_mod2_at hplaced0 hbase8 (by rw [text_size_val]; omega) (by decide))]
    simp only [mkEvent, instrAccesses, hs6_pc, hs6_sp, htgt_mask]
  have hwPre : ∀ mf sf evsTail,
      SailWalk e.base (e.base + 40#64) m7 s7 mf sf evsTail →
      SailWalk e.base (e.base + 40#64) e.sail e.cpu mf sf (preEvents e.base (e.cpu.reg 2#5) ++ evsTail) := by
    intro mf sf evsTail wSha
    have w6 := SailWalk.step' (by rw [hs6_pc]; exact hsha_ne 16 (by omega)) hs7 (by decide) hs7_eq hag7 wSha
    have w5 := SailWalk.step' (by rw [hs5_pc]; exact hsha_ne 12 (by omega)) hs6 (by decide) hs6_eq hag6 w6
    have w4 := SailWalk.step' (by rw [hs4_pc]; exact hsha_ne 8 (by omega)) hs5 (by decide) hs5_eq hag5 w5
    have w3 := SailWalk.step' (by rw [hs3_pc]; exact hsha_ne 6 (by omega)) hs4 (by decide) hs4_eq hag4 w4
    have w2 := SailWalk.step' (by rw [hs2_pc]; exact hsha_ne 4 (by omega)) hs3 (by decide) hs3_eq hag3 w3
    have w1 := SailWalk.step' (by rw [hs1_pc]; exact hsha_ne 2 (by omega)) hs2 (by decide) hs2_eq hag2 w2
    have w0 := SailWalk.step' (by rw [hpc0]; simp) hs1 (by decide) hs1_eq hag1 w1
    have hpre_eq : [mkEvent e.cpu i00, mkEvent s1 i02, mkEvent s2 i04, mkEvent s3 i06,
        mkEvent s4 i08, mkEvent s5 i0c, mkEvent s6 i10] = preEvents e.base (e.cpu.reg 2#5) := by
      rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6]; rfl
    rwa [← hpre_eq]
  exact ⟨⟨m7, s7, hb7, hag7, hwPre, hs7_pc, hs7_ra, hs7_sp, hs7_a0, hs7_a1, hs7_a2, hs7_pres,
    by rw [hs7_mem]; exact hs3_mem_slot0, by rw [hs7_mem]; exact hs3_mem_slot16,
    hs7_sha_load, hs7_mem_out, hs7_load⟩⟩

private structure PostCallResult (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) (mSha : SailMachine) (fSha : CPU) where
  fSail : SailMachine
  fCpu : CPU
  hwPost : SailWalk e.base (e.base + 40#64) mSha fSha fSail fCpu
    (postEvents e.base (e.cpu.reg 2#5) (addr a.out))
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
    (hs7_load : CodeLoaded e.base s7.mem)
    (hs7_slot0 : read64Mem s7.mem (e.cpu.reg 2#5 - 32#64) = addr a.out)
    (hs7_slot16 : read64Mem s7.mem ((e.cpu.reg 2#5 - 32#64) + 16#64) = e.cpu.reg 1#5)
    (hfsha_pc : fSha.pc = e.base + 20#64)
    (hfsha_pres : ∀ r ∈ lp64dPreservedRegs, fSha.reg (BitVec.ofNat 5 r) = s7.reg (BitVec.ofNat 5 r))
    (hfsha_dig_m : HoldsBytes fSha.mem a.out (Sha256Short.sha256Digest m { bytes := a.kzg_commitment, n := 48, digest := a.out }))
    (hfsha_out : ∀ p, ¬Within a.out 32 p → ¬stack (mkShaEnv e mSha s7) p → fSha.mem p = s7.mem p) :
    Nonempty (PostCallResult e m a mSha fSha) := by
  rcases hadm with ⟨hfix, hadm⟩
  rcases hfix with ⟨_, htext, hbase8, _, _, _, hplacedEq, _, _, hcwEq, _⟩
  have hplaced0 : RAMWindow e.base textSize := hplacedEq ▸ hadm.placed
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hbound : e.bound = 656 := hadm.stackBound
  have hnoWrap : e.base.toNat + textSize ≤ 2 ^ 64 := hplaced0.noWrap
  have hsha_ne : ∀ off < 40, e.base + BitVec.ofNat 64 off ≠ e.base + 40#64 := by
    intro off hoff heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by rw [text_size_val] at hnoWrap; omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by rw [text_size_val] at hnoWrap; omega)] at h1
    omega
  have hstkBounds : 0x80000000 + 656 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm.stackRAM
    change 0x80000000 + 656 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  have hstkRam : RAMWindow (e.cpu.reg 2#5 - 656#64) 656 := stackRAM_of_adm hstkBounds
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 32#64
  have ⟨hsp0_ge, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have hsp1_win : RAMWindow sp1 32 := by
    have hlo : sp0 - 656#64 + 624#64 = sp1 := by dsimp only [sp1]; bv_omega
    rw [← hlo]
    exact hstkRam.offset (k := 624) (size := 32) (by omega)
  have hsp1_ram0 : RAMWindow sp1 8 := by simpa using hsp1_win.offset (k := 0) (size := 8) (by omega)
  have hsp1_ram16 : RAMWindow (sp1 + 16#64) 8 := hsp1_win.offset (k := 16) (size := 8) (by omega)
  have hal : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm.spAligned
  have hsp1_al8 : sp1.toNat % 8 = 0 := by rw [hsp1_nat]; omega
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
  have hfsha_load : CodeLoaded e.base fSha.mem := fun j hj => by
    have hj' : j < 1448 := by rw [← text_size_val]; exact hj
    have him : image e (e.base + BitVec.ofNat 64 j) := by
      unfold image Within; rw [htext]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by rw [text_size_val] at hnoWrap; omega)]
      omega
    rw [hfsha_out _ (fun hw => hadm.dataApart _ hw him) (fun hs => (hadm.stackApart _ (heSha_stk_sub _ hs)).1 him)]
    exact hs7_load j hj

  -- 7. i14 @ +20 (c.ld a1, 0(sp))
  have hfsha_win0 : RAMWindow (fSha.reg 2#5) 8 := by rw [hfsha_sp]; exact hsp1_ram0
  have hfsha_al0 : (fSha.reg 2#5).toNat % 8 = 0 := by rw [hfsha_sp]; exact hsp1_al8
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_i14 hbSha hagSha hplaced0 hbase8 hfsha_load hfsha_pc hfsha_win0 hfsha_al0
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep fSha i14 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.base + 22#64 := by rw [hs8_eq, cpuStep_i14]; simp [cpuPut, cpuAdvance, hfsha_pc, BitVec.add_assoc]
  have hs8_a1 : s8.reg 11#5 = addr a.out := by rw [hs8_eq, cpuStep_i14, cpuPut_reg_eq _ (by decide), hfsha_sp, hfsha_slot0]
  have hs8_reg {r : Reg} (hr : r ≠ 11#5) : s8.reg r = fSha.reg r := by
    rw [hs8_eq, cpuStep_i14, cpuPut_reg_ne _ 11#5 r hr]; rfl
  have hs8_sp : s8.reg 2#5 = sp1 := (hs8_reg (by decide)).trans hfsha_sp
  have hs8_mem : s8.mem = fSha.mem := by rw [hs8_eq, cpuStep_i14, cpuPut_mem, cpuAdvance_mem]
  have hs8_load : CodeLoaded e.base s8.mem := by rw [hs8_mem]; exact hfsha_load
  have hev7 : mkEvent fSha i14 =
      { pc := e.base + 20#64, sp := sp1, accesses := [⟨false, sp1, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hfsha_pc, hfsha_sp,
      show BitVec.zeroExtend 64 (0#6 +++ 0#3) = 0#64 from by decide, BitVec.add_zero]

  -- 8. i16 @ +22 (c.li t0, 1)
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_i16 hb8 hag8 hplaced0 hbase8 hs8_load hs8_pc
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i16 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = e.base + 24#64 := by rw [hs9_eq, cpuStep_i16]; simp [cpuPut, cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_t0 : s9.reg 5#5 = 1#64 := by rw [hs9_eq, cpuStep_i16, cpuPut_reg_eq _ (by decide)]
  have hs9_reg {r : Reg} (hr : r ≠ 5#5) : s9.reg r = s8.reg r := by
    rw [hs9_eq, cpuStep_i16, cpuPut_reg_ne _ 5#5 r hr]; rfl
  have hs9_sp : s9.reg 2#5 = sp1 := (hs9_reg (by decide)).trans hs8_sp
  have hs9_a1 : s9.reg 11#5 = addr a.out := (hs9_reg (by decide)).trans hs8_a1
  have hs9_mem : s9.mem = fSha.mem := by rw [hs9_eq, cpuStep_i16, cpuPut_mem, cpuAdvance_mem, hs8_mem]
  have hs9_load : CodeLoaded e.base s9.mem := by rw [hs9_mem]; exact hfsha_load
  have hev8 : mkEvent s8 i16 = { pc := e.base + 22#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs8_pc, hs8_sp]

  -- 9. i18 @ +24 (sb t0, 0(a1))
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
  have hs10_pc : s10.pc = e.base + 28#64 := by rw [hs10_eq, cpuStep_i18]; simp [cpuAdvance, hs9_pc, BitVec.add_assoc]
  have hs10_reg (r : Reg) : s10.reg r = s9.reg r := by rw [hs10_eq, cpuStep_i18]; rfl
  have hs10_sp : s10.reg 2#5 = sp1 := (hs10_reg 2#5).trans hs9_sp
  have hs10_mem_eq : s10.mem = writeMem1 fSha.mem (addr a.out) 1#8 := by
    rw [hs10_eq, cpuStep_i18, hs9_a1, hs9_t0, hs9_mem]; rfl
  have hs10_load : CodeLoaded e.base s10.mem := fun j hj => by
    have hj' : j < 1448 := by rw [← text_size_val]; exact hj
    rw [hs10_mem_eq, writeMem1_outside _ _ _ _ (fun heq => by
      have him : image e (e.base + BitVec.ofNat 64 j) := by
        unfold image Within; rw [htext]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by rw [text_size_val] at hnoWrap; omega)]
        omega
      rw [← heq] at hOut_in
      exact hadm.dataApart _ hOut_in him)]
    exact hfsha_load j hj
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
      { pc := e.base + 24#64, sp := sp1, accesses := [⟨true, addr a.out, 1⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs9_pc, hs9_sp, hs9_a1,
      show BitVec.signExtend 64 0#12 = 0#64 from by decide, BitVec.add_zero]; rfl

  -- 10. i1c @ +28 (c.li a0, 0)
  obtain ⟨m11, hs11, hb11, hag11⟩ := step_i1c hb10 hag10 hplaced0 hbase8 hs10_load hs10_pc
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep s10 i1c := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hs11_pc : s11.pc = e.base + 30#64 := by rw [hs11_eq, cpuStep_i1c]; simp [cpuPut, cpuAdvance, hs10_pc, BitVec.add_assoc]
  have hs11_a0 : s11.reg 10#5 = 0#64 := by rw [hs11_eq, cpuStep_i1c, cpuPut_reg_eq _ (by decide)]
  have hs11_reg {r : Reg} (hr : r ≠ 10#5) : s11.reg r = s10.reg r := by
    rw [hs11_eq, cpuStep_i1c, cpuPut_reg_ne _ 10#5 r hr]; rfl
  have hs11_sp : s11.reg 2#5 = sp1 := (hs11_reg (by decide)).trans hs10_sp
  have hs11_mem : s11.mem = s10.mem := by rw [hs11_eq, cpuStep_i1c, cpuPut_mem, cpuAdvance_mem]
  have hs11_load : CodeLoaded e.base s11.mem := by rw [hs11_mem]; exact hs10_load
  have hev10 : mkEvent s10 i1c = { pc := e.base + 28#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs10_pc, hs10_sp]

  -- 11. i1e @ +30 (c.ld ra, 16(sp))
  have hs11_win16 : RAMWindow (s11.reg 2#5 + 16#64) 8 := by rw [hs11_sp]; exact hsp1_ram16
  have hs11_al16 : (s11.reg 2#5 + 16#64).toNat % 8 = 0 := by rw [hs11_sp]; exact hsp1_16_al8
  obtain ⟨m12, hs12, hb12, hag12⟩ := step_i1e hb11 hag11 hplaced0 hbase8 hs11_load hs11_pc hs11_win16 hs11_al16
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = cpuStep s11 i1e := ⟨_, rfl⟩
  rw [← hs12_eq] at hag12
  have hs12_pc : s12.pc = e.base + 32#64 := by rw [hs12_eq, cpuStep_i1e]; simp [cpuPut, cpuAdvance, hs11_pc, BitVec.add_assoc]
  have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs12_eq, cpuStep_i1e, cpuPut_reg_eq _ (by decide), hs11_sp, hs11_mem, hs10_slot16]
  have hs12_reg {r : Reg} (hr : r ≠ 1#5) : s12.reg r = s11.reg r := by
    rw [hs12_eq, cpuStep_i1e, cpuPut_reg_ne _ 1#5 r hr]; rfl
  have hs12_sp : s12.reg 2#5 = sp1 := (hs12_reg (by decide)).trans hs11_sp
  have hs12_mem : s12.mem = s10.mem := by rw [hs12_eq, cpuStep_i1e, cpuPut_mem, cpuAdvance_mem, hs11_mem]
  have hs12_load : CodeLoaded e.base s12.mem := by rw [hs12_mem]; exact hs10_load
  have hev11 : mkEvent s11 i1e =
      { pc := e.base + 30#64, sp := sp1, accesses := [⟨false, sp1 + 16#64, 8⟩], target := none } := by
    simp only [mkEvent, instrAccesses, hs11_pc, hs11_sp,
      show ((2#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from by decide]

  -- 12. i20 @ +32 (c.addi16sp 32)
  obtain ⟨m13, hs13, hb13, hag13⟩ := step_i20 hb12 hag12 hplaced0 hbase8 hs12_load hs12_pc
  obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = cpuStep s12 i20 := ⟨_, rfl⟩
  rw [← hs13_eq] at hag13
  have hs13_pc : s13.pc = e.base + 34#64 := by rw [hs13_eq, cpuStep_i20]; simp [cpuPut, cpuAdvance, hs12_pc, BitVec.add_assoc]
  have hs13_sp : s13.reg 2#5 = sp0 := by
    rw [hs13_eq, cpuStep_i20, cpuPut_reg_eq _ (by decide), hs12_sp]
    dsimp only [sp1]; exact BitVec.sub_add_cancel sp0 32#64
  have hs13_reg {r : Reg} (hr : r ≠ 2#5) : s13.reg r = s12.reg r := by
    rw [hs13_eq, cpuStep_i20, cpuPut_reg_ne _ 2#5 r hr]; rfl
  have hs13_mem : s13.mem = s10.mem := by rw [hs13_eq, cpuStep_i20, cpuPut_mem, cpuAdvance_mem, hs12_mem]
  have hs13_load : CodeLoaded e.base s13.mem := by rw [hs13_mem]; exact hs10_load
  have hev12 : mkEvent s12 i20 = { pc := e.base + 32#64, sp := sp1, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs12_pc, hs12_sp]

  -- 13. i22 @ +34 (c.jr ra)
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
  have hev13 : mkEvent s13 i22 = { pc := e.base + 34#64, sp := sp0, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs13_pc, hs13_sp]

  have w13 : SailWalk e.base (e.base + 40#64) m13 s13 fSail fCpu [mkEvent s13 i22] :=
    SailWalk.last' (by rw [hs13_pc]; exact hsha_ne 34 (by omega)) hs14 rfl hf_eq hag14
  have w12 := SailWalk.step' (by rw [hs12_pc]; exact hsha_ne 32 (by omega)) hs13 (by decide) hs13_eq hag13 w13
  have w11 := SailWalk.step' (by rw [hs11_pc]; exact hsha_ne 30 (by omega)) hs12 (by decide) hs12_eq hag12 w12
  have w10 := SailWalk.step' (by rw [hs10_pc]; exact hsha_ne 28 (by omega)) hs11 (by decide) hs11_eq hag11 w11
  have w9  := SailWalk.step' (by rw [hs9_pc]; exact hsha_ne 24 (by omega)) hs10 (by decide) hs10_eq hag10 w10
  have w8  := SailWalk.step' (by rw [hs8_pc]; exact hsha_ne 22 (by omega)) hs9 (by decide) hs9_eq hag9 w9
  have w7  := SailWalk.step' (by rw [hfsha_pc]; exact hsha_ne 20 (by omega)) hs8 (by decide) hs8_eq hag8 w8
  have hpost_eq : [mkEvent fSha i14, mkEvent s8 i16, mkEvent s9 i18, mkEvent s10 i1c,
      mkEvent s11 i1e, mkEvent s12 i20, mkEvent s13 i22] = postEvents e.base (e.cpu.reg 2#5) (addr a.out) := by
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
  hwAll : SailWalk e.base (e.base + 40#64) e.sail e.cpu fSail fCpu
    (preEvents e.base (e.cpu.reg 2#5) ++ (evsSha ++ postEvents e.base (e.cpu.reg 2#5) (addr a.out)))
  hShaEnt : shaShortSpec.entry s7.mem { bytes := a.kzg_commitment, n := 48, digest := a.out }
  hShaAdm : Lantern.RISCV64.lantern_sha256_short.machine.admissible (mkShaEnv e m7 s7) s7.mem
    { bytes := a.kzg_commitment, n := 48, digest := a.out }
  hShaExec : Lantern.RISCV64.lantern_sha256_short.machine.exec (mkShaEnv e m7 s7) ⟨mSha, fSha⟩
    (Lantern.Proofs.RISCV64.Contract.project (mkShaEnv e m7 s7) fSha evsSha)
  hGuarSha : shaShortSpec.Guarantees .riscv64 Lantern.RISCV64.lantern_sha256_short.stepBound
    (Lantern.Proofs.RISCV64.Contract.stack (mkShaEnv e m7 s7)) s7.mem
    { bytes := a.kzg_commitment, n := 48, digest := a.out }
    (Lantern.Proofs.RISCV64.Contract.project (mkShaEnv e m7 s7) fSha evsSha)
  hFixSha : Lantern.RISCV64.lantern_sha256_short.fixEnv (mkShaEnv e m7 s7)
  hs7_pc : s7.pc = e.base + 40#64
  hs7_ra : s7.reg 1#5 = e.base + 20#64
  hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 32#64
  hs7_a0 : s7.reg 10#5 = addr a.kzg_commitment
  hs7_a1 : s7.reg 11#5 = 48#64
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
  have hplaced0 : RAMWindow e.base textSize := hfix.2.2.2.2.2.2.1 ▸ hadm0.placed
  have hnoWrap : e.base.toNat + textSize ≤ 2 ^ 64 := hplaced0.noWrap
  have hstkBounds : 0x80000000 + 656 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have h := hadm0.stackRAM
    change 0x80000000 + 656 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at h
    simpa [show (2 : Reg) = 2#5 from rfl] using h
  let sp0 := e.cpu.reg 2#5
  let sp1 := sp0 - 32#64
  have ⟨hsp0_ge, hsp1_nat⟩ := stack_ge_bound hstkBounds
  have hsp1_al16 : sp1.toNat % 16 = 0 := by
    have hal : (e.cpu.reg 2#5).toNat % 16 = 0 := hadm0.spAligned
    rw [hsp1_nat]; omega
  have hstk_32 : ∀ p, Within sp1.toNat 32 p → stack e p := by
    intro p hp; unfold Within at hp; unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat; dsimp only [sp0] at *; rw [hsp1_nat] at hp; omega

  let shaArgs : ShaShortArgs := { bytes := a.kzg_commitment, n := 48, digest := a.out }
  let eSha := mkShaEnv e pre.m7 pre.s7
  have hShaEnt : shaShortSpec.entry pre.s7.mem shaArgs := sha256Short_entry pre.s7.mem a hent
  have h40_lt : e.base.toNat + 40 < 2 ^ 64 := by rw [text_size_val] at hnoWrap; omega
  have heSha_base8 : eSha.base.toNat % 8 = 0 := by
    dsimp only [eSha, mkShaEnv]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (40 : Nat) < 2 ^ 64),
      Nat.mod_eq_of_lt h40_lt]
    have hbase8 : e.base.toNat % 8 = 0 := hfix.2.2.1; omega
  have heSha_placed : RAMWindow eSha.base Lantern.RISCV64.lantern_sha256_short.textSize := by
    dsimp only [eSha, mkShaEnv]; change RAMWindow (e.base + 40#64) 1408
    exact hplaced0.offset (k := 40) (size := 1408) (by rw [text_size_val])
  have heSha_stk_sub : ∀ p, stack eSha p → stack e p := by
    intro p hp; unfold stack at hp
    change (pre.s7.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (pre.s7.reg 2#5).toNat at hp
    rw [pre.hs7_sp] at hp; unfold stack; rw [hbound, show (2 : Reg) = 2#5 from rfl]
    change sp0.toNat - 656 ≤ p.toNat ∧ p.toNat < sp0.toNat
    rw [hsp1_nat, Nat.sub_sub] at hp
    exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.sub_le _ _)⟩
  have heSha_img_sub : ∀ p, image eSha p → image e p := by
    intro p hp; unfold image at hp
    change Within (e.base + 40#64).toNat 1408 p at hp; unfold Within at hp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (40 : Nat) < 2 ^ 64),
      Nat.mod_eq_of_lt h40_lt] at hp
    unfold image Within; rw [hfix.2.1, text_size_val]; omega
  have heSha_fix : Lantern.RISCV64.lantern_sha256_short.fixEnv eSha :=
    ⟨rfl, rfl, heSha_base8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hShaAdm : Lantern.RISCV64.lantern_sha256_short.machine.admissible eSha pre.s7.mem shaArgs := by
    refine ⟨heSha_fix, ?_⟩
    refine
      { board := pre.hb7
        view := pre.hag7
        placed := heSha_placed
        imageRead := pre.hs7_sha_load
        memory := fun _ => rfl
        pc := by dsimp only [eSha, mkShaEnv]; rw [pre.hs7_pc, BitVec.add_zero]
        argCount := by simp [Lantern.Reference.Sha256Short.argsList]
        argRegs := fun i hi => by
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            change i < [shaArgs.bytes, shaArgs.n, shaArgs.digest].length at hi
            simp only [List.length_cons, List.length_nil] at hi; omega
          dsimp only [eSha, mkShaEnv, Lantern.Reference.Sha256Short.argsList, shaArgs]
          rcases hi3 with rfl | rfl | rfl
          · exact pre.hs7_a0
          · exact pre.hs7_a1
          · exact pre.hs7_a2
        argFit := fun x hx => by
          simp only [Lantern.Reference.Sha256Short.argsList, shaArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hadm0.argFit a.kzg_commitment (by simp [argsList, KzgCommitmentToVersionedHash.argsList])
          · decide
          · exact hadm0.argFit a.out (by simp [argsList, KzgCommitmentToVersionedHash.argsList])
        spAligned := by change (pre.s7.reg 2#5).toNat % 16 = 0; rw [pre.hs7_sp]; exact hsp1_al16
        stackBound := rfl
        stackRAM := by
          dsimp only [eSha, mkShaEnv]
          change 0x80000000 + 624 ≤ (pre.s7.reg 2#5).toNat ∧ (pre.s7.reg 2#5).toNat ≤ 0x100000000
          rw [pre.hs7_sp, hsp1_nat]; omega
        raEven := by
          change (pre.s7.reg 1#5).toNat % 2 = 0; rw [pre.hs7_ra]
          exact pc_mod2_at hplaced0 hfix.2.2.1 (by rw [text_size_val]; omega) (by decide)
        stackApart := fun p hp => by
          have hs := heSha_stk_sub p hp; have ha := hadm0.stackApart p hs
          exact ⟨fun him => ha.1 (heSha_img_sub p him), ha.2.1, ha.2.2⟩
        dataApart := fun p hp => fun him => hadm0.dataApart p hp (heSha_img_sub p him)
        stackPerm := fun p hp => by
          have h1 := hadm0.stackPerm p (heSha_stk_sub p hp)
          rw [hfix.2.2.2.2.2.2.2.2.1, hfix.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
        readPerm := fun p hp => by
          have h1 := hadm0.readPerm p hp; rw [hfix.2.2.2.2.2.2.2.2.1] at h1; exact h1
        writePerm := fun p hp => by
          have h1 := hadm0.writePerm p hp
          rw [hfix.2.2.2.2.2.2.2.2.1, hfix.2.2.2.2.2.2.2.2.2.1] at h1; exact h1 }
  obtain ⟨⟨fShaFinal, runSha, hexecSha⟩, hAllSha⟩ :=
    Lantern.RISCV64.lantern_sha256_short.equal eSha pre.s7.mem shaArgs hShaEnt hShaAdm
  have hShaPair := hAllSha fShaFinal runSha hexecSha
  rcases hexecSha with ⟨evsSha, hwSha, rfl⟩
  let mSha := fShaFinal.sail
  let fSha := fShaFinal.cpu
  have hGuarSha := hShaPair.1
  have hRetSha := hShaPair.2
  obtain ⟨mSha', _, _, hwSha', hbSha'⟩ := ShaReplay.replay_board heSha_fix hShaAdm.2 hShaEnt
  obtain ⟨hmSha_eq, _, _⟩ := Lantern.RISCV64.lantern_sha256_short.SailWalk.unique hwSha hwSha'
  have hbSha : ScalarBoard mSha := by change ScalarBoard fShaFinal.sail; rw [hmSha_eq]; exact hbSha'
  have hagSha : StateAgrees ramWindowPred mSha fSha := sailWalk_sha_stateAgrees hwSha
  have hfsha_pc : fSha.pc = e.base + 20#64 := by
    have h := hRetSha.1; change fSha.pc = eSha.cpu.reg 1 at h
    simpa only [show (1 : Reg) = 1#5 from rfl, eSha, mkShaEnv, pre.hs7_ra] using h
  have hfsha_pres : ∀ r ∈ lp64dPreservedRegs, fSha.reg (BitVec.ofNat 5 r) = pre.s7.reg (BitVec.ofNat 5 r) :=
    hRetSha.2
  have hfsha_out : ∀ p, ¬Within a.out 32 p → ¬stack eSha p → fSha.mem p = pre.s7.mem p :=
    fun p hnw hns => hGuarSha.unchanged p hnw (fun h => nomatch h) hns
  have hfsha_out' : ∀ p, ¬Within a.out 32 p → ¬stack (mkShaEnv e mSha pre.s7) p → fSha.mem p = pre.s7.mem p :=
    fun p hnw hns => hfsha_out p hnw hns
  have hs7_kzg_eq : ∀ p, Within a.kzg_commitment 48 p → pre.s7.mem p = m p := fun p hp => by
    rw [pre.hs7_mem_out p (fun hw => (hadm0.stackApart _ (hstk_32 _ hw)).2.1 hp), hadm0.memory p]
  have hfsha_dig_m : HoldsBytes fSha.mem a.out (Sha256Short.sha256Digest m shaArgs) := by
    have h1 := hGuarSha.result.2
    dsimp only [Lantern.Proofs.RISCV64.Contract.project] at h1
    have hbytes : bytesAt pre.s7.mem a.kzg_commitment 48 = bytesAt m a.kzg_commitment 48 := by
      unfold bytesAt
      congr 1; congr 1
      apply List.map_congr_left
      intro i hi
      have hi48 : i < 48 := List.mem_range.mp hi
      have hw_in : Within a.kzg_commitment 48 (addr (a.kzg_commitment + i)) := by
        have hfit : Fits a.kzg_commitment 48 := hent.1
        unfold Fits at hfit; unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [byteAt, hs7_kzg_eq _ hw_in]
    unfold Sha256Short.sha256Digest at h1 ⊢
    simpa only [shaArgs, hbytes] using h1
  obtain ⟨post⟩ := run_post_call hent hadm hbSha hagSha pre.hs7_sp pre.hs7_pres pre.hs7_mem_out
    pre.hs7_load pre.hs7_slot0 pre.hs7_slot16 hfsha_pc hfsha_pres hfsha_dig_m hfsha_out'
  have wSha : SailWalk e.base (e.base + 40#64) pre.m7 pre.s7 post.fSail post.fCpu
      (evsSha ++ postEvents e.base (e.cpu.reg 2#5) (addr a.out)) :=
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
    pre.hs7_a2, pre.hs7_pres, pre.hs7_mem_out, post.hfCpu_pc, post.hfCpu_a0, post.hfCpu_pres,
    post.hfCpu_dig, post.hfCpu_out, hStackSha_bound⟩⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  obtain ⟨ex⟩ := exec_full hent hadm
  have hfix := hadm.1
  have hadm0 := hadm.2
  have hbound : e.bound = 656 := hadm0.stackBound
  have hplaced0 : RAMWindow e.base textSize := by rw [← hfix.2.2.2.2.2.2.1]; exact hadm0.placed
  have hnoWrap : e.base.toNat + textSize ≤ 2 ^ 64 := hplaced0.noWrap
  let evs := preEvents e.base (e.cpu.reg 2#5) ++ (ex.evsSha ++ postEvents e.base (e.cpu.reg 2#5) (addr a.out))
  let f0 : Lantern.Proofs.RISCV64.Contract.Final := ⟨ex.fSail, ex.fCpu⟩
  let run0 := project e ex.fCpu evs
  have hwalk0 : SailWalk e.base (e.base + 40#64) e.sail e.cpu f0.sail f0.cpu evs := ex.hwAll
  refine ⟨⟨f0, run0, ⟨evs, by rw [hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk0, rfl⟩⟩, ?_⟩
  intro f run hexec
  rcases hexec with ⟨evs', hexec', rfl⟩
  have hexec'' : SailWalk e.base (e.base + 40#64) e.sail e.cpu f.sail f.cpu evs' := by
    rw [← hfix.2.2.2.2.2.2.2.2.2.2]; exact hexec'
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
  have heSha_img_sub : ∀ p, image (mkShaEnv e ex.m7 ex.s7) p → image e p := by
    intro p hp; unfold image at hp
    change Within (e.base + 40#64).toNat 1408 p at hp; unfold Within at hp
    have h40 : (40 : Nat) < 2 ^ 64 := by decide
    have h40_lt : e.base.toNat + 40 < 2 ^ 64 := by rw [text_size_val] at hnoWrap; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h40, Nat.mod_eq_of_lt h40_lt] at hp
    unfold image Within; rw [hfix.2.1, text_size_val]; omega
  have hpre_nil : ∀ w, dataBytes e w (preEvents e.base (e.cpu.reg 2#5)) = [] := by
    intro w; cases w
    · simp [dataBytes, preEvents]
    · simp only [dataBytes, preEvents, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
        List.append_nil, List.nil_append, List.filter_cons, List.filter_nil, List.filter_append,
        show ((true : Bool) == true) = true from rfl, ↓reduceIte]
      dsimp only [DataAccess.addresses]
      rw [filter_stack_range_eq_nil e (sp1 + 16#64) 8 (fun j hj => by
            rw [BitVec.add_assoc, bv_ofNat_add]; exact hstk_32 (16 + j) (by omega)),
          filter_stack_range_eq_nil e sp1 8 (fun j hj => hstk_32 j (by omega)), List.nil_append]
  have hpost_reads_nil : dataBytes e false (postEvents e.base (e.cpu.reg 2#5) (addr a.out)) = [] := by
    simp only [dataBytes, postEvents, List.flatMap_cons, List.flatMap_nil, List.flatMap_append,
      List.append_nil, List.nil_append, List.filter_cons, List.filter_nil, List.filter_append,
      show ((true : Bool) == false) = false from rfl,
      show ((false : Bool) == false) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [DataAccess.addresses]
    rw [filter_stack_range_eq_nil e sp1 8 (fun j hj => hstk_32 j (by omega)),
        filter_stack_range_eq_nil e (sp1 + 16#64) 8 (fun j hj => by
          rw [BitVec.add_assoc, bv_ofNat_add]; exact hstk_32 (16 + j) (by omega)), List.nil_append]
  have hpost_writes_sub : ∀ p ∈ dataBytes e true (postEvents e.base (e.cpu.reg 2#5) (addr a.out)),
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
    · exact Or.inl hr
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
          · have hpre_c : calls e (preEvents e.base (e.cpu.reg 2#5)) = ["lantern_sha256_short"] := by
              simp [calls, preEvents, hfix.2.2.2.1]
            rw [hpre_c, List.mem_singleton] at hpre
            subst hpre; decide
          · rw [List.mem_append] at hc'
            rcases hc' with hsha | hpost
            · have hceq := calls_target_of_sha hfix ex.hFixSha rfl ex.hGuarSha.calls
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
            rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
          dsimp only [project, Lantern.RISCV64.lantern_sha256_short.stepBound] at hst
          have hpre_len : (preEvents e.base (e.cpu.reg 2#5)).length = 7 := rfl
          have hpost_len : (postEvents e.base (e.cpu.reg 2#5) (addr a.out)).length = 7 := rfl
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
  have hwalk1a : SailWalk e₁.base (e₁.base + 40#64) e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := by
    rw [← hadm1.1.2.2.2.2.2.2.2.2.2.2]; exact hwalk1
  have hwalk2a : SailWalk e₂.base (e₂.base + 40#64) e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := by
    rw [← hadm2.1.2.2.2.2.2.2.2.2.2.2]; exact hwalk2
  obtain ⟨_, _, hevs1⟩ := SailWalk.unique hwalk1a ex1.hwAll
  obtain ⟨_, _, hevs2⟩ := SailWalk.unique hwalk2a ex2.hwAll
  subst hevs1; subst hevs2
  have hbase_eq : e₁.base = e₂.base := hpub.1
  have hsp_eq : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hpre_eq : preEvents e₁.base (e₁.cpu.reg 2#5) = preEvents e₂.base (e₂.cpu.reg 2#5) := by
    rw [hbase_eq, hsp_eq]
  have hpost_eq : postEvents e₁.base (e₁.cpu.reg 2#5) (addr a.out) =
      postEvents e₂.base (e₂.cpu.reg 2#5) (addr a.out) := by
    rw [hbase_eq, hsp_eq]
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
    refine ⟨by simp [mkShaEnv, hbase_eq], rfl, rfl, rfl,
      by dsimp only [mkShaEnv]; rw [ex1.hs7_pc, ex2.hs7_pc, hbase_eq],
      by dsimp only [mkShaEnv]; rw [show (1 : Reg) = 1#5 from rfl, ex1.hs7_ra, ex2.hs7_ra, hbase_eq],
      by dsimp only [mkShaEnv]; rw [show (2 : Reg) = 2#5 from rfl, ex1.hs7_sp, ex2.hs7_sp, hsp_eq],
      fun r hr => by
        dsimp only [mkShaEnv]
        simp only [lp64dArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show (BitVec.ofNat 5 10) = 10#5 from rfl, ex1.hs7_a0, ex2.hs7_a0]
        · rw [show (BitVec.ofNat 5 11) = 11#5 from rfl, ex1.hs7_a1, ex2.hs7_a1]
        · rw [show (BitVec.ofNat 5 12) = 12#5 from rfl, ex1.hs7_a2, ex2.hs7_a2]
        all_goals
          (rw [ex1.hs7_pres _ (by decide) (by decide) (by decide) (by decide) (by decide),
               ex2.hs7_pres _ (by decide) (by decide) (by decide) (by decide) (by decide)]
           exact hpub.2.2.2.2.2.2.2 _ (by simp [lp64dArgRegs]))⟩
  have hShaMemEq : ∀ p, shaShortSpec.readable ex1.s7.mem { bytes := a.kzg_commitment, n := 48, digest := a.out } p →
      ¬shaShortSpec.secret ex1.s7.mem { bytes := a.kzg_commitment, n := 48, digest := a.out } p →
      ex1.s7.mem p = ex2.s7.mem p := by
    intro p hp _
    have hp_rd : spec.readable m₁ a p := hp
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
  obtain ⟨hSha_rd, hSha_wr, hSha_calls, _, hSha_steps⟩ :=
    Lantern.RISCV64.lantern_sha256_short.publicTrace (mkShaEnv e₁ ex1.m7 ex1.s7)
      (mkShaEnv e₂ ex2.m7 ex2.s7) ex1.s7.mem ex2.s7.mem
      { bytes := a.kzg_commitment, n := 48, digest := a.out } ⟨ex1.mSha, ex1.fSha⟩ ⟨ex2.mSha, ex2.fSha⟩
      _ _ ex1.hShaEnt ex2.hShaEnt ex1.hShaAdm ex2.hShaAdm hShaPub hShaMemEq ex1.hShaExec ex2.hShaExec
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
      rw [hbase_eq, hadm1.1.2.1, hadm2.1.2.1]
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
  have heSha_img1 : ∀ p, image (mkShaEnv e₁ ex1.m7 ex1.s7) p → image e₁ p := by
    intro p hp; unfold image at hp
    change Within (e₁.base + 40#64).toNat 1408 p at hp; unfold Within at hp
    have hplaced1 : RAMWindow e₁.base textSize := hadm1.1.2.2.2.2.2.2.1 ▸ hadm1.2.placed
    have hno1 := hplaced1.noWrap; rw [text_size_val] at hno1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hp
    unfold image Within; rw [hadm1.1.2.1, text_size_val]; omega
  have heSha_stk2 : ∀ p, stack (mkShaEnv e₂ ex2.m7 ex2.s7) p → stack e₂ p := by
    intro p hp; unfold stack at hp
    change (ex2.s7.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (ex2.s7.reg 2#5).toNat at hp
    rw [ex2.hs7_sp, hsp1_nat2] at hp
    unfold stack; rw [show (2 : Reg) = 2#5 from rfl]
    have hb2 : e₂.bound = 656 := hadm2.2.stackBound
    rw [hb2, Nat.sub_sub] at *
    exact ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.sub_le _ _)⟩
  have heSha_img2 : ∀ p, image (mkShaEnv e₂ ex2.m7 ex2.s7) p → image e₂ p := by
    intro p hp; unfold image at hp
    change Within (e₂.base + 40#64).toNat 1408 p at hp; unfold Within at hp
    have hplaced2 : RAMWindow e₂.base textSize := hadm2.1.2.2.2.2.2.2.1 ▸ hadm2.2.placed
    have hno2 := hplaced2.noWrap; rw [text_size_val] at hno2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hp
    unfold image Within; rw [hadm2.1.2.1, text_size_val]; omega
  have hdata_eq : ∀ w, dataBytes e₁ w ex1.evsSha = dataBytes e₂ w ex2.evsSha := by
    intro w
    rw [dataBytes_filter_subset e₁ (mkShaEnv e₁ ex1.m7 ex1.s7) w ex1.evsSha heSha_stk1 heSha_img1,
        dataBytes_filter_subset e₂ (mkShaEnv e₂ ex2.m7 ex2.s7) w ex2.evsSha heSha_stk2 heSha_img2]
    cases w
    · rw [hSha_rd]; congr 1; funext q; exact hpred q
    · rw [hSha_wr]; congr 1; funext q; exact hpred q
  have hpre_data : ∀ w, dataBytes e₁ w (preEvents e₁.base (e₁.cpu.reg 2#5)) =
      dataBytes e₂ w (preEvents e₂.base (e₂.cpu.reg 2#5)) := by
    intro w; unfold dataBytes; rw [hpre_eq]; congr 1; funext q; exact hpred q
  have hpost_data : ∀ w, dataBytes e₁ w (postEvents e₁.base (e₁.cpu.reg 2#5) (addr a.out)) =
      dataBytes e₂ w (postEvents e₂.base (e₂.cpu.reg 2#5) (addr a.out)) := by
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
    have hc_pre : calls e₁ (preEvents e₁.base (e₁.cpu.reg 2#5)) =
        calls e₂ (preEvents e₂.base (e₂.cpu.reg 2#5)) := by
      simp [calls, preEvents, hadm1.1.2.2.2.1, hadm2.1.2.2.2.1]
    have hc_post : calls e₁ (postEvents e₁.base (e₁.cpu.reg 2#5) (addr a.out)) =
        calls e₂ (postEvents e₂.base (e₂.cpu.reg 2#5) (addr a.out)) := by
      simp [calls, postEvents]
    have hc_sha1 := calls_target_of_sha hadm1.1 ex1.hFixSha rfl ex1.hGuarSha.calls
    have hc_sha2 := calls_target_of_sha hadm2.1 ex2.hFixSha rfl ex2.hGuarSha.calls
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

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textSize then
    imageCodeBytes[p.toNat - 0x80000000]!
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes

private def nvCpu : CPU :=
  { pc := nvBase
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

private theorem nvMem_codeLoaded : CodeLoaded nvBase nvMem := by
  intro k hk
  have hts : textSize = 1448 := text_size_val
  have hk1448 : k < 1448 := by rw [← hts]; exact hk
  have haddr : (nvBase + BitVec.ofNat 64 k).toNat = 0x80000000 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show nvBase.toNat = 0x80000000 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hcond : 0x80000000 ≤ 0x80000000 + k ∧ 0x80000000 + k < 0x80000000 + textSize := by omega
  dsimp only [nvMem]
  rw [haddr]
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := textSize
    entryOffset := 0
    bound := 656
    calleeName := fun a =>
      if a == nvBase + 40#64 then "lantern_sha256_short"
      else if a == nvBase + 104#64 then "crypto_sha256"
      else ""
    view := StateAgrees ramWindowPred nvSail nvCpu
    board := ScalarBoard nvSail
    placed := RAMWindow nvBase textSize
    imageRead := CodeLoaded nvBase nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk nvBase (nvBase + 40#64) }

private theorem nvEnv_fix : fixEnv nvEnv :=
  ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
        have htb : nvEnv.textBytes = 1448 := rfl
        have hbd : nvEnv.bound = 656 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · unfold spec KzgCommitmentToVersionedHash.spec readable nvArgs Within; simp only; omega
        · unfold spec KzgCommitmentToVersionedHash.spec writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1448 := rfl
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
end
