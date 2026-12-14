import LanternProofs.RISCV64.lantern_pubkey_cache_size.Execution

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_pubkey_cache_size
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

abbrev half (p : Preset) (offset : Nat) := halfAt (linkedByte p) offset
abbrev word (p : Preset) (offset : Nat) := wordAt (linkedByte p) offset

abbrev Dec16 (p : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half p o)).run m = .ok i m

abbrev Dec32 (p : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word p o)).run m = .ok i m

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl

theorem dec16 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 0x00 subSp ∧ Dec16 p m 0x02 saveRa ∧ Dec16 p m 0x10 (cslli 6 12) ∧
    Dec16 p m 0x16 (cslli 6 13) ∧ Dec16 p m 0x1c (cslli 6 12) ∧ Dec16 p m 0x36 addFixed ∧
    Dec16 p m 0x3c (cStatus 0) ∧ Dec16 p m 0x3e restoreRa ∧ Dec16 p m 0x40 addSp ∧
    Dec16 p m 0x42 returnInst ∧ Dec16 p m 0x44 (cStatus 4) ∧ Dec16 p m 0x46 restoreRa ∧
    Dec16 p m 0x48 addSp ∧ Dec16 p m 0x4a returnInst := by
  have h0 : half p 0x00 = 0x1101#16 := by cases p <;> decide
  have h1 : half p 0x02 = 0xe806#16 := by cases p <;> decide
  have h2 : half p 0x10 = 0x0332#16 := by cases p <;> decide
  have h3 : half p 0x16 = 0x0336#16 := by cases p <;> decide
  have h4 : half p 0x1c = 0x0332#16 := by cases p <;> decide
  have h5 : half p 0x36 = 0x929a#16 := by cases p <;> decide
  have h6 : half p 0x3c = 0x4501#16 := by cases p <;> decide
  have h7 : half p 0x3e = 0x60c2#16 := by cases p <;> decide
  have h8 : half p 0x40 = 0x6105#16 := by cases p <;> decide
  have h9 : half p 0x42 = 0x8082#16 := by cases p <;> decide
  have h10 : half p 0x44 = 0x4511#16 := by cases p <;> decide
  have h11 : half p 0x46 = 0x60c2#16 := by cases p <;> decide
  have h12 : half p 0x48 = 0x6105#16 := by cases p <;> decide
  have h13 : half p 0x4a = 0x8082#16 := by cases p <;> decide
  simp only [Dec16, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold ext_decode_compressed encdec_compressed_backwards
     simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
       zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
       BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare])

theorem decMul (p : Preset) (m : SailMachine) (b : ScalarBoard m) : Dec32 p m 0x2a multiply := by
  have hword : word p 0x2a = 0x026282b3#32 := by cases p <;> decide
  have hbits : BitVec.extractLsb' 12 (14 - 12 + 1) 0x026282b3#32 = 0#3 := by decide
  have hmul : (encdec_mul_op_backwards 0#3).run m = .ok mulOp m := rfl
  rw [Dec32, hword]
  unfold ext_decode encdec_backwards multiply mulOp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hbits, hmul,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, runM m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem dec32 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0x04 loadCount ∧ Dec32 p m 0x08 (lui 6 0xd8) ∧ Dec32 p m 0x0c (addi 6 6 0x943) ∧
    Dec32 p m 0x12 (addi 6 6 0x5e5) ∧ Dec32 p m 0x18 (addi 6 6 0x179) ∧
    Dec32 p m 0x1e (addi 6 6 (limitLow p)) ∧ Dec32 p m 0x22 branch ∧
    Dec32 p m 0x26 (addi 6 0 152) ∧ Dec32 p m 0x2e (lui 6 (prefixHi p)) ∧
    Dec32 p m 0x32 (addi 6 6 (prefixLow p)) ∧ Dec32 p m 0x38 storeSize := by
  cases p <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (change (encdec_backwards _).run m = _
     unfold encdec_backwards
     simp (config := {decide := true}) [word, linkedByte, presetBytes, presetRelocations, wordAt,
       limitLow, prefixHi, prefixLow, maxValidators_mainnet, maxValidators_minimal, prefix_mainnet, prefix_minimal,
       run_map, run_andM, run_orM, run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare,
       bne_regidx, zreg, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
       encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards] <;> rfl)

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_size
