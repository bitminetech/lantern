import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Instructions


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

theorem decode452 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 452 else 446) (i452) := by
  have h : half pr c (if pr = .mainnet then 452 else 446) = 0x8082#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode454 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 454 else 448) (i454) := by
  have h : half pr c (if pr = .mainnet then 454 else 448) = 0x4505#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode456 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 456 else 450) (i456) := by
  have h : half pr c (if pr = .mainnet then 456 else 450) = 0x70ce#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode458 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 458 else 452) (i458) := by
  have h : half pr c (if pr = .mainnet then 458 else 452) = 0x74ee#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode460 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 460 else 454) (i460) := by
  have h : half pr c (if pr = .mainnet then 460 else 454) = 0x6912#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode462 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 462 else 456) (i462) := by
  have h : half pr c (if pr = .mainnet then 462 else 456) = 0x69b2#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode464 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 464 else 458) (i464) := by
  have h : half pr c (if pr = .mainnet then 464 else 458) = 0x6a52#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode466 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 466 else 460) (i466) := by
  have h : half pr c (if pr = .mainnet then 466 else 460) = 0x6af2#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode468 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 468 else 462) (i468) := by
  have h : half pr c (if pr = .mainnet then 468 else 462) = 0x7b12#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode470 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 470 else 464) (i470) := by
  have h : half pr c (if pr = .mainnet then 470 else 464) = 0x7bb2#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
