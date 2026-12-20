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

theorem decode260 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 260 else 258) (i260) := by
  have h : word pr c (if pr = .mainnet then 260 else 258) = 0x8a2b423#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode264 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 264 else 262) (i264) := by
  have h : half pr c (if pr = .mainnet then 264 else 262) = 0x8596#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode266 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 266 else 264) (i266) := by
  have h : word pr c (if pr = .mainnet then 266 else 264) = 0x8028613#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode278 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 278 else 276) (i278) := by
  have h : word pr c (if pr = .mainnet then 278 else 276) = 0x6010293#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode282 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 282 else 280) (i282) := by
  have h : word pr c (if pr = .mainnet then 282 else 280) = 0x782b303#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode286 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 286 else 284) (i286) := by
  have h : word pr c (if pr = .mainnet then 286 else 284) = 0x802b383#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode290 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 290 else 288) (i290) := by
  have h : word pr c (if pr = .mainnet then 290 else 288) = 0x882be03#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode294 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 294 else 292) (i294) := by
  have h : word pr c (if pr = .mainnet then 294 else 292) = 0x2730333#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode298 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 298 else 296) (i298) := by
  have h : word pr c (if pr = .mainnet then 298 else 296) = 0x6e0533#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode302 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 302 else 300) (i302) := by
  have h : half pr c (if pr = .mainnet then 302 else 300) = 0x385#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
