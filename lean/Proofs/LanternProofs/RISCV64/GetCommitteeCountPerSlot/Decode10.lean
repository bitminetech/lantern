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

theorem decode338 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 338 else 334) (i338) := by
  have h : half pr c (if pr = .mainnet then 338 else 334) = 0x4285#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode340 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    (match pr with
    | .mainnet => Dec16 .mainnet c m 340 (i340 pr)
    | .minimal => Dec32 .minimal c m 336 (i340 pr)) := by
  cases pr
  · have h : half .mainnet c 340 = 0x6309#16 := by (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dsimp only
    rw [Dec16,h]
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
      zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
      BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]
    rfl
  · have h : word .minimal c 336 = 0x4000313#32 := by (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dsimp only
    rw [Dec32,h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]
    rfl


theorem decode342 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 342 else 340) (i342 pr) := by
  have h : word pr c (if pr = .mainnet then 342 else 340) = (if pr = .mainnet then 0x467e863#32 else 0x467e663#32) := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  cases pr
  all_goals
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]
  all_goals rfl

theorem decode346 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    (match pr with
    | .mainnet => Dec32 .mainnet c m 346 (i346 pr)
    | .minimal => Dec16 .minimal c m 344 (i346 pr)) := by
  cases pr
  · have h : word .mainnet c 346 = 0x808b7#32 := by (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dsimp only
    rw [Dec32,h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]
    rfl
  · have h : half .minimal c 344 = 0x6885#16 := by (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dsimp only
    rw [Dec16,h]
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
      zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
      BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]
    rfl


theorem decode350 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 350 else 346) (i350) := by
  have h : word pr c (if pr = .mainnet then 350 else 346) = 0x12888893#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode354 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 354 else 350) (i354) := by
  have h : half pr c (if pr = .mainnet then 354 else 350) = 0x98a6#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode356 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 356 else 352) (i356) := by
  have h : word pr c (if pr = .mainnet then 356 else 352) = 0x8b703#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode360 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 360 else 356) (i360) := by
  have h : half pr c (if pr = .mainnet then 360 else 356) = 0x9726#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode362 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 362 else 358) (i362) := by
  have h : word pr c (if pr = .mainnet then 362 else 358) = 0x93683#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode366 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 366 else 362) (i366) := by
  have h : half pr c (if pr = .mainnet then 366 else 362) = 0x4281#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
