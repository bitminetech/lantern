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

theorem decode304 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 304 else 302) (i304) := by
  have h : word pr c (if pr = .mainnet then 304 else 302) = 0x7033b3#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode308 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 308 else 306) (i308) := by
  have h : word pr c (if pr = .mainnet then 308 else 306) = 0x407003b3#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode312 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 312 else 310) (i312) := by
  have h : word pr c (if pr = .mainnet then 312 else 310) = 0x757533#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode316 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 316 else 314) (i316) := by
  have h : half pr c (if pr = .mainnet then 316 else 314) = 0xc501#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode318 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 318 else 316) (i318) := by
  have h : word pr c (if pr = .mainnet then 318 else 316) = 0x1053283#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode322 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 322 else 320) (i322 pr) := by
  have h : half pr c (if pr = .mainnet then 322 else 320) = (if pr = .mainnet then 0xa881#16 else 0xa0b9#16) := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  cases pr
  all_goals
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
      zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
      BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]
  all_goals rfl

theorem decode324 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    (match pr with
    | .mainnet => Dec32 .mainnet c m 324 (i324 pr)
    | .minimal => Dec16 .minimal c m 322 (i324 pr)) := by
  cases pr
  · have h : word .mainnet c 324 = 0x808b7#32 := by (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dsimp only
    rw [Dec32,h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]
    rfl
  · have h : half .minimal c 322 = 0x6885#16 := by (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dsimp only
    rw [Dec16,h]
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
      zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
      BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]
    rfl


theorem decode328 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 328 else 324) (i328) := by
  have h : word pr c (if pr = .mainnet then 328 else 324) = 0x13088893#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode332 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 332 else 328) (i332) := by
  have h : half pr c (if pr = .mainnet then 332 else 328) = 0x98a6#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode334 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 334 else 330) (i334) := by
  have h : word pr c (if pr = .mainnet then 334 else 330) = 0x8b783#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
