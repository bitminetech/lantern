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

theorem decode402 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 402 else 398) (i402 pr) := by
  have h : word pr c (if pr = .mainnet then 402 else 398) = (if pr = .mainnet then 0xc2d293#32 else 0x52d293#32) := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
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

theorem decode406 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    (match pr with
    | .mainnet => Dec32 .mainnet c m 406 (i406 pr)
    | .minimal => Dec16 .minimal c m 402 (i406 pr)) := by
  cases pr
  · have h : word .mainnet c 406 = 0x4000313#32 := by (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dsimp only
    rw [Dec32,h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]
    rfl
  · have h : half .minimal c 402 = 0x4311#16 := by (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dsimp only
    rw [Dec16,h]
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
      zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
      BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]
    rfl


theorem decode410 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 410 else 404) (i410) := by
  have h : word pr c (if pr = .mainnet then 410 else 404) = 0x62e363#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode414 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 414 else 408) (i414) := by
  have h : half pr c (if pr = .mainnet then 414 else 408) = 0x829a#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode416 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 416 else 410) (i416) := by
  have h : word pr c (if pr = .mainnet then 416 else 410) = 0x29363#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode420 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 420 else 414) (i420) := by
  have h : half pr c (if pr = .mainnet then 420 else 414) = 0x4285#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode422 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 pr c m (if pr = .mainnet then 422 else 416) (i422) := by
  have h : word pr c (if pr = .mainnet then 422 else 416) = 0x5a3023#32 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,encdec_uop_backwards,encdec_mul_op_backwards,extM m b]

theorem decode426 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 426 else 420) (i426) := by
  have h : half pr c (if pr = .mainnet then 426 else 420) = 0x4501#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode428 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 428 else 422) (i428) := by
  have h : half pr c (if pr = .mainnet then 428 else 422) = 0x70ce#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]

theorem decode430 (pr : Preset) (c : Calls) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 pr c m (if pr = .mainnet then 430 else 424) (i430) := by
  have h : half pr c (if pr = .mainnet then 430 else 424) = 0x74ee#16 := by cases pr <;> (simp (config := {decide := true}) only [half,word,wordAt,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_orM, run_encdec_reg_ok, bne_regidx,
    zreg,sp,zero_extend,Sail.BitVec.zeroExtend,Functions.xlen,Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards,run_zca_ok m b.bare]


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
