import LanternProofs.RISCV64.BuilderPaymentQuorum.Program
import LanternReference.SidecarCall
import LanternModels.RISCV64.lantern_verify_data_column_sidecarImage
import LanternProofs.RISCV64.lantern_get_blob_parameters.Equal
import LanternProofs.RISCV64.SidecarGloas.Witness
import LanternProofs.RISCV64.BaseReward.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar


abbrev contract := fuluSpec
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 254
def len (_g : Bool) : Nat := 138
def site (_g : Bool) : Nat := 70
def depth (_g : Bool) : Nat := 128
def bytes (g : Bool) :=
  if g then lantern_verify_data_column_sidecar.bytes2 else lantern_verify_data_column_sidecar.bytes0

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (auipcWord jalrWord)

def linkedByte (g : Bool) (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if site g ≤ i ∧ i < site g+4 then (auipcWord hi).extractLsb' (8*(i-site g)) 8
  else if site g+4 ≤ i ∧ i < site g+8 then (jalrWord lo).extractLsb' (8*(i-(site g+4))) 8
  else if i = 43 then 0xf2
  else if i = 45 then 0x4
  else if i = 51 then 0x8e
  else if i = 53 then 0x2
  else if i = 85 then 0x6d
  else if i = 93 then 0x19
  else if i = 101 then 0x15
  else if h : i < (bytes g).size then (bytes g)[i].toBitVec else 0


open Lantern.Proofs.RISCV64.lantern_store_size (br addi)
abbrev ld (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off,.Regidx base,.Regidx rd,false,8))
abbrev sd (rs base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off,.Regidx rs,.Regidx base,8))

abbrev i0 : instruction := .Make_instruction_C (.C_ADDI16SP 56#6)
theorem deci0 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 0)).run m = .ok i0 m := by
  have code : halfAt (linkedByte g hi lo) 0 = 0x7119#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i0
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i2 : instruction := .Make_instruction_C (.C_SDSP (4,.Regidx 1))
theorem deci2 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 2)).run m = .ok i2 m := by
  have code : halfAt (linkedByte g hi lo) 2 = 0xf006#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i4 : instruction := .Make_instruction_C (.C_SDSP (5,.Regidx 9))
theorem deci4 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 4)).run m = .ok i4 m := by
  have code : halfAt (linkedByte g hi lo) 4 = 0xf426#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i4
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i6 : instruction := .Make_instruction_C (.C_SDSP (6,.Regidx 18))
theorem deci6 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 6)).run m = .ok i6 m := by
  have code : halfAt (linkedByte g hi lo) 6 = 0xf84a#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i6
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i8 : instruction := .Make_instruction_C (.C_SDSP (7,.Regidx 19))
theorem deci8 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 8)).run m = .ok i8 m := by
  have code : halfAt (linkedByte g hi lo) 8 = 0xfc4e#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i8
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i10 : instruction := .Make_instruction_C (.C_SDSP (8,.Regidx 20))
theorem deci10 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 10)).run m = .ok i10 m := by
  have code : halfAt (linkedByte g hi lo) 10 = 0xe0d2#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i10
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i12 : instruction := .Make_instruction_C (.C_SDSP (9,.Regidx 21))
theorem deci12 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 12)).run m = .ok i12 m := by
  have code : halfAt (linkedByte g hi lo) 12 = 0xe4d6#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i14 : instruction := .Make_instruction_C (.C_SDSP (10,.Regidx 22))
theorem deci14 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 14)).run m = .ok i14 m := by
  have code : halfAt (linkedByte g hi lo) 14 = 0xe8da#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i16 : instruction := .Make_instruction_C (.C_SDSP (11,.Regidx 23))
theorem deci16 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 16)).run m = .ok i16 m := by
  have code : halfAt (linkedByte g hi lo) 16 = 0xecde#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i18 : instruction := .Make_instruction_C (.C_SDSP (12,.Regidx 24))
theorem deci18 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 18)).run m = .ok i18 m := by
  have code : halfAt (linkedByte g hi lo) 18 = 0xf0e2#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i20 : instruction := .Make_instruction_C (.C_SDSP (13,.Regidx 25))
theorem deci20 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 20)).run m = .ok i20 m := by
  have code : halfAt (linkedByte g hi lo) 20 = 0xf4e6#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i20
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i22 : instruction := .Make_instruction_C (.C_SDSP (14,.Regidx 26))
theorem deci22 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 22)).run m = .ok i22 m := by
  have code : halfAt (linkedByte g hi lo) 22 = 0xf8ea#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i22
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i24 : instruction := .Make_instruction_C (.C_MV (.Regidx 9,.Regidx 10))
theorem deci24 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 24)).run m = .ok i24 m := by
  have code : halfAt (linkedByte g hi lo) 24 = 0x84aa#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i24
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i26 : instruction := .Make_instruction_C (.C_MV (.Regidx 18,.Regidx 11))
theorem deci26 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 26)).run m = .ok i26 m := by
  have code : halfAt (linkedByte g hi lo) 26 = 0x892e#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i26
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i28 : instruction := .Make_instruction_C (.C_MV (.Regidx 19,.Regidx 12))
theorem deci28 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 28)).run m = .ok i28 m := by
  have code : halfAt (linkedByte g hi lo) 28 = 0x89b2#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i28
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i30 : instruction := sd 0 19 0
theorem deci30 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 30)).run m = .ok i30 m := by
  have code : wordAt (linkedByte g hi lo) 30 = 0x9b023#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i34 : instruction := ld 5 9 8
theorem deci34 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 34)).run m = .ok i34 m := by
  have code : wordAt (linkedByte g hi lo) 34 = 0x84b283#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i38 : instruction := addi 6 0 128
theorem deci38 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 38)).run m = .ok i38 m := by
  have code : wordAt (linkedByte g hi lo) 38 = 0x8000313#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i42 : instruction := br 5 6 68 .BGEU
theorem deci42 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 42)).run m = .ok i42 m := by
  have code : wordAt (linkedByte g hi lo) 42 = 0x462f263#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i46 : instruction := ld 5 9 40
theorem deci46 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 46)).run m = .ok i46 m := by
  have code : wordAt (linkedByte g hi lo) 46 = 0x284b283#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i50 : instruction := br 5 0 60 .BEQ
theorem deci50 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 50)).run m = .ok i50 m := by
  have code : wordAt (linkedByte g hi lo) 50 = 0x2028e63#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i54 : instruction := ld 6 9 64
theorem deci54 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 54)).run m = .ok i54 m := by
  have code : wordAt (linkedByte g hi lo) 54 = 0x404b303#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i58 : instruction := .Make_instruction_S (.SHIFTIOP (5,.Regidx 6,.Regidx 6,.SRLI))
theorem deci58 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte false hi lo) 58)).run m = .ok i58 m := by
  have code : wordAt (linkedByte false hi lo) 58 = 0x535313#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i58m : instruction := .Make_instruction_S (.SHIFTIOP (3,.Regidx 6,.Regidx 6,.SRLI))
theorem deci58m (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte true hi lo) 58)).run m = .ok i58m m := by
  have code : wordAt (linkedByte true hi lo) 58 = 0x335313#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i62 : instruction := .Make_instruction_C (.C_SDSP (0,.Regidx 6))
theorem deci62 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 62)).run m = .ok i62 m := by
  have code : halfAt (linkedByte g hi lo) 62 = 0xe01a#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i62
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i64 : instruction := .Make_instruction_C (.C_MV (.Regidx 10,.Regidx 2))
theorem deci64 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 64)).run m = .ok i64 m := by
  have code : halfAt (linkedByte g hi lo) 64 = 0x850a#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i64
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i66 : instruction := .Make_instruction_C (.C_MV (.Regidx 11,.Regidx 18))
theorem deci66 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 66)).run m = .ok i66 m := by
  have code : halfAt (linkedByte g hi lo) 66 = 0x85ca#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i66
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i68 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4,2))
theorem deci68 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 68)).run m = .ok i68 m := by
  have code : halfAt (linkedByte g hi lo) 68 = 0x30#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i68
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i78 : instruction := ld 5 9 40
theorem deci78 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 78)).run m = .ok i78 m := by
  have code : wordAt (linkedByte g hi lo) 78 = 0x284b283#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i82 : instruction := .Make_instruction_C (.C_LDSP (2,.Regidx 6))
theorem deci82 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 82)).run m = .ok i82 m := by
  have code : halfAt (linkedByte g hi lo) 82 = 0x6342#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i82
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i84 : instruction := br 6 5 26 .BLTU
theorem deci84 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 84)).run m = .ok i84 m := by
  have code : wordAt (linkedByte g hi lo) 84 = 0x536d63#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i88 : instruction := ld 6 9 24
theorem deci88 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 88)).run m = .ok i88 m := by
  have code : wordAt (linkedByte g hi lo) 88 = 0x184b303#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i92 : instruction := br 6 5 18 .BNE
theorem deci92 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 92)).run m = .ok i92 m := by
  have code : wordAt (linkedByte g hi lo) 92 = 0x531963#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i96 : instruction := ld 6 9 56
theorem deci96 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 96)).run m = .ok i96 m := by
  have code : wordAt (linkedByte g hi lo) 96 = 0x384b303#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i100 : instruction := br 6 5 10 .BNE
theorem deci100 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 100)).run m = .ok i100 m := by
  have code : wordAt (linkedByte g hi lo) 100 = 0x531563#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i104 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 5))
theorem deci104 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 104)).run m = .ok i104 m := by
  have code : halfAt (linkedByte g hi lo) 104 = 0x4285#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i104
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i106 : instruction := sd 5 19 0
theorem deci106 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte g hi lo) 106)).run m = .ok i106 m := by
  have code : wordAt (linkedByte g hi lo) 106 = 0x59b023#32 := by
    cases g <;> simp (config := {decide := true}) only [wordAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

abbrev i110 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
theorem deci110 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 110)).run m = .ok i110 m := by
  have code : halfAt (linkedByte g hi lo) 110 = 0x4501#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i110
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i112 : instruction := .Make_instruction_C (.C_LDSP (4,.Regidx 1))
theorem deci112 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 112)).run m = .ok i112 m := by
  have code : halfAt (linkedByte g hi lo) 112 = 0x7082#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i112
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i114 : instruction := .Make_instruction_C (.C_LDSP (5,.Regidx 9))
theorem deci114 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 114)).run m = .ok i114 m := by
  have code : halfAt (linkedByte g hi lo) 114 = 0x74a2#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i114
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i116 : instruction := .Make_instruction_C (.C_LDSP (6,.Regidx 18))
theorem deci116 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 116)).run m = .ok i116 m := by
  have code : halfAt (linkedByte g hi lo) 116 = 0x7942#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i116
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i118 : instruction := .Make_instruction_C (.C_LDSP (7,.Regidx 19))
theorem deci118 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 118)).run m = .ok i118 m := by
  have code : halfAt (linkedByte g hi lo) 118 = 0x79e2#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i118
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i120 : instruction := .Make_instruction_C (.C_LDSP (8,.Regidx 20))
theorem deci120 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 120)).run m = .ok i120 m := by
  have code : halfAt (linkedByte g hi lo) 120 = 0x6a06#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i120
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i122 : instruction := .Make_instruction_C (.C_LDSP (9,.Regidx 21))
theorem deci122 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 122)).run m = .ok i122 m := by
  have code : halfAt (linkedByte g hi lo) 122 = 0x6aa6#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i122
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i124 : instruction := .Make_instruction_C (.C_LDSP (10,.Regidx 22))
theorem deci124 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 124)).run m = .ok i124 m := by
  have code : halfAt (linkedByte g hi lo) 124 = 0x6b46#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i124
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i126 : instruction := .Make_instruction_C (.C_LDSP (11,.Regidx 23))
theorem deci126 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 126)).run m = .ok i126 m := by
  have code : halfAt (linkedByte g hi lo) 126 = 0x6be6#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i126
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i128 : instruction := .Make_instruction_C (.C_LDSP (12,.Regidx 24))
theorem deci128 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 128)).run m = .ok i128 m := by
  have code : halfAt (linkedByte g hi lo) 128 = 0x7c06#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i128
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i130 : instruction := .Make_instruction_C (.C_LDSP (13,.Regidx 25))
theorem deci130 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 130)).run m = .ok i130 m := by
  have code : halfAt (linkedByte g hi lo) 130 = 0x7ca6#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i130
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i132 : instruction := .Make_instruction_C (.C_LDSP (14,.Regidx 26))
theorem deci132 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 132)).run m = .ok i132 m := by
  have code : halfAt (linkedByte g hi lo) 132 = 0x7d46#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i132
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i134 : instruction := .Make_instruction_C (.C_ADDI16SP 8#6)
theorem deci134 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 134)).run m = .ok i134 m := by
  have code : halfAt (linkedByte g hi lo) 134 = 0x6109#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i134
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

abbrev i136 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
theorem deci136 (m : SailMachine) (b : ScalarBoard m) (g : Bool) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte g hi lo) 136)).run m = .ok i136 m := by
  have code : halfAt (linkedByte g hi lo) 136 = 0x8082#16 := by
    cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  unfold ext_decode_compressed encdec_compressed_backwards i136
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,bne_regidx,zreg,encdec_creg_backwards,
    zero_extend,Sail.BitVec.zeroExtend] <;> rfl

end Lantern.Proofs.RISCV64.SidecarFulu
