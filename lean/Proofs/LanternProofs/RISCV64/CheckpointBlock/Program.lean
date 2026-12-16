import LanternProofs.RISCV64.BuilderPaymentQuorum.Program
import LanternReference.CheckpointCall
import LanternModels.RISCV64.lantern_checkpoint_blockImage
import LanternProofs.RISCV64.Ancestor

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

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

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def stepBound (_m : Lantern.Reference.Memory) (a : Args) := 40 + 7*a.size
def len (_g : Bool) : Nat := 40
def site (_g : Bool) : Nat := 18
def depth (_g : Bool) : Nat := 32
def bytes (g : Bool) :=
  if g then lantern_checkpoint_block.bytes1 else lantern_checkpoint_block.bytes0

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (auipcWord jalrWord)

def linkedByte (g : Bool) (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if site g ≤ i ∧ i < site g+4 then (auipcWord hi).extractLsb' (8*(i-site g)) 8
  else if site g+4 ≤ i ∧ i < site g+8 then (jalrWord lo).extractLsb' (8*(i-(site g+4))) 8
  else if i = 10 then 0x19
  else if i = 11 then 0xeb
  else if h : i < (bytes g).size then (bytes g)[i].toBitVec else 0

abbrev f0 : instruction := .Make_instruction_C (.C_ADDI (32#6, .Regidx 2))
theorem decf0 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 0)).run m = .ok f0 m := by
  have code : halfAt (linkedByte false hi lo) 0 = 0x1101#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f0
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f2 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 1))
theorem decf2 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 2)).run m = .ok f2 m := by
  have code : halfAt (linkedByte false hi lo) 2 = 0xe806#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f4 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 4, .Cregidx 4))
theorem decf4 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 4)).run m = .ok f4 m := by
  have code : halfAt (linkedByte false hi lo) 4 = 0x6210#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f4
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f10 : instruction := .Make_instruction_C (.C_BNEZ (11#8, .Cregidx 6))
theorem decf10 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 10)).run m = .ok f10 m := by
  have code : halfAt (linkedByte false hi lo) 10 = 0xeb19#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f10
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f12 : instruction := .Make_instruction_C (.C_SLLI (5#6, .Regidx 12))
theorem decf12 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 12)).run m = .ok f12 m := by
  have code : halfAt (linkedByte false hi lo) 12 = 0x0616#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f12
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f14 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 12))
theorem decf14 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 14)).run m = .ok f14 m := by
  have code : halfAt (linkedByte false hi lo) 14 = 0xe032#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f14
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f16 : instruction := .Make_instruction_C (.C_MV (.Regidx 12, .Regidx 2))
theorem decf16 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 16)).run m = .ok f16 m := by
  have code : halfAt (linkedByte false hi lo) 16 = 0x860a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f16
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f26 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1))
theorem decf26 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 26)).run m = .ok f26 m := by
  have code : halfAt (linkedByte false hi lo) 26 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f26
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f28 : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
theorem decf28 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 28)).run m = .ok f28 m := by
  have code : halfAt (linkedByte false hi lo) 28 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f28
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f30 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
theorem decf30 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 30)).run m = .ok f30 m := by
  have code : halfAt (linkedByte false hi lo) 30 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f30
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f32 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10))
theorem decf32 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 32)).run m = .ok f32 m := by
  have code : halfAt (linkedByte false hi lo) 32 = 0x4511#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f32
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f34 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1))
theorem decf34 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 34)).run m = .ok f34 m := by
  have code : halfAt (linkedByte false hi lo) 34 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f34
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f36 : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
theorem decf36 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 36)).run m = .ok f36 m := by
  have code : halfAt (linkedByte false hi lo) 36 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f36
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev f38 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
theorem decf38 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false hi lo) 38)).run m = .ok f38 m := by
  have code : halfAt (linkedByte false hi lo) 38 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards f38
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t0 : instruction := .Make_instruction_C (.C_ADDI (32#6, .Regidx 2))
theorem dect0 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 0)).run m = .ok t0 m := by
  have code : halfAt (linkedByte true hi lo) 0 = 0x1101#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t0
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t2 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 1))
theorem dect2 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 2)).run m = .ok t2 m := by
  have code : halfAt (linkedByte true hi lo) 2 = 0xe806#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t2
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t4 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 4, .Cregidx 4))
theorem dect4 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 4)).run m = .ok t4 m := by
  have code : halfAt (linkedByte true hi lo) 4 = 0x6210#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t4
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t10 : instruction := .Make_instruction_C (.C_BNEZ (11#8, .Cregidx 6))
theorem dect10 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 10)).run m = .ok t10 m := by
  have code : halfAt (linkedByte true hi lo) 10 = 0xeb19#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t10
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t12 : instruction := .Make_instruction_C (.C_SLLI (3#6, .Regidx 12))
theorem dect12 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 12)).run m = .ok t12 m := by
  have code : halfAt (linkedByte true hi lo) 12 = 0x060e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t12
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t14 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 12))
theorem dect14 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 14)).run m = .ok t14 m := by
  have code : halfAt (linkedByte true hi lo) 14 = 0xe032#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t14
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t16 : instruction := .Make_instruction_C (.C_MV (.Regidx 12, .Regidx 2))
theorem dect16 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 16)).run m = .ok t16 m := by
  have code : halfAt (linkedByte true hi lo) 16 = 0x860a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t16
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t26 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1))
theorem dect26 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 26)).run m = .ok t26 m := by
  have code : halfAt (linkedByte true hi lo) 26 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t26
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t28 : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
theorem dect28 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 28)).run m = .ok t28 m := by
  have code : halfAt (linkedByte true hi lo) 28 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t28
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t30 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
theorem dect30 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 30)).run m = .ok t30 m := by
  have code : halfAt (linkedByte true hi lo) 30 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t30
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t32 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10))
theorem dect32 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 32)).run m = .ok t32 m := by
  have code : halfAt (linkedByte true hi lo) 32 = 0x4511#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t32
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t34 : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1))
theorem dect34 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 34)).run m = .ok t34 m := by
  have code : halfAt (linkedByte true hi lo) 34 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t34
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t36 : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
theorem dect36 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 36)).run m = .ok t36 m := by
  have code : halfAt (linkedByte true hi lo) 36 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t36
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

abbrev t38 : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
theorem dect38 (m : SailMachine) (b : ScalarBoard m) (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true hi lo) 38)).run m = .ok t38 m := by
  have code : halfAt (linkedByte true hi lo) 38 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [code]
  have r1 : (regidx.Regidx 1#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r2 : (regidx.Regidx 2#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r7 : (regidx.Regidx 7#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r12 : (regidx.Regidx 12#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  have r10 : (regidx.Regidx 10#5 != zreg) = true := by simp [zreg,bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards t38
  simp (config := {decide := true}) [run_andM,run_encdec_reg_ok,Functions.xlen,
    Sail.BitVec.extractLsb,BitVec.extractLsb,run_zca_ok m b.bare,r1,r2,r7,r12,r10,encdec_creg_backwards]

end Lantern.Proofs.RISCV64.CheckpointBlock
