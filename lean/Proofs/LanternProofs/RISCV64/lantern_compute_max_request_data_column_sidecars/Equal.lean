import LanternReference.ComputeMaxRequestDataColumnSidecars
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_max_request_data_column_sidecarsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_compute_max_request_data_column_sidecars` on RISC-V
(`RV64GC`, LP64D) across both presets (`mainnet`, `minimal`) and forks (`fulu`, `gloas`),
executing on the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) over the linked
code image (resolving `R_RISCV_RVC_JUMP` at offset `0xc` to `.local+0x18`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_compute_max_request_data_column_sidecars

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_max_request_data_column_sidecars
open Lantern.Reference
open Lantern.Reference.ComputeMaxRequestDataColumnSidecars
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec

def argsList (a : Args) : List Nat := [a.config, a.out]

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

private theorem bytes0_size : bytes0.size = 28 := by decide

/-- Linked RV64GC code byte at offset `i`, resolving `⟨0xc, ".local+0x18", "R_RISCV_RVC_JUMP"⟩`
(`c.bnez a4, 0` `0xe301` -> `c.bnez a4, +12` `0xe711`, bytes `0x11, 0xe7`). -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 == [⟨0xc, ".local+0x18", "R_RISCV_RVC_JUMP"⟩] then
      if i == 0xc then 0x11
      else if i == 0xd then 0xe7
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

private abbrev lHalf (off : Nat) : BitVec 16 := halfAt linkedByte off
private abbrev lWord (off : Nat) : BitVec 32 := wordAt linkedByte off

private theorem lw_00 : lWord 0x00 = 0x14053603#32 := by decide
private theorem lw_04 : lWord 0x04 = 0x08000693#32 := by decide
private theorem lw_08 : lWord 0x08 = 0x02d63733#32 := by decide
private theorem lh_0c : lHalf 0x0c = 0xe711#16 := by decide
private theorem lw_0e : lWord 0x0e = 0x02d60633#32 := by decide
private theorem lh_12 : lHalf 0x12 = 0xe190#16 := by decide
private theorem lh_14 : lHalf 0x14 = 0x4501#16 := by decide
private theorem lh_16 : lHalf 0x16 = 0x8082#16 := by decide
private theorem lh_18 : lHalf 0x18 = 0x4511#16 := by decide
private theorem lh_1a : lHalf 0x1a = 0x8082#16 := by decide

private abbrev mulhuOp : mul_op :=
  { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }

private abbrev mulOp : mul_op :=
  { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }

private abbrev i00 : instruction := .Make_instruction_L (.LOAD (0x140#12, .Regidx 10#5, .Regidx 12#5, false, 8))
private abbrev i04 : instruction := .Make_instruction_I (.ITYPE (0x080#12, .Regidx 0#5, .Regidx 13#5, .ADDI))
private abbrev i08 : instruction := .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 14#5, mulhuOp))
private abbrev i0c : instruction := .Make_instruction_C (.C_BNEZ (6#8, .Cregidx 6#3))
private abbrev i0e : instruction := .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 12#5, mulOp))
private abbrev i12 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev i14 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i16 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i18 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

/-! ### Exact Instruction Decodes -/

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14053603#32).run m = .ok i00 m := by
  unfold ext_decode encdec_backwards i00
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x08000693#32).run m = .ok i04 m := by
  unfold ext_decode encdec_backwards i04
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d63733#32).run m = .ok i08 m := by
  have hbits : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02d63733#32 = 3#3 := by decide
  have hmul : (encdec_mul_op_backwards 3#3).run m = .ok mulhuOp m := rfl
  unfold ext_decode encdec_backwards i08 mulhuOp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hbits, hmul,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, run_ext_m_ok m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe711#16).run m = .ok i0c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0c
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d60633#32).run m = .ok i0e m := by
  have hbits : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02d60633#32 = 0#3 := by decide
  have hmul : (encdec_mul_op_backwards 0#3).run m = .ok mulOp m := rfl
  unfold ext_decode encdec_backwards i0e mulOp
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hbits, hmul,
    run_encdec_reg_ok, run_pause_ok, run_zicfilp_off m b.bare, run_ext_m_ok m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe190#16).run m = .ok i12 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

private theorem dec_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i18 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i18
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Multiplier Arithmetic & `execute_MUL` -/

private theorem exec_MUL (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp only [Functions.xlen, run_bind, run_readGpr m s hagree, run_writeGpr, run_pure, RETIRE_SUCCESS]

private theorem mulhu_128_eq (x : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x 128#64 .High =
      BitVec.ofNat 64 ((x.toNat * 128) / 2 ^ 64) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have h128 : (128#64 : BitVec 64).toNat = 128 := rfl
  have hprod : x.toNat * 128 < 2 ^ 128 := by omega
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  simp only [Sail.BitVec.toNatInt, h128, to_bits_truncate, Sail.get_slice_int,
    Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_zero, BitVec.toNat_ofInt]
  have hmul_int : Int.ofNat x.toNat * Int.ofNat 128 = Int.ofNat (x.toNat * 128) := rfl
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1 = 64 := by decide
  rw [hmul_int, hexp129, hexp128, hexp64]
  have hmod129 : Int.ofNat (x.toNat * 128) % ↑(2 ^ 129 : Nat) = Int.ofNat (x.toNat * 128) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))
  rw [hmod129, show (Int.ofNat (x.toNat * 128)).toNat = x.toNat * 128 from rfl,
    Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hdiv64 : (x.toNat * 128) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hdiv64, Nat.mod_eq_of_lt hdiv64]

private theorem mul_128_eq (x : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x 128#64 .Low =
      BitVec.ofNat 64 ((x.toNat * 128) % 2 ^ 64) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have h128 : (128#64 : BitVec 64).toInt = 128 := rfl
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  rw [h128]
  simp only [to_bits_truncate, Sail.get_slice_int, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_ofInt,
    BitVec.toNat_setWidth]
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (((64 : Nat) : Int) - 1).toNat - 0 + 1 = 64 := by decide
  rw [hexp129, hexp128, hexp64]
  have hnonneg : 0 ≤ x.toInt * 128 % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
  have hmod_nat : (x.toInt * 128 % (2 ^ 129 : Int)).toNat % 2 ^ 128 % 2 ^ 64 % 2 ^ 64 =
      (x.toNat * 128) % 2 ^ 64 := by
    have hint_eq : x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hlt_pow : x.toNat * 128 < 2 ^ 128 := by omega
    have hmod_int : x.toInt * 128 % (2 ^ 129 : Int) % (2 ^ 128 : Int) % (2 ^ 64 : Int) =
        (((x.toNat * 128) % 2 ^ 64 : Nat) : Int) := by
      rw [hint_eq]
      by_cases hlt : x.toNat < 2 ^ 63
      · simp only [hlt, ↓reduceIte]; omega
      · simp only [hlt, ↓reduceIte]
        have hpos : 0 ≤ (2 ^ 129 : Int) + ((x.toNat : Int) - 2 ^ 64) * 128 := by omega
        have hlt2 : (2 ^ 129 : Int) + ((x.toNat : Int) - 2 ^ 64) * 128 < 2 ^ 129 := by omega
        have h1 : (((x.toNat : Int) - 2 ^ 64) * 128) % (2 ^ 129 : Int) =
            (2 ^ 129 : Int) + ((x.toNat : Int) - 2 ^ 64) * 128 := by omega
        rw [h1]
        omega
    have htoNat_eq : ∀ (a : Int) (b : Nat), 0 ≤ a → a % (2 ^ 128 : Int) % (2 ^ 64 : Int) = (b : Int) →
        a.toNat % 2 ^ 128 % 2 ^ 64 = b := by
      intro a b ha hab; omega
    have hmod64 : ((x.toNat * 128) % 2 ^ 64) % 2 ^ 64 = (x.toNat * 128) % 2 ^ 64 := Nat.mod_mod _ _
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
    exact htoNat_eq _ _ hnonneg hmod_int
  simpa using hmod_nat

/-! ### Symbolic CPU Step & SailWalk -/

def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_L (.LOAD (0x140#12, .Regidx 10#5, .Regidx 12#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 320#64, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_L (.LOAD (0x140#12, .Regidx 10#5, .Regidx 12#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 10#5 + 320#64))
  | .Make_instruction_I (.ITYPE (0x080#12, .Regidx 0#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 128#64
  | .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 14#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 14#5
        (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) / 2 ^ 64))
  | .Make_instruction_C (.C_BNEZ (6#8, .Cregidx 6#3)) =>
      if s.reg 14#5 ≠ 0#64 then { s with pc := s.pc + 12#64 } else cpuAdvance s 2
  | .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 12#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 12#5
        (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64))
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 10#5 + 320#64)) := rfl
private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 4) 13#5 128#64 := rfl
private theorem cpuStep_i08 (s : CPU) :
    cpuStep s i08 = cpuPut (cpuAdvance s 4) 14#5
      (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_i0c (s : CPU) :
    cpuStep s i0c = if s.reg 14#5 ≠ 0#64 then { s with pc := s.pc + 12#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_i0e (s : CPU) :
    cpuStep s i0e = cpuPut (cpuAdvance s 4) 12#5
      (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) } := rfl
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i18 (s : CPU) :
    cpuStep s i18 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = { s with pc := s.reg 1#5 } := rfl

def instRet (ins : instruction) : Bool := isRetIns ins

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def Board (_base : Addr) (m : SailMachine) : Prop := ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base bytes0.size ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true) ∧
  (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ### Fetch & RAM Helpers -/

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true
  | 0, _ => rfl
  | k + 1, hb => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using hb 0 (by omega), canReadSpan_of k (fun j hj => ?_)⟩
    rw [BitVec.add_assoc, show (1#64 + BitVec.ofNat 64 j) = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hb (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hfit : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  omega

private theorem img_read2 {mem : Lantern.Reference.Memory} {base : Addr}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  simp only [readValue, lHalf, halfAt]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {mem : Lantern.Reference.Memory} {base : Addr}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord off := by
  rw [readValue_four]
  simp only [read32Mem, lWord, wordAt]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 2#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 3#64 = BitVec.ofNat 64 (off + 3) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h3, h2, h1, himg (off + 3) (by omega), himg (off + 2) (by omega),
    himg (off + 1) (by omega), himg off (by omega)]

private theorem fetch_map {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hwin : RAMWindow base bytes0.size) (off k : Nat) (hk : off + k ≤ bytes0.size) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  apply himgRead
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Within
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
  rw [hnat]
  omega

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base bytes0.size)
    (off : Nat) (hoff : off < bytes0.size) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

/-! ### Opaque Per-Instruction Step Lemmas -/

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hfit_cfg : Fits a.config configSize) (hcfg_al : a.config % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s0.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.config)
    (hperm_cfg : ∀ j < 8, canRead (addr (a.config + 320) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i00) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i00) := by
  have hsz := bytes0_size
  have hpc_m2 : s0.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 0 (by omega) (by decide)
  have hwin4 : RAMWindow s0.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 0 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false →
      canReadSpan canRead (s0.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0 + 2#64 = BitVec.ofNat 64 2 from rfl]
    exact fetch_map base himgRead hwin 2 2 (by omega)
  have hread4 : readValue s0.mem s0.pc 4 = 0x14053603#32 := by
    rw [hpc, img_read4 himg 0 (by omega), lw_00]
  have hnotrvc : isRVC (readValue s0.mem s0.pc 2) = false := by
    rw [hpc, img_read2 himg 0 (by omega)]
    decide
  have hdec := dec_00 m0 hboard
  have himm320 : (0x140#12 : BitVec 12).signExtend 64 = 320#64 := by decide
  have hfit_sub : a.config + 320 + 8 ≤ 2 ^ 64 := by
    unfold Fits configSize at hfit_cfg; omega
  have hptr : s0.reg 10#5 + (0x140#12 : BitVec 12).signExtend 64 = addr (a.config + 320) := by
    rw [ha0, himm320]
    exact addr_add_nat a.config 320 (by omega)
  have hwin_cfg : RAMWindow (s0.reg 10#5 + (0x140#12 : BitVec 12).signExtend 64) 8 := by
    rw [hptr]
    refine ramWindow8_of ?_ hrw hperm_cfg
    simp only [addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.config + 320 < 2 ^ 64)]
    exact hfit_sub
  have hal_cfg : (s0.reg 10#5 + (0x140#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hptr]
    simp only [addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.config + 320 < 2 ^ 64)]
    omega
  have hspan_cfg : canReadSpan canRead (s0.reg 10#5 + (0x140#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hptr]; exact canReadSpan_of 8 hperm_cfg
  have hret := retire_gpr m0 s0 hagree hboard 4 i00 12#5 (read64Mem s0.mem (s0.reg 10#5 + 320#64)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m0 (cpuAdvance s0 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s0 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m0 (cpuAdvance s0 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m0 (cpuAdvance s0 4).pc) s0 10#5 12#5 0x140#12
      hbd hrg hrm hwin_cfg hal_cfg hspan_cfg
    simpa [i00, himm320] using hexec)
  obtain ⟨m1, hm1, hb1, hag1⟩ := hret
  refine ⟨m1, stepScalar_base m0 m1 s0 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x14053603#32 hread4 hnotrvc i00 hdec hm1, hb1, ?_⟩
  rw [cpuStep_i00]; exact hag1

private theorem step_04 {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s1.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hpc : s1.pc = base + BitVec.ofNat 64 4) :
    ∃ m2, stepScalar.run m1 = .ok (some i04) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i04) := by
  have hsz := bytes0_size
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 4 (by omega) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 4 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 4 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false →
      canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 4 + 2#64 = BitVec.ofNat 64 6 from rfl]
    exact fetch_map base himgRead hwin 6 2 (by omega)
  have hread4 : readValue s1.mem s1.pc 4 = 0x08000693#32 := by
    rw [hpc, img_read4 himg 4 (by omega), lw_04]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc, img_read2 himg 4 (by omega)]
    decide
  have hdec := dec_04 m1 hboard
  have hret := retire_gpr m1 s1 hagree hboard 4 i04 13#5 128#64 (by
    have hrg := hagree.regs.next (cpuAdvance s1 4).pc
    have hexec := exec_ITYPE (setNextPC m1 (cpuAdvance s1 4).pc) s1 hrg 0x080#12 0#5 13#5 .ADDI
    have h0 : s1.reg 0#5 = 0#64 := rfl
    have himm : (0x080#12 : BitVec 12).signExtend 64 = 128#64 := by decide
    simpa [i04, h0, himm] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x08000693#32 hread4 hnotrvc i04 hdec hm2, hb2, ?_⟩
  rw [cpuStep_i04]; exact hag2

private theorem step_08 {canRead : Addr → Nat → Bool}
    (m2 : SailMachine) (s2 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s2.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 8)
    (ha3 : s2.reg 13#5 = 128#64) :
    ∃ m3, stepScalar.run m2 = .ok (some i08) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i08) := by
  have hsz := bytes0_size
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 8 (by omega) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false →
      canReadSpan canRead (s2.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 8 + 2#64 = BitVec.ofNat 64 10 from rfl]
    exact fetch_map base himgRead hwin 10 2 (by omega)
  have hread4 : readValue s2.mem s2.pc 4 = 0x02d63733#32 := by
    rw [hpc, img_read4 himg 8 (by omega), lw_08]
  have hnotrvc : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hpc, img_read2 himg 8 (by omega)]
    decide
  have hdec := dec_08 m2 hboard
  have hret := retire_gpr m2 s2 hagree hboard 4 i08 14#5
    (BitVec.ofNat 64 (((s2.reg 12#5).toNat * (s2.reg 13#5).toNat) / 2 ^ 64)) (by
    have hrg := hagree.regs.next (cpuAdvance s2 4).pc
    have hexec := exec_MUL (setNextPC m2 (cpuAdvance s2 4).pc) s2 hrg 13#5 12#5 14#5 mulhuOp
    rw [ha3, mulhu_128_eq] at hexec
    simpa [i08, ha3, show (128#64 : BitVec 64).toNat = 128 from rfl] using hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_base m2 m3 s2 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02d63733#32 hread4 hnotrvc i08 hdec hm3, hb3, ?_⟩
  rw [cpuStep_i08]; exact hag3

private theorem step_0c {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s3.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 12) :
    ∃ m4, stepScalar.run m3 = .ok (some i0c) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i0c) := by
  have hsz := bytes0_size
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 12 (by omega) (by decide)
  have hwin2 : RAMWindow s3.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 12) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 12) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 4 (by omega)
  have hread2 : readValue s3.mem s3.pc 2 = 0xe711#16 := by
    rw [hpc, img_read2 himg 12 (by omega), lh_0c]
  have hrvc : isRVC 0xe711#16 = true := by decide
  have hdec := dec_0c m3 hboard
  let exp : instruction := .Make_instruction_B (.BTYPE (12#13, zreg, .Regidx 14#5, .BNE))
  have hz : zreg = .Regidx 0#5 := rfl
  have hcr : creg2reg_idx (.Cregidx 6#3) = .Regidx 14#5 := rfl
  have himm13 : sign_extend (m := 13) (12#9 : BitVec 9) = (12#13 : BitVec 13) := by decide
  have hret := retire_branch_expanded m3 s3 hagree hboard 2 i0c exp
    (decide (s3.reg 14#5 ≠ 0#64)) (s3.pc + 12#64)
    (by
      dsimp only [executeSupported, executeScalar, i0c, exp]
      simp [hcr, himm13])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m3 (cpuAdvance s3 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s3 2).pc
      have hexec := run_BTYPE_BNE (setNextPC m3 (cpuAdvance s3 2).pc) s3 hrg hbd 14#5 0#5 12#13
        (by decide) hpc_m2
      have h0 : s3.reg 0#5 = 0#64 := rfl
      have himm12 : (12#13 : BitVec 13).signExtend 64 = 12#64 := by decide
      simpa [exp, hz, h0, himm12] using hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_rvc m3 m4 s3 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0xe711#16 hread2 hrvc i0c hdec hm4, hb4, ?_⟩
  rw [cpuStep_i0c]
  by_cases hnz : s3.reg 14#5 ≠ 0#64
  · simpa [hnz] using hag4
  · simpa [hnz, cpuAdvance] using hag4

private theorem step_0e {canRead : Addr → Nat → Bool}
    (m4 : SailMachine) (s4 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s4.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hpc : s4.pc = base + BitVec.ofNat 64 14)
    (ha3 : s4.reg 13#5 = 128#64) :
    ∃ m5, stepScalar.run m4 = .ok (some i0e) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 i0e) := by
  have hsz := bytes0_size
  have hpc_m2 : s4.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 14 (by omega) (by decide)
  have hwin4 : RAMWindow s4.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 14) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 14 4 (by omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 14 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false →
      canReadSpan canRead (s4.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 14 + 2#64 = BitVec.ofNat 64 16 from rfl]
    exact fetch_map base himgRead hwin 16 2 (by omega)
  have hread4 : readValue s4.mem s4.pc 4 = 0x02d60633#32 := by
    rw [hpc, img_read4 himg 14 (by omega), lw_0e]
  have hnotrvc : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hpc, img_read2 himg 14 (by omega)]
    decide
  have hdec := dec_0e m4 hboard
  have hret := retire_gpr m4 s4 hagree hboard 4 i0e 12#5
    (BitVec.ofNat 64 (((s4.reg 12#5).toNat * (s4.reg 13#5).toNat) % 2 ^ 64)) (by
    have hrg := hagree.regs.next (cpuAdvance s4 4).pc
    have hexec := exec_MUL (setNextPC m4 (cpuAdvance s4 4).pc) s4 hrg 13#5 12#5 12#5 mulOp
    rw [ha3, mul_128_eq] at hexec
    simpa [i0e, ha3, show (128#64 : BitVec 64).toNat = 128 from rfl] using hexec)
  obtain ⟨m5, hm5, hb5, hag5⟩ := hret
  refine ⟨m5, stepScalar_base m4 m5 s4 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02d60633#32 hread4 hnotrvc i0e hdec hm5, hb5, ?_⟩
  rw [cpuStep_i0e]; exact hag5

private theorem step_12 {canRead : Addr → Nat → Bool}
    (m5 : SailMachine) (s5 : CPU) (base : Addr) (a : Args)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagree : StateAgrees canRead m5 s5) (hboard : ScalarBoard m5)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s5.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s5.pc = base + BitVec.ofNat 64 18)
    (ha1 : s5.reg 11#5 = addr a.out)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m6, stepScalar.run m5 = .ok (some i12) m6 ∧
      ScalarBoard m6 ∧ StateAgrees canRead m6 (cpuStep s5 i12) := by
  have hsz := bytes0_size
  have hpc_m2 : s5.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 18 (by omega) (by decide)
  have hwin2 : RAMWindow s5.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 18) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → RAMWindow s5.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 18) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false → canReadSpan canRead s5.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 18 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan canRead s5.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 18 4 (by omega)
  have hread2 : readValue s5.mem s5.pc 2 = 0xe190#16 := by
    rw [hpc, img_read2 himg 18 (by omega), lh_12]
  have hrvc : isRVC 0xe190#16 = true := by decide
  have hdec := dec_12 m5 hboard
  have hwin_o : RAMWindow (s5.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_o; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega)
      hrw hperm_o
  have hal_o : (s5.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), ho_al]
  let pc := (cpuAdvance s5 2).pc
  let next := setNextPC m5 pc
  have boardNext := hboard.of_system (SystemRegistersAgree.setNextPC m5 pc)
  have regsNext := hagree.regs.next pc
  have ramNext := hagree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s5 12#5 11#5 0#12 boardNext regsNext ramNext hwin_o hal_o
  have hexpand : (executeSupported i12).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8)))) next := by
    dsimp only [executeSupported, executeScalar, i12]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hret : (retireScalar 2 i12).run m5 = .ok true (setPC written pc) := by
    dsimp only [next, pc] at hexec hexpand
    simp only [retireScalar, run_bind, run_get_arch_pc m5 s5 hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s5 2).pc (by rw [hregs]; exact lookup_setNextPC m5 _)]
  have hb6 := (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  have hag6 : StateAgrees canRead (setPC written pc) (cpuStep s5 i12) := by
    rw [cpuStep_i12]
    simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hram'
    exact ⟨⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩, hram'.of_mem_eq rfl⟩
  exact ⟨setPC written pc, stepScalar_rvc m5 (setPC written pc) s5 hagree hboard hpc_m2 hwin2 hwin4
    hmap2 hmap4 0xe190#16 hread2 hrvc i12 hdec hret, hb6, hag6⟩

private theorem step_li {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hw : BitVec 16)
    (imm6 : BitVec 6) (i : instruction)
    (hi : i = .Make_instruction_C (.C_LI (imm6, .Regidx 10#5)))
    (hoff : off + 4 ≤ bytes0.size)
    (hlh : lHalf off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok i m)
    (himm_eq : (imm6.signExtend 12).signExtend 64 = imm6.signExtend 64)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ k < bytes0.size, s.mem (base + BitVec.ofNat 64 k) = linkedByte k)
    (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (heven : off % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 2) 10#5 (imm6.signExtend 64)) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 4 hoff
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc, img_read2 himg off (by omega), hlh]
  let exp : instruction := .Make_instruction_I (.ITYPE (imm6.signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i exp 10#5 (imm6.signExtend 64)
    (by
      rw [hi]; simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        (imm6.signExtend 12) 0#5 10#5 .ADDI
      have hzero : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]
      rw [hz]
      simpa [hzero, himm_eq] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    hw hread2 hrvc i hdec hm', hb', hag'⟩

private theorem step_ret_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off + 2 ≤ bytes0.size) (hlh : lHalf off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ k < bytes0.size, s.mem (base + BitVec.ofNat 64 k) = linkedByte k)
    (himgRead : ∀ q, Within base.toNat bytes0.size q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hmod4_2 : off % 4 = 2)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i16) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) (by omega)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 2) hoff
  have hnotalign : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hpc, is_aligned_offset_eq base bytes0.size off hba hwin.noWrap (by omega)]
    simp [hmod4_2]
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro h; rw [hnotalign] at h; cases h
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 hoff
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro h; rw [hnotalign] at h; cases h
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off hoff, hlh]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_16 m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hret := retire_jump_expanded m s hagree hboard 2 i16 exp (s.reg 1#5)
    (by
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      simp [executeSupported, executeScalar, exp, zeros, hz])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      exact run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m (cpuAdvance s 2).pc) hra)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc i16 hdec hm', hb', ?_⟩
  rw [cpuStep_i16]; exact hag'

/-! ### Full Execution Theorem & Contract Proofs -/

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr (base + j)) := by
  unfold Fits at hfit
  unfold Within
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      e.execRun = SailWalk e.canRead ∧
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr (a.config + 320), 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
        else []) ∧
      Contract.calls e evs = [] ∧
      evs.length = (if u64At m (a.config + 320) * 128 < 2 ^ 64 then 8 else 6) ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f.cpu evs) ∧
      Contract.Returned e f := by
  rcases hent with ⟨hcfg_al, ho_al, hfit_cfg, hfit_o, hapart⟩
  rcases hadm with ⟨hfix, hadm_base⟩
  rcases hfix with ⟨htb, heoff, hview, hboard_eq, hplaced, himgRead, hrw, hexec0⟩
  have hsz := bytes0_size
  have hcs : configSize = 1928 := rfl
  dsimp only [Board, Loaded] at hboard_eq hplaced
  have hboard0 : ScalarBoard e.sail := by rw [← hboard_eq]; exact hadm_base.board
  have hag0 : StateAgrees e.canRead e.sail e.cpu := by rw [← hview]; exact hadm_base.view
  have hpl : RAMWindow e.base bytes0.size ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    rw [← hplaced]; exact hadm_base.placed
  rcases hpl with ⟨hwin, hba, himg_cpu⟩
  have himgR : ∀ q, Within e.base.toNat bytes0.size q → e.canRead q 1 = true := by
    rw [← himgRead]; exact hadm_base.imageRead
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm_base.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hadm_base.pc, heoff]
  have ha0 : e.cpu.reg 10#5 = addr a.config := by
    have h := hadm_base.argRegs 0 (by simp [argsList])
    simpa [argsList, addr] using h
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    have h := hadm_base.argRegs 1 (by simp [argsList])
    simpa [argsList, addr] using h
  have hfit_cfg320 : Fits (a.config + 320) 8 := by
    unfold Fits at hfit_cfg ⊢; rw [hcs] at hfit_cfg; omega
  have hperm_cfg : ∀ j < 8, e.canRead (addr (a.config + 320) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    rw [addr_add_nat (a.config + 320) j (by unfold Fits at hfit_cfg320; omega)]
    exact hadm_base.readPerm _ (by
      change Within a.config configSize (addr (a.config + 320 + j))
      unfold Fits at hfit_cfg; rw [hcs] at hfit_cfg ⊢
      unfold Within addr
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + 320 + j < 2 ^ 64)]
      omega)
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
    exact (hadm_base.writePerm _ (within_of_add hfit_o hj)).1
  have hpres0 : ∀ r ∈ lp64dPreservedRegs, e.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun _ _ => rfl
  -- Step 0: ld a2, 320(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 e.sail e.cpu e.base a hfit_cfg hcfg_al hag0 hboard0
    hwin hba himg_cpu himgR hrw hpc0 ha0 hperm_cfg
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq, cpuStep_i00, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i00, cpuPut_mem, cpuAdvance_mem]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + 320)) := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg]
    simp only [show (12#5 : Reg) = 0 ↔ False from by decide, ite_false, ite_true, cpuAdvance]
    have hmem_eq : e.cpu.mem = m := funext hmem0
    have himm320 : (320#64 : BitVec 64) = BitVec.ofNat 64 320 := rfl
    have hptr : addr a.config + 320#64 = addr (a.config + 320) := by
      rw [himm320]; exact addr_add_nat a.config 320 (by unfold Fits at hfit_cfg320; omega)
    rw [hmem_eq, ha0, hptr, read64Mem_eq_ofNat_u64At m (a.config + 320) hfit_cfg320]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_i00, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 12#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]
  -- Step 1: addi a3, zero, 128
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_04 m1 s1 e.base hag1 hb1 hwin hba (hs1_mem ▸ himg_cpu) himgR hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i04 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs2_eq, cpuStep_i04, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, cpuStep_i04, cpuPut_mem, cpuAdvance_mem]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by rw [hs2_eq, cpuStep_i04, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + 320)) := by
    rw [hs2_eq, cpuStep_i04, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = 128#64 := by rw [hs2_eq, cpuStep_i04, cpuPut_reg]; simp
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_eq, cpuStep_i04, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2_eq, cpuStep_i04, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs2_eq, cpuStep_i04, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs1_pres r hr
  -- Step 2: mulhu a4, a2, a3
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_08 m2 s2 e.base hag2 hb2 hwin hba (hs2_mem ▸ hs1_mem ▸ himg_cpu)
    himgR hs2_pc hs2_a3
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i08 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs3_eq, cpuStep_i08, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq, cpuStep_i08, cpuPut_mem, cpuAdvance_mem]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3_eq, cpuStep_i08, cpuPut_reg]; simp [hs2_a1]
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + 320)) := by
    rw [hs3_eq, cpuStep_i08, cpuPut_reg]; simp [hs2_a2]
  have hs3_a3 : s3.reg 13#5 = 128#64 := by rw [hs3_eq, cpuStep_i08, cpuPut_reg]; simp [hs2_a3]
  have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 ((u64At m (a.config + 320) * 128) / 2 ^ 64) := by
    rw [hs3_eq, cpuStep_i08, cpuPut_reg]
    simp [hs2_a2, hs2_a3, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Lantern.Reference.ComputeMaxRequestDataColumnSidecars.u64At_lt m (a.config + 320))]
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_i08, cpuPut_reg]; simp [hs2_ra]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_i08, cpuPut_reg]; simp [hs2_sp]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuStep_i08, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 14#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5
    · simp [h0, CPU.reg]
    · simp [hne, h0]; exact hs2_pres r hr
  -- Step 3: c.bnez a4, +12
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_0c m3 s3 e.base hag3 hb3 hwin hba
    (hs3_mem ▸ hs2_mem ▸ hs1_mem ▸ himg_cpu) himgR hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i0c := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hlt_u : u64At m (a.config + 320) < 2 ^ 64 :=
    Lantern.Reference.ComputeMaxRequestDataColumnSidecars.u64At_lt m (a.config + 320)
  have hdiv_lt : (u64At m (a.config + 320) * 128) / 2 ^ 64 < 2 ^ 64 := by omega
  by_cases hno_ovf : u64At m (a.config + 320) * 128 < 2 ^ 64
  · -- Non-overflow path (8 steps)
    have ha4_zero : s3.reg 14#5 = 0#64 := by
      rw [hs3_a4, Nat.div_eq_of_lt hno_ovf]
    have hs4_val : s4 = cpuAdvance s3 2 := by
      rw [hs4_eq, cpuStep_i0c, ite_eq_right (by simp [ha4_zero])]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 14 := by
      rw [hs4_val]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_val, cpuAdvance_mem, hs3_mem, hs2_mem, hs1_mem]
    have hs4_a1 : s4.reg 11#5 = addr a.out := by rw [hs4_val]; exact hs3_a1
    have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + 320)) := by rw [hs4_val]; exact hs3_a2
    have hs4_a3 : s4.reg 13#5 = 128#64 := by rw [hs4_val]; exact hs3_a3
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_val]; exact hs3_ra
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_val]; exact hs3_sp
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_val]; exact hs3_pres r hr
    -- Step 4: mul a2, a2, a3
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_0e m4 s4 e.base hag4 hb4 hwin hba (hs4_mem ▸ himg_cpu)
      himgR hs4_pc hs4_a3
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i0e := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 18 := by
      rw [hs5_eq, cpuStep_i0e, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_i0e, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a1 : s5.reg 11#5 = addr a.out := by rw [hs5_eq, cpuStep_i0e, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + 320) * 128) := by
      rw [hs5_eq, cpuStep_i0e, cpuPut_reg]
      simp [hs4_a2, hs4_a3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_u, Nat.mod_eq_of_lt hno_ovf]
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuStep_i0e, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuStep_i0e, cpuPut_reg]; simp [hs4_sp]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_i0e, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 12#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs4_pres r hr
    -- Step 5: c.sd a2, 0(a1)
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_12 m5 s5 e.base a hfit_o ho_al hag5 hb5 hwin hba
      (hs5_mem ▸ himg_cpu) himgR hrw hs5_pc hs5_a1 hperm_o
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i12 := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs6_eq, cpuStep_i12]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 (u64At m (a.config + 320) * 128)) := by
      rw [hs6_eq, cpuStep_i12, hs5_a1, hs5_a2]
      dsimp only [cpuAdvance]
      rw [hs5_mem, show e.cpu.mem = m from funext hmem0]
    have hs6_img : ∀ k < bytes0.size, s6.mem (e.base + BitVec.ofNat 64 k) = linkedByte k := by
      intro k hk
      rw [hs6_mem, store64Mem_outside m a.out _ hfit_o _ (fun hw =>
        hadm_base.dataApart _ hw (by
          dsimp only [Contract.image]; rw [htb]
          have hno := hwin.noWrap
          unfold Within
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : e.base.toNat + k < 2 ^ 64)]
          omega))]
      rw [← hmem0]
      exact himg_cpu k hk
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuStep_i12]; exact hs5_ra
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuStep_i12]; exact hs5_sp
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq, cpuStep_i12]; exact hs5_pres r hr
    -- Step 6: c.li a0, 0
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_li m6 s6 e.base 20 0x4501#16 0#6 i14 rfl
      (by rw [hsz]; decide) lh_14 (by decide) (dec_14 m6 hb6) (by decide)
      hag6 hb6 hwin hba hs6_img himgR hs6_pc (by decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i14 := ⟨_, rfl⟩
    rw [show (0#6 : BitVec 6).signExtend 64 = 0#64 from by decide, ← cpuStep_i14, ← hs7_eq] at hag7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs7_eq, cpuStep_i14, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = s6.mem := by rw [hs7_eq, cpuStep_i14, cpuPut_mem, cpuAdvance_mem]
    have hs7_a0 : s7.reg 10#5 = 0#64 := by rw [hs7_eq, cpuStep_i14, cpuPut_reg]; simp
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq, cpuStep_i14, cpuPut_reg]; simp [hs6_ra]
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuStep_i14, cpuPut_reg]; simp [hs6_sp]
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7_eq, cpuStep_i14, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs6_pres r hr
    -- Step 7: c.jr ra
    have hra_even : (s7.reg 1#5).toNat % 2 = 0 := by rw [hs7_ra]; exact hadm_base.raEven
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_ret_at m7 s7 e.base 22
      (by rw [hsz]; decide) lh_16 hag7 hb7 hwin hba (hs7_mem ▸ hs6_img)
      himgR hs7_pc (by decide) hra_even
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i16 := ⟨_, rfl⟩
    rw [← hs8_eq] at hag8
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i04, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i08, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0c, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i0e, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i12, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i14, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i16, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m8 s8 evs :=
      .step rfl hm1 hs1_eq hag1
        (.step rfl hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3
            (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5
                (.step rfl hm6 hs6_eq hag6
                  (.step rfl hm7 hs7_eq hag7
                    (.last rfl hm8 hs8_eq hag8)))))))
    have hptr_cfg : e.cpu.reg 10#5 + 320#64 = addr (a.config + 320) := by
      rw [ha0]; exact addr_add_nat a.config 320 (by unfold Fits at hfit_cfg320; omega)
    have hreads_eq : Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr (a.config + 320), 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, hptr_cfg, hs5_a1]
    have hwrites_eq : Contract.dataBytes e true evs =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, hptr_cfg, hs5_a1]
    have hstatus : (s8.reg 10#5).toNat = 0 := by
      rw [hs8_eq, cpuStep_i16]; change (s7.reg 10#5).toNat = 0; rw [hs7_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hs8_mem : s8.mem = s6.mem := by
      rw [hs8_eq, cpuStep_i16]; exact hs7_mem
    have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e s8 evs) := by
      refine
        { result := ?_
          writes := ?_
          reads := ?_
          unchanged := fun p hnw _ _ => by
            dsimp only [Contract.project]
            rw [hs8_mem, hs6_mem, store64Mem_outside m a.out _ hfit_o p hnw]
          rollback := fun hst => by simp [Contract.project, hstatus] at hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by simp [Contract.project, hcalls] at hc
          stack := by simp [Contract.project, hstk]
          steps := by simp [Contract.project, evs, stepBound]
          effects := rfl }
      · dsimp only [spec, Contract.project]
        change ComputeMaxRequestDataColumnSidecars.result m a (s8.reg 10#5).toNat s8.mem
        rw [result_no_overflow hno_ovf]
        refine ⟨hstatus, hno_ovf, ?_⟩
        rw [hs8_mem, hs6_mem, u64At_store64Mem m a.out _ hfit_o, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hno_ovf]
      · intro p hp
        dsimp only [Contract.project] at hp
        rw [hwrites_eq, List.mem_filter] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
        exact Or.inl (within_of_add hfit_o hj)
      · intro p hp
        dsimp only [Contract.project] at hp
        rw [hreads_eq, List.mem_filter] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        refine Or.inl ?_
        rw [addr_add_nat (a.config + 320) j (by unfold Fits at hfit_cfg320; omega)]
        change Within a.config configSize (addr (a.config + 320 + j))
        unfold Fits at hfit_cfg; rw [hcs] at hfit_cfg ⊢
        unfold Within addr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + 320 + j < 2 ^ 64)]
        omega
    have hret : Contract.Returned e ⟨m8, s8⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hs8_eq, cpuStep_i16]; exact hs7_ra
      · intro r hr; rw [hs8_eq, cpuStep_i16]; exact hs7_pres r hr
    exact ⟨⟨m8, s8⟩, evs, hexec0, hwalk, hreads_eq, by simp [hno_ovf, hwrites_eq], hcalls,
      by simp [evs, hno_ovf], hguar, hret⟩
  · -- Overflow path (6 steps)
    have hge : 2 ^ 64 ≤ u64At m (a.config + 320) * 128 := Nat.le_of_not_lt hno_ovf
    have hdiv_ge : 1 ≤ (u64At m (a.config + 320) * 128) / 2 ^ 64 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have ha4_nz : s3.reg 14#5 ≠ 0#64 := by
      rw [hs3_a4]
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt] at htn
      omega
    have hs4_val : s4 = { s3 with pc := s3.pc + 12#64 } := by
      rw [hs4_eq, cpuStep_i0c, ite_eq_left ha4_nz]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 24 := by
      rw [hs4_val]; dsimp only; rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_val]; exact hs3_mem ▸ hs2_mem ▸ hs1_mem
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_val]; exact hs3_ra
    have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_val]; exact hs3_sp
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs4_val]; exact hs3_pres r hr
    -- Step 4: c.li a0, 4
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_li m4 s4 e.base 24 0x4511#16 4#6 i18 rfl
      (by rw [hsz]; decide) lh_18 (by decide) (dec_18 m4 hb4) (by decide)
      hag4 hb4 hwin hba (hs4_mem ▸ himg_cpu) himgR hs4_pc (by decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i18 := ⟨_, rfl⟩
    rw [show (4#6 : BitVec 6).signExtend 64 = 4#64 from by decide, ← cpuStep_i18, ← hs5_eq] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 26 := by
      rw [hs5_eq, cpuStep_i18, cpuPut, writeRegCpu]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_i18, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a0 : s5.reg 10#5 = 4#64 := by rw [hs5_eq, cpuStep_i18, cpuPut_reg]; simp
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuStep_i18, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuStep_i18, cpuPut_reg]; simp [hs4_sp]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_i18, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      by_cases h0 : BitVec.ofNat 5 r = 0#5
      · simp [h0, CPU.reg]
      · simp [hne, h0]; exact hs4_pres r hr
    -- Step 5: c.jr ra
    have hra_even : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_ra]; exact hadm_base.raEven
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_ret_at m5 s5 e.base 26
      (by rw [hsz]; decide) lh_1a hag5 hb5 hwin hba (hs5_mem ▸ himg_cpu)
      himgR hs5_pc (by decide) hra_even
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i16 := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i04, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i08, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0c, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i18, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i16, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m6 s6 evs :=
      .step rfl hm1 hs1_eq hag1
        (.step rfl hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3
            (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5
                (.last rfl hm6 hs6_eq hag6)))))
    have hptr_cfg : e.cpu.reg 10#5 + 320#64 = addr (a.config + 320) := by
      rw [ha0]; exact addr_add_nat a.config 320 (by unfold Fits at hfit_cfg320; omega)
    have hreads_eq : Contract.dataBytes e false evs =
        ((DataAccess.addresses ⟨false, addr (a.config + 320), 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, hptr_cfg]
    have hwrites_eq : Contract.dataBytes e true evs = [] := by
      unfold Contract.dataBytes
      simp [evs, dataAccessesAt, hptr_cfg]
    have hstatus : (s6.reg 10#5).toNat = 4 := by
      rw [hs6_eq, cpuStep_i16]; change (s5.reg 10#5).toNat = 4; rw [hs5_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hs6_mem : s6.mem = e.cpu.mem := by
      rw [hs6_eq, cpuStep_i16]; exact hs5_mem
    have hguar : spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e s6 evs) := by
      refine
        { result := ?_
          writes := fun p hp => by dsimp only [Contract.project] at hp; rw [hwrites_eq] at hp; cases hp
          reads := ?_
          unchanged := fun p _ _ _ => by dsimp only [Contract.project]; rw [hs6_mem, hmem0 p]
          rollback := fun _ p _ => by dsimp only [Contract.project]; rw [hs6_mem, hmem0 p]
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by simp [Contract.project, hcalls] at hc
          stack := by simp [Contract.project, hstk]
          steps := by simp [Contract.project, evs, stepBound]
          effects := rfl }
      · dsimp only [spec, Contract.project]
        change ComputeMaxRequestDataColumnSidecars.result m a (s6.reg 10#5).toNat s6.mem
        rw [result_overflow hge]
        exact ⟨hstatus, fun p => by rw [hs6_mem, hmem0 p]⟩
      · intro p hp
        dsimp only [Contract.project] at hp
        rw [hreads_eq, List.mem_filter] at hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        refine Or.inl ?_
        rw [addr_add_nat (a.config + 320) j (by unfold Fits at hfit_cfg320; omega)]
        change Within a.config configSize (addr (a.config + 320 + j))
        unfold Fits at hfit_cfg; rw [hcs] at hfit_cfg ⊢
        unfold Within addr
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + 320 + j < 2 ^ 64)]
        omega
    have hret : Contract.Returned e ⟨m6, s6⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hs6_eq, cpuStep_i16]; exact hs5_ra
      · intro r hr; rw [hs6_eq, cpuStep_i16]; exact hs5_pres r hr
    exact ⟨⟨m6, s6⟩, evs, hexec0, hwalk, hreads_eq, by simp [hno_ovf, hwrites_eq], hcalls,
      by simp [evs, hno_ovf], hguar, hret⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro (e : Contract.Env) m a hent hadm
  obtain ⟨f, evs, hexec, hwalk, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
  have hwalk_exec : e.execRun e.sail e.cpu f.sail f.cpu evs := by rw [hexec]; exact hwalk
  refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hwalk_exec, rfl⟩⟩, ?_⟩
  rintro f' run ⟨evs', hwalk', rfl⟩
  have hwalk'' : e.execRun e.sail e.cpu f'.sail f'.cpu evs' := hwalk'
  rw [hexec] at hwalk''
  obtain ⟨hm_eq, hs_eq, rfl⟩ := SailWalk.unique hwalk hwalk''
  have hf_eq : f' = f := by
    clear hwalk hwalk' hwalk'' hguar hret
    cases f'; cases f; dsimp only at hm_eq hs_eq; rw [hm_eq, hs_eq]
  subst hf_eq
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_readable_eq {m1 m2 : Lantern.Reference.Memory} {a : Args}
    (h : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p)
    (hfit : Fits a.config configSize) :
    u64At m1 (a.config + 320) = u64At m2 (a.config + 320) := by
  have hbyte : ∀ j < 8, byteAt m1 (a.config + 320 + j) = byteAt m2 (a.config + 320 + j) := by
    intro j hj
    unfold byteAt
    congr 1
    exact h (addr (a.config + 320 + j)) (by
      have hcs : configSize = 1928 := rfl
      change Within a.config configSize (addr (a.config + 320 + j))
      unfold Fits at hfit; rw [hcs] at hfit ⊢
      unfold Within addr
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + 320 + j < 2 ^ 64)]
      omega) (by dsimp only [spec]; exact not_false)
  simp only [u64At, readLE, Nat.add_assoc]
  rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem hex1 hex2
  obtain ⟨f1', evs1, hexec1, hwalk1, hr1, hw1, hc1, hs1, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f2', evs2, hexec2, hwalk2, hr2, hw2, hc2, hs2, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  rw [hexec1] at hw1'
  rw [hexec2] at hw2'
  obtain ⟨hm1, hs1_eq, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨hm2, hs2_eq, rfl⟩ := SailWalk.unique hwalk2 hw2'
  have hf1 : f₁ = f1' := by
    clear hwalk1 hw1' hwalk2 hw2'; cases f₁; cases f1'; dsimp only at hm1 hs1_eq; rw [hm1, hs1_eq]
  have hf2 : f₂ = f2' := by
    clear hwalk1 hw1' hwalk2 hw2'; cases f₂; cases f2'; dsimp only at hm2 hs2_eq; rw [hm2, hs2_eq]
  subst hf1; subst hf2
  have hcfg_eq : u64At m₁ (a.config + 320) = u64At m₂ (a.config + 320) :=
    u64At_eq_of_readable_eq hmem hent1.2.2.1
  rcases hpub with ⟨hbase, htb, _heoff, hbound, _hpc, _hra, hsp, _hregs⟩
  have hs_iff : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := fun p => by
    simp only [Contract.stack, hsp, hbound]
  have hi_iff : ∀ p, Contract.image e₁ p ↔ Contract.image e₂ p := fun p => by
    simp only [Contract.image, Within, hbase, htb]
  have hdec_iff : ∀ {P Q : Prop} [dp : Decidable P] [dq : Decidable Q],
      (P ↔ Q) → @decide P dp = @decide Q dq := by
    intro P Q dp dq h
    by_cases hp : P
    · simp [hp, h.mp hp]
    · simp [hp, mt h.mpr hp]
  dsimp only [Contract.project]
  rw [hr1, hr2, hw1, hw2, hc1, hc2, hs1, hs2, hcfg_eq]
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · apply List.filter_congr
    intro p _
    rw [hdec_iff (hs_iff p), hdec_iff (hi_iff p)]
  · by_cases hlt : u64At m₂ (a.config + 320) * 128 < 2 ^ 64
    · simp only [hlt, ↓reduceIte]
      apply List.filter_congr
      intro p _
      rw [hdec_iff (hs_iff p), hdec_iff (hi_iff p)]
    · simp only [hlt, ↓reduceIte]

private theorem range'_pairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private theorem pairwise_append_disjoint {l1 l2 : List Nat}
    (h1 : l1.Pairwise (fun x y => (x == y) = false))
    (h2 : l2.Pairwise (fun x y => (x == y) = false))
    (hdisj : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) :
    (l1 ++ l2).Pairwise (fun x y => (x == y) = false) := by
  rw [List.pairwise_append]
  refine ⟨h1, h2, fun x hx y hy => ?_⟩
  simp [hdisj x hx y hy]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let nvBase : Addr := 0x80001000#64
  let nvSp   : Addr := 0x80010000#64
  let nvRa   : Addr := 0x80002000#64
  let nvArgs : Args := ⟨.mainnet, 0x80020000, 0x80030000⟩
  let nvMem : Lantern.Reference.Memory := fun p =>
    if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000101c then linkedByte (p.toNat - 0x80001000)
    else 0#8
  let nvCanRead : Addr → Nat → Bool := fun p n =>
    n == 1 &&
      ((0x80001000 ≤ p.toNat && p.toNat < 0x8000101c) ||
       (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + configSize) ||
       (0x80030000 ≤ p.toNat && p.toNat < 0x80030008))
  let nvRegs : Reg → Addr := fun r =>
    if r == 1#5 then nvRa
    else if r == 2#5 then nvSp
    else if r == 10#5 then addr nvArgs.config
    else if r == 11#5 then addr nvArgs.out
    else 0#64
  let nvCpu : CPU := { pc := nvBase, regs := nvRegs, mem := nvMem }
  let nvAddrs : List Nat :=
    List.range' 0x80001000 28 ++ List.range' 0x80020000 configSize ++ List.range' 0x80030000 8
  let nvSail : SailMachine :=
    scalarStateInit nvBase nvRegs
      (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))
  have hboard : ScalarBoard nvSail := scalarStateInit_board _ _ _
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu _
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    refine pairwise_append_disjoint (pairwise_append_disjoint (range'_pairwise _ _) (range'_pairwise _ _) ?_)
      (range'_pairwise _ _) ?_
    · intro x hx y hy
      rw [List.mem_range'] at hx hy
      unfold configSize at hy; omega
    · intro x hx y hy
      rw [List.mem_append, List.mem_range', List.mem_range'] at hx
      rw [List.mem_range'] at hy
      unfold configSize at hx
      rcases hx with hx | hx <;> omega
  have hram : RAMAgrees nvCanRead nvMem nvSail := by
    intro p hp
    have hp_nat : ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000101c) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize)) ∨
        (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008) := by
      dsimp only [nvCanRead] at hp; simpa using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      rcases hp_nat with (h | h) | h
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_range'.mpr ⟨p.toNat - 0x80001000, by omega, by omega⟩))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_range'.mpr ⟨p.toNat - 0x80020000, by omega, by omega⟩))
      · exact List.mem_append_right _
          (List.mem_range'.mpr ⟨p.toNat - 0x80030000, by omega, by omega⟩)
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanRead
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte i := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hi28 : i < 28 := by rw [show bytes0.size = 28 from rfl] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      dsimp only [nvBase]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x8000101c := by omega
    simp [nvCpu, nvMem, hnat, hc]
  have hnv_rw : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := by
    intro q hq
    have hq' : ((0x80001000 ≤ q.toNat ∧ q.toNat < 0x8000101c) ∨
        (0x80020000 ≤ q.toNat ∧ q.toNat < 0x80020000 + configSize)) ∨
        (0x80030000 ≤ q.toNat ∧ q.toNat < 0x80030008) := by
      dsimp only [e, nvCanRead] at hq; simpa using hq
    have hcs : configSize = 1928 := rfl
    rw [hcs] at hq'
    rcases hq' with (h | h) | h <;> exact ⟨by omega, by omega⟩
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by decide, by unfold Fits configSize nvArgs; decide,
    by unfold Fits nvArgs; decide, by unfold Apart configSize nvArgs; decide⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, hnv_rw, rfl⟩, ?_⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase, show bytes0.size = 28 from rfl] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x8000101c := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, this]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, nvArgs] at hx; rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hp hc => by
        change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2]
      writePerm := fun p hp => by
        change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008 at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2] }

end Lantern.Proofs.RISCV64.lantern_compute_max_request_data_column_sidecars

namespace Lantern.RISCV64.lantern_compute_max_request_data_column_sidecars

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeMaxRequestDataColumnSidecars.Args :=
  Lantern.Proofs.RISCV64.lantern_compute_max_request_data_column_sidecars.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeMaxRequestDataColumnSidecars.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_compute_max_request_data_column_sidecars.stepBound

theorem equal :
    Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_compute_max_request_data_column_sidecars.equal

theorem publicTrace :
    Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_compute_max_request_data_column_sidecars.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_compute_max_request_data_column_sidecars.nonVacuity

end Lantern.RISCV64.lantern_compute_max_request_data_column_sidecars
end
