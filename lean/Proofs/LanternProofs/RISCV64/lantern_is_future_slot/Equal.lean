import LanternReference.IsFutureSlot
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_future_slotImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_is_future_slot` on RISC-V (`RV64GC`, LP64D)
against `Lantern.Reference.IsFutureSlot.spec`, executing on the pinned Sail model
(`Lantern.Models.RISCV64.stepScalar`) over `bytes0` with all three `R_RISCV_BRANCH`
relocations (`+0xc -> .local+0x1a`, `+0x16 -> .local+0x1c`, `+0x24 -> .local+0x2a`) resolved,
across all 8 forks (`phase0`..`gloas`) and both presets (`mainnet`, `minimal`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_is_future_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_future_slot
open Lantern.Reference
open Lantern.Reference.IsFutureSlot
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.IsFutureSlot.spec

def argsList (a : Args) : List Nat := [a.store, a.slot, a.current_time_ms]

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 13

private theorem bytes0_size : bytes0.size = 48 := by decide

/-- Apply the 3 `R_RISCV_BRANCH` relocations in `relocations0`:
    - `⟨0xc, ".local+0x1a", "R_RISCV_BRANCH"⟩`: `0x00089063` -> `0x00089763` (`bne a7, zero, +14`), patching byte `0xd` to `0x97`.
    - `⟨0x16, ".local+0x1c", "R_RISCV_BRANCH"⟩`: `0x0106f063` -> `0x0106f363` (`bgeu a3, a6, +6`), patching byte `0x17` to `0xf3`.
    - `⟨0x24, ".local+0x2a", "R_RISCV_BRANCH"⟩`: `0x01077063` -> `0x01077363` (`bgeu a4, a6, +6`), patching byte `0x25` to `0x73`. -/
private def imgByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 =
        [⟨0xc, ".local+0x1a", "R_RISCV_BRANCH"⟩,
         ⟨0x16, ".local+0x1c", "R_RISCV_BRANCH"⟩,
         ⟨0x24, ".local+0x2a", "R_RISCV_BRANCH"⟩] then
      if i = 0xd then 0x97
      else if i = 0x17 then 0xf3
      else if i = 0x25 then 0x73
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

private def imgHalf (off : Nat) : BitVec 16 :=
  (imgByte (off + 1)).append (imgByte off)

private def imgWord (off : Nat) : BitVec 32 :=
  (((imgByte (off + 3)).append (imgByte (off + 2))).append (imgByte (off + 1))).append (imgByte off)

private theorem iw_00 : imgWord 0x00 = 0x1a053803#32 := by decide
private theorem iw_04 : imgWord 0x04 = 0x0305b8b3#32 := by decide
private theorem iw_08 : imgWord 0x08 = 0x030586b3#32 := by decide
private theorem iw_0c : imgWord 0x0c = 0x00089763#32 := by decide
private theorem iw_10 : imgWord 0x10 = 0x01053803#32 := by decide
private theorem ih_14 : imgHalf 0x14 = 0x96c2#16 := by decide
private theorem iw_16 : imgWord 0x16 = 0x0106f363#32 := by decide
private theorem ih_1a : imgHalf 0x1a = 0x56fd#16 := by decide
private theorem iw_1c : imgWord 0x1c = 0x28053803#32 := by decide
private theorem iw_20 : imgWord 0x20 = 0x01060733#32 := by decide
private theorem iw_24 : imgWord 0x24 = 0x01077363#32 := by decide
private theorem iw_2a : imgWord 0x2a = 0x00d73533#32 := by decide
private theorem ih_2e : imgHalf 0x2e = 0x8082#16 := by decide

private abbrev i00 : instruction := .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i04 : instruction :=
  .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 17#5,
    { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i08 : instruction :=
  .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 13#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i0c : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 0#5, .Regidx 17#5, .BNE))
private abbrev i10 : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i14 : instruction := .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 16#5))
private abbrev i16 : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 13#5, .BGEU))
private abbrev i1a : instruction := .Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))
private abbrev i1c : instruction := .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8))
private abbrev i20 : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 12#5, .Regidx 14#5, .ADD))
private abbrev i24 : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 14#5, .BGEU))
private abbrev i2a : instruction := .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 14#5, .Regidx 10#5, .SLTU))
private abbrev iRet : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

/-! ### Exact Instruction Decodes -/

private theorem run_ext_m_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  have hm := b.misa
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m hm]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1a053803#32).run m = .ok i00 m := by
  unfold ext_decode encdec_backwards i00
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0305b8b3#32).run m = .ok i04 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x0305b8b3#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i04
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_ext_m_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x030586b3#32).run m = .ok i08 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x030586b3#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i08
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_ext_m_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00089763#32).run m = .ok i0c m := by
  unfold ext_decode encdec_backwards i0c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01053803#32).run m = .ok i10 m := by
  unfold ext_decode encdec_backwards i10
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x96c2#16).run m = .ok i14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0106f363#32).run m = .ok i16 m := by
  unfold ext_decode encdec_backwards i16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x56fd#16).run m = .ok i1a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1a
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x28053803#32).run m = .ok i1c m := by
  unfold ext_decode encdec_backwards i1c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01060733#32).run m = .ok i20 m := by
  unfold ext_decode encdec_backwards i20
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01077363#32).run m = .ok i24 m := by
  unfold ext_decode encdec_backwards i24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_2a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00d73533#32).run m = .ok i2a m := by
  unfold ext_decode encdec_backwards i2a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

/-! ### Arithmetic & `execute_MUL` Helpers -/

private theorem mult_unsigned_high (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only [Sail.BitVec.toNatInt]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    have : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp129 : x.toNat * y.toNat < 2 ^ 129 := by omega
  apply BitVec.eq_of_toNat_eq
  have hcast : Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) := by
    simp [Int.ofNat_eq_natCast, Int.natCast_mul]
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1) = 64 := rfl
  rw [hcast, hn1, hn2, hn3, BitVec.ofInt_natCast]
  have h129 : (BitVec.ofNat 129 (x.toNat * y.toNat)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp129]
  have h128 : (BitVec.extractLsb' 0 128 (BitVec.ofNat 129 (x.toNat * y.toNat))).toNat = x.toNat * y.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h129, Nat.mod_eq_of_lt hp]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

private theorem toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

/-! ### Symbolic CPU Execution & Walk -/

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 416#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 640#64, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (416#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 17#5,
      { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 17#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64))
  | .Make_instruction_M (.MUL (.Regidx 16#5, .Regidx 11#5, .Regidx 13#5,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 13#5 (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64))
  | .Make_instruction_B (.BTYPE (14#13, .Regidx 0#5, .Regidx 17#5, .BNE)) =>
      { s with pc := if s.reg 17#5 ≠ 0#64 then s.pc + 14#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64))
  | .Make_instruction_C (.C_ADD (.Regidx 13#5, .Regidx 16#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 16#5)
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 13#5, .BGEU)) =>
      { s with pc := if (s.reg 16#5).toNat ≤ (s.reg 13#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (-1#64)
  | .Make_instruction_L (.LOAD (640#12, .Regidx 10#5, .Regidx 16#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64))
  | .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 12#5, .Regidx 14#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 14#5 (s.reg 12#5 + s.reg 16#5)
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 16#5, .Regidx 14#5, .BGEU)) =>
      { s with pc := if (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 14#5, .Regidx 10#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 10#5 (if (s.reg 14#5).toNat < (s.reg 13#5).toNat then 1#64 else 0#64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 416#64)) := rfl
private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 4) 17#5
      (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_i08 (s : CPU) :
    cpuStep s i08 = cpuPut (cpuAdvance s 4) 13#5
      (BitVec.ofNat 64 (((s.reg 11#5).toNat * (s.reg 16#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_i0c (s : CPU) :
    cpuStep s i0c = { s with pc := if s.reg 17#5 ≠ 0#64 then s.pc + 14#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 16#64)) := rfl
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + s.reg 16#5) := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = { s with pc := if (s.reg 16#5).toNat ≤ (s.reg 13#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i1a (s : CPU) :
    cpuStep s i1a = cpuPut (cpuAdvance s 2) 13#5 (-1#64) := rfl
private theorem cpuStep_i1c (s : CPU) :
    cpuStep s i1c = cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + 640#64)) := rfl
private theorem cpuStep_i20 (s : CPU) :
    cpuStep s i20 = cpuPut (cpuAdvance s 4) 14#5 (s.reg 12#5 + s.reg 16#5) := rfl
private theorem cpuStep_i24 (s : CPU) :
    cpuStep s i24 = { s with pc := if (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i2a (s : CPU) :
    cpuStep s i2a = cpuPut (cpuAdvance s 4) 10#5 (if (s.reg 14#5).toNat < (s.reg 13#5).toNat then 1#64 else 0#64) := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

private theorem cpuPut_reg_self {s : CPU} {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  simp [cpuPut_reg, hd]

private theorem cpuPut_reg_ne {s : CPU} {d r : Reg} (hdr : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases h0 : r = 0#5
  · subst h0; rfl
  · simp [h0, hdr, CPU.reg]

private theorem walk_step {canRead : Addr → Nat → Bool}
    {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event}
    {ev : Contract.Event}
    (hret : instRet i = false) (hrun : stepScalar.run m = .ok (some i) m1)
    (hs1 : s1 = cpuStep s i) (hag1 : StateAgrees canRead m1 s1)
    (hev : ⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ = ev)
    (hrest : SailWalk canRead m1 s1 m' s' evs) :
    SailWalk canRead m s m' s' (ev :: evs) := by
  subst hev; exact GenericSailWalk.step hret hrun hs1 hag1 hrest

private theorem walk_last {canRead : Addr → Nat → Bool}
    {m m' : SailMachine} {s s' : CPU} {i : instruction} {ev : Contract.Event}
    (hret : instRet i = true) (hrun : stepScalar.run m = .ok (some i) m')
    (hs' : s' = cpuStep s i) (hag' : StateAgrees canRead m' s')
    (hev : ⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ = ev) :
    SailWalk canRead m s m' s' [ev] := by
  subst hev; exact GenericSailWalk.last hret hrun hs' hag'

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base bytes0.size ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imgByte i) ∧
  e.imageRead = (∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ### Memory, Image & Fetch Helpers -/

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

private theorem img_read2 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = imgByte i)
    (off : Nat) (hoff : off + 2 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = imgHalf off :=
  readValue_code_2 ⟨base, fun _ => 0#64, mem⟩ base bytes0.size imgByte off (by omega) himg

private theorem img_read4 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = imgByte i)
    (off : Nat) (hoff : off + 4 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = imgWord off :=
  readValue_code_4 ⟨base, fun _ => 0#64, mem⟩ base bytes0.size imgByte off (by omega) himg

private theorem fetch_map {canRead : Addr → Nat → Bool}
    (base : Addr) (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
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

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base bytes0.size)
    (off : Nat) (hoff : off < bytes0.size) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

/-! ### Opaque Per-Instruction Step Lemmas -/

private theorem step_ld_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (imm : BitVec 12) (word : BitVec 32)
    (ins : instruction) (storeAddr storeField : Nat)
    (hoff_bound : off + 4 ≤ bytes0.size) (hoff_even : off % 2 = 0)
    (hw_eq : imgWord off = word)
    (hins_eq : ins = .Make_instruction_L (.LOAD (imm, .Regidx 10#5, .Regidx 16#5, false, 8)))
    (himm_se : imm.signExtend 64 = BitVec.ofNat 64 storeField)
    (hdec : (ext_decode word).run m = .ok ins m)
    (hrvc : isRVC (readValue s.mem s.pc 2) = false)
    (hfit : Fits (storeAddr + storeField) 8)
    (hal : (storeAddr + storeField) % 8 = 0)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (ha0 : s.reg 10#5 = addr storeAddr)
    (hperm : ∀ j < 8, canRead (addr (storeAddr + storeField) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 10#5 + BitVec.ofNat 64 storeField))) := by
  subst hins_eq
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin off (by omega) hoff_even
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff_bound
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 4 hoff_bound
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin off 2 (by omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false →
      canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fetch_map base himgRead hwin (off + 2) 2 (by omega)
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc, img_read4 himg off hoff_bound, hw_eq]
  have haddr_eq : addr storeAddr + BitVec.ofNat 64 storeField = addr (storeAddr + storeField) :=
    addr_add_nat storeAddr storeField (by unfold Fits at hfit; omega)
  have hwin_f : RAMWindow (s.reg 10#5 + imm.signExtend 64) 8 := by
    rw [ha0, himm_se, haddr_eq]
    exact ramWindow8_of
      (by unfold Fits at hfit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : storeAddr + storeField < 2 ^ 64)]; omega)
      hrw hperm
  have hal_f : (s.reg 10#5 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [ha0, himm_se, haddr_eq]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : storeAddr + storeField < 2 ^ 64)]
    omega
  have hspan_f : canReadSpan canRead (s.reg 10#5 + imm.signExtend 64) 8 = true := by
    rw [ha0, himm_se, haddr_eq]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m s hagree hboard 4
    (.Make_instruction_L (.LOAD (imm, .Regidx 10#5, .Regidx 16#5, false, 8)))
    16#5 (read64Mem s.mem (s.reg 10#5 + BitVec.ofNat 64 storeField)) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
      have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s 10#5 16#5 imm
        hbd hrg hrm hwin_f hal_f hspan_f
      simpa [himm_se] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hrvc _ hdec hm', hb', hag'⟩

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hfit : Fits (a.store + STORE_SLOT_DURATION_MS) 8)
    (hal : (a.store + STORE_SLOT_DURATION_MS) % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s0.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.store)
    (hperm : ∀ j < 8, canRead (addr (a.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i00) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i00) := by
  have hrvc : isRVC (readValue s0.mem s0.pc 2) = false := by
    rw [hpc, img_read2 himg 0 (by rw [bytes0_size]; omega)]; decide
  simpa [cpuStep_i00, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using
    step_ld_at m0 s0 base 0 416#12 0x1a053803#32 i00 a.store 416 (by rw [bytes0_size]; omega) (by decide)
      iw_00 rfl (by decide) (dec_00 m0 hboard) hrvc
      (by simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using hfit)
      (by simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using hal)
      hagree hboard hwin hba himg himgRead hrw hpc ha0
      (by simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using hperm)

private theorem step_04 {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s1.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s1.pc = base + BitVec.ofNat 64 4) :
    ∃ m2, stepScalar.run m1 = .ok (some i04) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i04) := by
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 4 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 4 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 4 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 4 + 2#64 = BitVec.ofNat 64 6 from rfl]
    exact fetch_map base himgRead hwin 6 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s1.mem s1.pc 4 = 0x0305b8b3#32 := by
    rw [hpc, img_read4 himg 4 (by rw [bytes0_size]; omega), iw_04]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc, img_read2 himg 4 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_04 m1 hboard
  have hret := retire_gpr m1 s1 hagree hboard 4 i04 17#5
    (BitVec.ofNat 64 (((s1.reg 11#5).toNat * (s1.reg 16#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s1 4).pc
      have hexec := exec_MUL_run (setNextPC m1 (cpuAdvance s1 4).pc) s1 hrg 16#5 11#5 17#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      simpa [i04, mult_unsigned_high] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x0305b8b3#32 hread4 hnotrvc i04 hdec hm2, hb2, ?_⟩
  rw [cpuStep_i04]; exact hag2

private theorem step_08 {canRead : Addr → Nat → Bool}
    (m2 : SailMachine) (s2 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s2.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 8) :
    ∃ m3, stepScalar.run m2 = .ok (some i08) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i08) := by
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 8 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 8 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead (s2.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 8 + 2#64 = BitVec.ofNat 64 10 from rfl]
    exact fetch_map base himgRead hwin 10 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s2.mem s2.pc 4 = 0x030586b3#32 := by
    rw [hpc, img_read4 himg 8 (by rw [bytes0_size]; omega), iw_08]
  have hnotrvc : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hpc, img_read2 himg 8 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_08 m2 hboard
  have hret := retire_gpr m2 s2 hagree hboard 4 i08 13#5
    (BitVec.ofNat 64 (((s2.reg 11#5).toNat * (s2.reg 16#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s2 4).pc
      have hexec := exec_MUL_run (setNextPC m2 (cpuAdvance s2 4).pc) s2 hrg 16#5 11#5 13#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      simpa [i08, mult_signed_low] using hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_base m2 m3 s2 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x030586b3#32 hread4 hnotrvc i08 hdec hm3, hb3, ?_⟩
  rw [cpuStep_i08]; exact hag3

private theorem step_0c {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s3.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 12) :
    ∃ m4, stepScalar.run m3 = .ok (some i0c) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i0c) := by
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 12 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s3.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 12) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 12 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead (s3.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 12 + 2#64 = BitVec.ofNat 64 14 from rfl]
    exact fetch_map base himgRead hwin 14 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s3.mem s3.pc 4 = 0x00089763#32 := by
    rw [hpc, img_read4 himg 12 (by rw [bytes0_size]; omega), iw_0c]
  have hnotrvc : isRVC (readValue s3.mem s3.pc 2) = false := by
    rw [hpc, img_read2 himg 12 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_0c m3 hboard
  have hret := retire_branch m3 s3 hagree hboard 4 i0c
    (decide (s3.reg 17#5 ≠ 0#64)) (s3.pc + (14#13 : BitVec 13).signExtend 64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m3 (cpuAdvance s3 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s3 4).pc
      have hexec := run_BTYPE_BNE (setNextPC m3 (cpuAdvance s3 4).pc) s3 hrg hbd 17#5 0#5 14#13
        (by decide) hpc_m2
      have h0 : s3.reg 0#5 = 0#64 := rfl
      rw [h0] at hexec
      by_cases hne : s3.reg 17#5 ≠ 0#64
      · rw [ite_eq_left (decide_eq_true hne), ite_eq_left hne] at *; exact hexec
      · rw [ite_eq_right (by simp [hne])] at *; exact hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_base m3 m4 s3 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00089763#32 hread4 hnotrvc i0c hdec hm4, hb4, ?_⟩
  have hse : (14#13 : BitVec 13).signExtend 64 = 14#64 := by decide
  rw [hse] at hag4
  rw [cpuStep_i0c]
  by_cases hne : s3.reg 17#5 ≠ 0#64
  · rw [ite_eq_left hne]; rw [ite_eq_left (decide_eq_true hne)] at hag4; exact hag4
  · rw [ite_eq_right hne]; rw [ite_eq_right (by simp [hne])] at hag4; exact hag4

private theorem step_10 {canRead : Addr → Nat → Bool}
    (m4 : SailMachine) (s4 : CPU) (base : Addr) (a : Args)
    (hfit : Fits (a.store + STORE_GENESIS_TIME_MS) 8)
    (hal : (a.store + STORE_GENESIS_TIME_MS) % 8 = 0)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s4.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s4.pc = base + BitVec.ofNat 64 16)
    (ha0 : s4.reg 10#5 = addr a.store)
    (hperm : ∀ j < 8, canRead (addr (a.store + STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m5, stepScalar.run m4 = .ok (some i10) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 i10) := by
  have hrvc : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hpc, img_read2 himg 16 (by rw [bytes0_size]; omega)]; decide
  simpa [cpuStep_i10, STORE_GENESIS_TIME_MS] using
    step_ld_at m4 s4 base 16 16#12 0x01053803#32 i10 a.store 16 (by rw [bytes0_size]; omega) (by decide)
      iw_10 rfl (by decide) (dec_10 m4 hboard) hrvc
      (by simpa [STORE_GENESIS_TIME_MS] using hfit)
      (by simpa [STORE_GENESIS_TIME_MS] using hal)
      hagree hboard hwin hba himg himgRead hrw hpc ha0
      (by simpa [STORE_GENESIS_TIME_MS] using hperm)

private theorem step_14 {canRead : Addr → Nat → Bool}
    (m5 : SailMachine) (s5 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m5 s5) (hboard : ScalarBoard m5)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s5.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s5.pc = base + BitVec.ofNat 64 20) :
    ∃ m6, stepScalar.run m5 = .ok (some i14) m6 ∧
      ScalarBoard m6 ∧ StateAgrees canRead m6 (cpuStep s5 i14) := by
  have hpc_m2 : s5.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 20 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s5.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 20) (size := 2) (by rw [bytes0_size]; omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → RAMWindow s5.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 20) (size := 4) (by rw [bytes0_size]; omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false → canReadSpan canRead s5.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 20 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan canRead s5.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 20 4 (by rw [bytes0_size]; omega)
  have hread2 : readValue s5.mem s5.pc 2 = 0x96c2#16 := by
    rw [hpc, img_read2 himg 20 (by rw [bytes0_size]; omega), ih_14]
  have hrvc : isRVC 0x96c2#16 = true := by decide
  have hdec := dec_14 m5 hboard
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 16#5, .Regidx 13#5, .Regidx 13#5, .ADD))
  have hret := retire_gpr_expanded m5 s5 hagree hboard 2 i14 exp 13#5 (s5.reg 13#5 + s5.reg 16#5)
    (by simp [executeSupported, executeScalar, exp])
    (by
      have hrg := hagree.regs.next (cpuAdvance s5 2).pc
      exact exec_RTYPE (setNextPC m5 (cpuAdvance s5 2).pc) s5 hrg 16#5 13#5 13#5 .ADD)
  obtain ⟨m6, hm6, hb6, hag6⟩ := hret
  refine ⟨m6, stepScalar_rvc m5 m6 s5 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x96c2#16 hread2 hrvc i14 hdec hm6, hb6, ?_⟩
  rw [cpuStep_i14]; exact hag6

private theorem step_16 {canRead : Addr → Nat → Bool}
    (m6 : SailMachine) (s6 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m6 s6) (hboard : ScalarBoard m6)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s6.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s6.pc = base + BitVec.ofNat 64 22) :
    ∃ m7, stepScalar.run m6 = .ok (some i16) m7 ∧
      ScalarBoard m7 ∧ StateAgrees canRead m7 (cpuStep s6 i16) := by
  have hpc_m2 : s6.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 22 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s6.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 22) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → canReadSpan canRead s6.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 22 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false → canReadSpan canRead s6.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 22 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false → canReadSpan canRead (s6.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 22 + 2#64 = BitVec.ofNat 64 24 from rfl]
    exact fetch_map base himgRead hwin 24 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s6.mem s6.pc 4 = 0x0106f363#32 := by
    rw [hpc, img_read4 himg 22 (by rw [bytes0_size]; omega), iw_16]
  have hnotrvc : isRVC (readValue s6.mem s6.pc 2) = false := by
    rw [hpc, img_read2 himg 22 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_16 m6 hboard
  have hret := retire_branch m6 s6 hagree hboard 4 i16
    (decide ((s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat)) (s6.pc + (6#13 : BitVec 13).signExtend 64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m6 (cpuAdvance s6 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s6 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m6 (cpuAdvance s6 4).pc) s6 hrg hbd 13#5 16#5 6#13
        (by decide) hpc_m2
      by_cases hge : (s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat
      · rw [ite_eq_left (decide_eq_true hge), ite_eq_left hge] at *; exact hexec
      · rw [ite_eq_right (by simp [hge])] at *; exact hexec)
  obtain ⟨m7, hm7, hb7, hag7⟩ := hret
  refine ⟨m7, stepScalar_base m6 m7 s6 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x0106f363#32 hread4 hnotrvc i16 hdec hm7, hb7, ?_⟩
  have hse : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
  rw [hse] at hag7
  rw [cpuStep_i16]
  by_cases hge : (s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat
  · rw [ite_eq_left hge]; rw [ite_eq_left (decide_eq_true hge)] at hag7; exact hag7
  · rw [ite_eq_right hge]; rw [ite_eq_right (by simp [hge])] at hag7; exact hag7

private theorem step_1a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 26) :
    ∃ m', stepScalar.run m = .ok (some i1a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1a) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 26 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 26) (size := 2) (by rw [bytes0_size]; omega)
  have hAlignFalse : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    have hno := hwin.noWrap
    rw [hpc, is_aligned_offset_eq base bytes0.size 26 hba hno (by rw [bytes0_size]; omega)]
    decide
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 26 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hread2 : readValue s.mem s.pc 2 = 0x56fd#16 := by
    rw [hpc, img_read2 himg 26 (by rw [bytes0_size]; omega), ih_1a]
  have hrvc : isRVC 0x56fd#16 = true := by decide
  have hdec := dec_1a m hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((0x3f#6 : BitVec 6).signExtend 12, zreg, .Regidx 13#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i1a exp 13#5 (-1#64)
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((0x3f#6 : BitVec 6).signExtend 12) 0#5 13#5 .ADDI
      have hzero : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := by simp [zreg, zero_extend, Sail.BitVec.zeroExtend]
      dsimp only [exp]; rw [hz]
      simpa [hzero, show ((0x3f#6 : BitVec 6).signExtend 12).signExtend 64 = -1#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x56fd#16 hread2 hrvc i1a hdec hm', hb', ?_⟩
  rw [cpuStep_i1a]; exact hag'

private theorem step_1c {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hfit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8)
    (hal : (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) % 8 = 0)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hpc : s.pc = base + BitVec.ofNat 64 28)
    (ha0 : s.reg 10#5 = addr a.store)
    (hperm : ∀ j < 8, canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1c) := by
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 28 (by rw [bytes0_size]; omega)]; decide
  simpa [cpuStep_i1c, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using
    step_ld_at m s base 28 640#12 0x28053803#32 i1c a.store 640 (by rw [bytes0_size]; omega) (by decide)
      iw_1c rfl (by decide) (dec_1c m hboard) hrvc
      (by simpa [STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using hfit)
      (by simpa [STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using hal)
      hagree hboard hwin hba himg himgRead hrw hpc ha0
      (by simpa [STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using hperm)

private theorem step_20 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 32) :
    ∃ m', stepScalar.run m = .ok (some i20) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i20) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 32 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 32) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 32 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 32 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 32 + 2#64 = BitVec.ofNat 64 34 from rfl]
    exact fetch_map base himgRead hwin 34 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s.mem s.pc 4 = 0x01060733#32 := by
    rw [hpc, img_read4 himg 32 (by rw [bytes0_size]; omega), iw_20]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 32 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_20 m hboard
  have hret := retire_gpr m s hagree hboard 4 i20 14#5 (s.reg 12#5 + s.reg 16#5) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    exact exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 16#5 12#5 14#5 .ADD)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x01060733#32 hread4 hnotrvc i20 hdec hm', hb', ?_⟩
  rw [cpuStep_i20]; exact hag'

private theorem step_24 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 36) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i24) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 36 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 36) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 36 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 36 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 36 + 2#64 = BitVec.ofNat 64 38 from rfl]
    exact fetch_map base himgRead hwin 38 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s.mem s.pc 4 = 0x01077363#32 := by
    rw [hpc, img_read4 himg 36 (by rw [bytes0_size]; omega), iw_24]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 36 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_24 m hboard
  have hret := retire_branch m s hagree hboard 4 i24
    (decide ((s.reg 16#5).toNat ≤ (s.reg 14#5).toNat)) (s.pc + (6#13 : BitVec 13).signExtend 64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 14#5 16#5 6#13
        (by decide) hpc_m2
      by_cases hge : (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat
      · rw [ite_eq_left (decide_eq_true hge), ite_eq_left hge] at *; exact hexec
      · rw [ite_eq_right (by simp [hge])] at *; exact hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x01077363#32 hread4 hnotrvc i24 hdec hm', hb', ?_⟩
  have hse : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
  rw [hse] at hag'
  rw [cpuStep_i24]
  by_cases hge : (s.reg 16#5).toNat ≤ (s.reg 14#5).toNat
  · rw [ite_eq_left hge]; rw [ite_eq_left (decide_eq_true hge)] at hag'; exact hag'
  · rw [ite_eq_right hge]; rw [ite_eq_right (by simp [hge])] at hag'; exact hag'

private theorem step_2a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 42) :
    ∃ m', stepScalar.run m = .ok (some i2a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i2a) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 42 (by rw [bytes0_size]; omega) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by
    rw [hpc]; exact hwin.offset (k := 42) (size := 4) (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 42 4 (by rw [bytes0_size]; omega)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 42 2 (by rw [bytes0_size]; omega)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 42 + 2#64 = BitVec.ofNat 64 44 from rfl]
    exact fetch_map base himgRead hwin 44 2 (by rw [bytes0_size]; omega)
  have hread4 : readValue s.mem s.pc 4 = 0x00d73533#32 := by
    rw [hpc, img_read4 himg 42 (by rw [bytes0_size]; omega), iw_2a]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 42 (by rw [bytes0_size]; omega)]; decide
  have hdec := dec_2a m hboard
  have hret := retire_gpr m s hagree hboard 4 i2a 10#5
    (if (s.reg 14#5).toNat < (s.reg 13#5).toNat then 1#64 else 0#64) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 13#5 14#5 10#5 .SLTU
      simpa using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00d73533#32 hread4 hnotrvc i2a hdec hm', hb', ?_⟩
  rw [cpuStep_i2a]; exact hag'

private theorem step_ret {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base bytes0.size) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within base.toNat bytes0.size p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 46)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2 base hba hwin 46 (by rw [bytes0_size]; omega) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by
    rw [hpc]; exact hwin.offset (k := 46) (size := 2) (by rw [bytes0_size]; omega)
  have hAlignFalse : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    have hno := hwin.noWrap
    rw [hpc, is_aligned_offset_eq base bytes0.size 46 hba hno (by rw [bytes0_size]; omega)]
    decide
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map base himgRead hwin 46 2 (by rw [bytes0_size]; omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro hAlign; rw [hAlignFalse] at hAlign; cases hAlign
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg 46 (by rw [bytes0_size]; omega), ih_2e]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_ret m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hret := retire_jump_expanded m s hagree hboard 2 iRet exp (s.reg 1#5)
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
    0x8082#16 hread2 hrvc iRet hdec hm', hb', ?_⟩
  rw [cpuStep_ret]; exact hag'

/-! ### Tail & Full Execution Proof -/

private theorem reg_pres_write {s e0 : CPU} {d : Reg}
    (hd : d = 10#5 ∨ d = 13#5 ∨ d = 14#5 ∨ d = 16#5 ∨ d = 17#5) (v : Addr)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e0.reg (BitVec.ofNat 5 r)) :
    ∀ r ∈ lp64dPreservedRegs,
      (cpuPut (cpuAdvance s n) d v).reg (BitVec.ofNat 5 r) = e0.reg (BitVec.ofNat 5 r) := by
  intro r hr
  have hne : BitVec.ofNat 5 r ≠ d := by
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    intro heq
    have ht := congrArg BitVec.toNat heq
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at ht
  rw [cpuPut_reg_ne hne]
  exact hpres r hr

private theorem mem_dataBytes_false_two {e : Env} {evs : List Event} {a1 a2 : DataAccess}
    (_ha1 : a1.write = false) (_ha2 : a2.write = false)
    (hflat : evs.flatMap Event.accesses = [a1, a2]) :
    ∀ p ∈ dataBytes e false evs, p ∈ a1.addresses ∨ p ∈ a2.addresses := by
  intro p hp
  simp only [dataBytes, hflat, List.mem_filter, List.mem_flatMap] at hp
  obtain ⟨da, hda, hp_da⟩ := hp.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
  rcases hda.1 with rfl | rfl
  · exact Or.inl hp_da
  · exact Or.inr hp_da

private theorem mem_dataBytes_false_three {e : Env} {evs : List Event} {a1 a2 a3 : DataAccess}
    (_ha1 : a1.write = false) (_ha2 : a2.write = false) (_ha3 : a3.write = false)
    (hflat : evs.flatMap Event.accesses = [a1, a2, a3]) :
    ∀ p ∈ dataBytes e false evs, p ∈ a1.addresses ∨ p ∈ a2.addresses ∨ p ∈ a3.addresses := by
  intro p hp
  simp only [dataBytes, hflat, List.mem_filter, List.mem_flatMap] at hp
  obtain ⟨da, hda, hp_da⟩ := hp.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
  rcases hda.1 with rfl | rfl | rfl
  · exact Or.inl hp_da
  · exact Or.inr (Or.inl hp_da)
  · exact Or.inr (Or.inr hp_da)

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hwin : RAMWindow e.base bytes0.size) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imgByte i)
    (himgRead : ∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true)
    (hrw : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hmem0 : ∀ p, e.cpu.mem p = m p)
    (ht_lt : a.current_time_ms < 2 ^ 64)
    (hlatest_lt : latestTime m a < 2 ^ 64 - 1)
    (hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8)
    (hdisp_al : (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) % 8 = 0)
    (hperm_disp : ∀ j < 8, e.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j) 1 = true)
    (m_t : SailMachine) (s_t : CPU)
    (hag_t : StateAgrees e.canRead m_t s_t) (hb_t : ScalarBoard m_t)
    (hs_mem : s_t.mem = e.cpu.mem) (hs_pc : s_t.pc = e.base + BitVec.ofNat 64 28)
    (hs_ra : s_t.reg 1#5 = e.cpu.reg 1#5) (hs_sp : s_t.reg 2#5 = e.cpu.reg 2#5)
    (hs_a0 : s_t.reg 10#5 = addr a.store) (hs_a2 : s_t.reg 12#5 = addr a.current_time_ms)
    (hs_a3 : s_t.reg 13#5 = BitVec.ofNat 64 (slotTimeSat m a))
    (hs_pres : ∀ r ∈ lp64dPreservedRegs, s_t.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∃ fSail fCpu evs, SailWalk e.canRead m_t s_t fSail fCpu evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.store + 640#64, 8⟩] ∧
      evs.length = 5 ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      fCpu.mem = e.cpu.mem ∧
      fCpu.reg 10#5 = (if latestTime m a < slotTimeSat m a then 1#64 else 0#64) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  have himg_t : ∀ i < bytes0.size, s_t.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs_mem]; exact himg
  -- Step 1c: ld a6, 0x280(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ :=
    step_1c m_t s_t e.base a hdisp_fit hdisp_al hag_t hb_t hwin hba himg_t himgRead hrw hs_pc hs_a0 hperm_disp
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s_t i1c := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i1c]; exact hs_mem
  have himg1 : ∀ i < bytes0.size, s1.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs1_mem]; exact himg
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 32 := by
    rw [hs1_eq, cpuStep_i1c, cpuPut_pc, cpuAdvance_pc, hs_pc, BitVec.add_assoc]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_i1c, cpuPut_reg_ne (by decide)]; exact hs_ra
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_i1c, cpuPut_reg_ne (by decide)]; exact hs_sp
  have hs1_a2 : s1.reg 12#5 = addr a.current_time_ms := by
    rw [hs1_eq, cpuStep_i1c, cpuPut_reg_ne (by decide)]; exact hs_a2
  have hs1_a3 : s1.reg 13#5 = BitVec.ofNat 64 (slotTimeSat m a) := by
    rw [hs1_eq, cpuStep_i1c, cpuPut_reg_ne (by decide)]; exact hs_a3
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hs1_eq, cpuStep_i1c, cpuPut_reg_self (by decide), hs_mem, hs_a0,
      addr_add_nat a.store 640 (by unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit; omega)]
    have hmem' : read64Mem e.cpu.mem (addr (a.store + 640)) = read64Mem m (addr (a.store + 640)) := by
      congr 1; funext p; exact hmem0 p
    rw [hmem', read64Mem_eq_ofNat_u64At m _ (by simpa [STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using hdisp_fit)]
    rfl
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs1_eq, cpuStep_i1c]; exact reg_pres_write (by right; right; right; left; rfl) _ hs_pres
  -- Step 20: add a4, a2, a6
  obtain ⟨m2, hm2, hb2, hag2⟩ :=
    step_20 m1 s1 e.base hag1 hb1 hwin hba himg1 himgRead hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i20 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_i20]; exact hs1_mem
  have himg2 : ∀ i < bytes0.size, s2.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs2_mem]; exact himg
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 36 := by
    rw [hs2_eq, cpuStep_i20, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_i20, cpuPut_reg_ne (by decide)]; exact hs1_ra
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep_i20, cpuPut_reg_ne (by decide)]; exact hs1_sp
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (slotTimeSat m a) := by
    rw [hs2_eq, cpuStep_i20, cpuPut_reg_ne (by decide)]; exact hs1_a3
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hs2_eq, cpuStep_i20, cpuPut_reg_ne (by decide)]; exact hs1_a6
  have hdisp_lt : maxGossipClockDisparity m a < 2 ^ 64 := IsFutureSlot.u64At_lt m _
  have hlat_64 : latestTime m a < 2 ^ 64 := by omega
  have hs2_a4 : s2.reg 14#5 = BitVec.ofNat 64 (latestTime m a) := by
    rw [hs2_eq, cpuStep_i20, cpuPut_reg_self (by decide), hs1_a2, hs1_a6]
    apply BitVec.eq_of_toNat_eq
    unfold latestTime at hlat_64 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht_lt, Nat.mod_eq_of_lt hdisp_lt, Nat.mod_eq_of_lt hlat_64]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs2_eq, cpuStep_i20]; exact reg_pres_write (by right; right; left; rfl) _ hs1_pres
  -- Step 24: bgeu a4, a6, +6 (always taken under `latestTime m a < 2 ^ 64 - 1`)
  obtain ⟨m3, hm3, hb3, hag3⟩ :=
    step_24 m2 s2 e.base hag2 hb2 hwin hba himg2 himgRead hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i24 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hge_disp : (s2.reg 16#5).toNat ≤ (s2.reg 14#5).toNat := by
    rw [hs2_a6, hs2_a4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hdisp_lt, Nat.mod_eq_of_lt hlat_64]
    unfold latestTime; omega
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i24]; exact hs2_mem
  have himg3 : ∀ i < bytes0.size, s3.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs3_mem]; exact himg
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 42 := by
    rw [hs3_eq, cpuStep_i24, ite_eq_left hge_disp, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_i24]; exact hs2_ra
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_i24]; exact hs2_sp
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (slotTimeSat m a) := by rw [hs3_eq, cpuStep_i24]; exact hs2_a3
  have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 (latestTime m a) := by rw [hs3_eq, cpuStep_i24]; exact hs2_a4
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs3_eq, cpuStep_i24]; exact hs2_pres
  -- Step 2a: sltu a0, a4, a3
  obtain ⟨m4, hm4, hb4, hag4⟩ :=
    step_2a m3 s3 e.base hag3 hb3 hwin hba himg3 himgRead hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i2a := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_i2a]; exact hs3_mem
  have himg4 : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs4_mem]; exact himg
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 46 := by
    rw [hs4_eq, cpuStep_i2a, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_eq, cpuStep_i2a, cpuPut_reg_ne (by decide)]; exact hs3_ra
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_eq, cpuStep_i2a, cpuPut_reg_ne (by decide)]; exact hs3_sp
  have hsat_lt : slotTimeSat m a < 2 ^ 64 := by unfold slotTimeSat; omega
  have hs4_a0 : s4.reg 10#5 = (if latestTime m a < slotTimeSat m a then 1#64 else 0#64) := by
    rw [hs4_eq, cpuStep_i2a, cpuPut_reg_self (by decide), hs3_a4, hs3_a3,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlat_64, Nat.mod_eq_of_lt hsat_lt]
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs4_eq, cpuStep_i2a]; exact reg_pres_write (by left; rfl) _ hs3_pres
  -- Step 2e: c.jr ra
  obtain ⟨m5, hm5, hb5, hag5⟩ :=
    step_ret m4 s4 e.base hag4 hb4 hwin hba himg4 himgRead hs4_pc (by rw [hs4_ra]; exact hra_even)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 iRet := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_ret]; exact hs4_mem
  have hs5_a0 : s5.reg 10#5 = (if latestTime m a < slotTimeSat m a then 1#64 else 0#64) := by
    rw [hs5_eq, cpuStep_ret]; exact hs4_a0
  have hs5_ret : Returned e ⟨m5, s5⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hs5_eq, cpuStep_ret]; exact hs4_ra
    · rw [hs5_eq, cpuStep_ret]; exact hs4_pres
  let ev1c : Contract.Event := ⟨s_t.pc, s_t.reg 2#5, [⟨false, addr a.store + 640#64, 8⟩], none⟩
  let ev20 : Contract.Event := ⟨s1.pc, s1.reg 2#5, [], none⟩
  let ev24 : Contract.Event := ⟨s2.pc, s2.reg 2#5, [], none⟩
  let ev2a : Contract.Event := ⟨s3.pc, s3.reg 2#5, [], none⟩
  let evRet : Contract.Event := ⟨s4.pc, s4.reg 2#5, [], none⟩
  have hwalk : SailWalk e.canRead m_t s_t m5 s5 [ev1c, ev20, ev24, ev2a, evRet] :=
    walk_step rfl hm1 hs1_eq hag1 (by simp [ev1c, dataAccessesAt, hs_a0]) <|
    walk_step rfl hm2 hs2_eq hag2 rfl <|
    walk_step rfl hm3 hs3_eq hag3 rfl <|
    walk_step rfl hm4 hs4_eq hag4 rfl <|
    walk_last rfl hm5 hs5_eq hag5 rfl
  refine ⟨m5, s5, [ev1c, ev20, ev24, ev2a, evRet], hwalk, ?_, rfl, ?_, ?_, hs5_mem, hs5_a0, hs5_ret⟩
  · simp [ev1c, ev20, ev24, ev2a, evRet]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · exact hs_sp
    · exact hs1_sp
    · exact hs2_sp
    · exact hs3_sp
    · exact hs4_sp
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.store + 416#64, 8⟩] ++
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
         else [⟨false, addr a.store + 16#64, 8⟩]) ++
        [⟨false, addr a.store + 640#64, 8⟩] ∧
      evs.length =
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then 10
         else if 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a then 13
         else 12) ∧
      project e fCpu evs =
        { status := if latestTime m a < slotTimeSat m a then 1 else 0
          after := fCpu.mem
          reads := dataBytes e false evs
          writes := dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := evs.length } ∧
      (∀ q, fCpu.mem q = m q) ∧
      (∀ q ∈ dataBytes e false evs, spec.readable m a q) ∧
      (∀ q ∈ dataBytes e true evs, spec.writable m a q) ∧
      Returned e ⟨fSail, fCpu⟩ := by
  obtain ⟨hal, hst_fit, hs_lt, ht_lt, _, hlatest_lt⟩ := hentry
  obtain ⟨_, hentryOff, hboard_eq, hview_eq, hplaced_eq, himgRead_eq, hrw, _⟩ := hfix
  have hboard0 : ScalarBoard e.sail := by rw [← hboard_eq]; exact hadm.board
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := by rw [← hview_eq]; exact hadm.view
  have hplaced : RAMWindow e.base bytes0.size ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [← hplaced_eq]; exact hadm.placed
  obtain ⟨hwin, hba, himg⟩ := hplaced
  have himgRead : ∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true := by
    rw [← himgRead_eq]; exact hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hentryOff] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.store := hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.slot := hadm.argRegs 1 (by simp [argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.current_time_ms := hadm.argRegs 2 (by simp [argsList])
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_GENESIS_TIME_MS; omega
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS; omega
  have hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY; omega
  have hgen_al : (a.store + STORE_GENESIS_TIME_MS) % 8 = 0 := by
    unfold STORE_GENESIS_TIME_MS; omega
  have hdur_al : (a.store + STORE_SLOT_DURATION_MS) % 8 = 0 := by
    unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS; omega
  have hdisp_al : (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) % 8 = 0 := by
    unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY; omega
  have hperm_of : ∀ off, Fits (a.store + off) 8 → off + 8 ≤ STORE_FIXED →
      ∀ j < 8, e.canRead (addr (a.store + off) + BitVec.ofNat 64 j) 1 = true := by
    intro off hof hle j hj
    apply hadm.readPerm
    change Within a.store STORE_FIXED (addr (a.store + off) + BitVec.ofNat 64 j)
    have hlt : a.store + off + j < 2 ^ 64 := by unfold Fits at hof; omega
    rw [Within, addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.store + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
    omega
  have hperm_gen := hperm_of STORE_GENESIS_TIME_MS hgen_fit (by decide)
  have hperm_dur := hperm_of STORE_SLOT_DURATION_MS hdur_fit (by decide)
  have hperm_disp := hperm_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide)
  have hwithin_of : ∀ off, Fits (a.store + off) 8 → off + 8 ≤ STORE_FIXED →
      ∀ p ∈ DataAccess.addresses ⟨false, addr a.store + BitVec.ofNat 64 off, 8⟩, spec.readable m a p := by
    intro off hof hle p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have hadd_off : addr a.store + BitVec.ofNat 64 off = addr (a.store + off) :=
      addr_add_nat a.store off (by unfold Fits at hof; omega)
    rw [hadd_off]
    change Within a.store STORE_FIXED (addr (a.store + off) + BitVec.ofNat 64 k)
    have hlt : a.store + off + k < 2 ^ 64 := by unfold Fits at hof; omega
    rw [Within, addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.store + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
    omega
  have ha1_nat : (addr a.slot).toNat = a.slot := by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]
  have hdur_lt : slotDurationMs m a < 2 ^ 64 := IsFutureSlot.u64At_lt m _
  have hgen_lt : genesisTimeMs m a < 2 ^ 64 := IsFutureSlot.u64At_lt m _
  have hpres0 : ∀ r ∈ lp64dPreservedRegs, e.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun _ _ => rfl
  -- Step 00: ld a6, 0x1a0(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ :=
    step_00 e.sail e.cpu e.base a hdur_fit hdur_al hagree0 hboard0 hwin hba himg himgRead hrw hpc0 ha0 hperm_dur
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i00]; rfl
  have himg1 : ∀ i < bytes0.size, s1.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs1_mem]; exact himg
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq, cpuStep_i00, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne (by decide)]; rfl
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne (by decide)]; rfl
  have hs1_a0 : s1.reg 10#5 = addr a.store := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne (by decide)]; exact ha0
  have hs1_a1 : s1.reg 11#5 = addr a.slot := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne (by decide)]; exact ha1
  have hs1_a2 : s1.reg 12#5 = addr a.current_time_ms := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne (by decide)]; exact ha2
  have hs1_a6 : s1.reg 16#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs1_eq, cpuStep_i00, cpuPut_reg_self (by decide), ha0,
      addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)]
    have hmem' : read64Mem e.cpu.mem (addr (a.store + 416)) = read64Mem m (addr (a.store + 416)) := by
      congr 1; funext p; exact hadm.memory p
    rw [hmem', read64Mem_eq_ofNat_u64At m _ (by simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using hdur_fit)]
    rfl
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs1_eq, cpuStep_i00]; exact reg_pres_write (by right; right; right; left; rfl) _ hpres0
  -- Step 04: mulhu a7, a1, a6
  obtain ⟨m2, hm2, hb2, hag2⟩ :=
    step_04 m1 s1 e.base hag1 hb1 hwin hba himg1 himgRead hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i04 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_i04]; exact hs1_mem
  have himg2 : ∀ i < bytes0.size, s2.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs2_mem]; exact himg
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs2_eq, cpuStep_i04, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_i04, cpuPut_reg_ne (by decide)]; exact hs1_ra
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuStep_i04, cpuPut_reg_ne (by decide)]; exact hs1_sp
  have hs2_a0 : s2.reg 10#5 = addr a.store := by
    rw [hs2_eq, cpuStep_i04, cpuPut_reg_ne (by decide)]; exact hs1_a0
  have hs2_a1 : s2.reg 11#5 = addr a.slot := by
    rw [hs2_eq, cpuStep_i04, cpuPut_reg_ne (by decide)]; exact hs1_a1
  have hs2_a2 : s2.reg 12#5 = addr a.current_time_ms := by
    rw [hs2_eq, cpuStep_i04, cpuPut_reg_ne (by decide)]; exact hs1_a2
  have hs2_a6 : s2.reg 16#5 = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs2_eq, cpuStep_i04, cpuPut_reg_ne (by decide)]; exact hs1_a6
  have hs2_a7 : s2.reg 17#5 = BitVec.ofNat 64 (a.slot * slotDurationMs m a / 2 ^ 64) := by
    rw [hs2_eq, cpuStep_i04, cpuPut_reg_self (by decide), hs1_a1, hs1_a6,
      ha1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdur_lt]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs2_eq, cpuStep_i04]; exact reg_pres_write (by right; right; right; right; rfl) _ hs1_pres
  -- Step 08: mul a3, a1, a6
  obtain ⟨m3, hm3, hb3, hag3⟩ :=
    step_08 m2 s2 e.base hag2 hb2 hwin hba himg2 himgRead hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i08 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_i08]; exact hs2_mem
  have himg3 : ∀ i < bytes0.size, s3.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs3_mem]; exact himg
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs3_eq, cpuStep_i08, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_eq, cpuStep_i08, cpuPut_reg_ne (by decide)]; exact hs2_ra
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_eq, cpuStep_i08, cpuPut_reg_ne (by decide)]; exact hs2_sp
  have hs3_a0 : s3.reg 10#5 = addr a.store := by
    rw [hs3_eq, cpuStep_i08, cpuPut_reg_ne (by decide)]; exact hs2_a0
  have hs3_a2 : s3.reg 12#5 = addr a.current_time_ms := by
    rw [hs3_eq, cpuStep_i08, cpuPut_reg_ne (by decide)]; exact hs2_a2
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (a.slot * slotDurationMs m a % 2 ^ 64) := by
    rw [hs3_eq, cpuStep_i08, cpuPut_reg_self (by decide), hs2_a1, hs2_a6,
      ha1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdur_lt]
  have hs3_a7 : s3.reg 17#5 = BitVec.ofNat 64 (a.slot * slotDurationMs m a / 2 ^ 64) := by
    rw [hs3_eq, cpuStep_i08, cpuPut_reg_ne (by decide)]; exact hs2_a7
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs3_eq, cpuStep_i08]; exact reg_pres_write (by right; left; rfl) _ hs2_pres
  -- Step 0c: bne a7, zero, +14
  obtain ⟨m4, hm4, hb4, hag4⟩ :=
    step_0c m3 s3 e.base hag3 hb3 hwin hba himg3 himgRead hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i0c := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq, cpuStep_i0c]; exact hs3_mem
  have himg4 : ∀ i < bytes0.size, s4.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
    rw [hs4_mem]; exact himg
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i0c]; exact hs3_ra
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4_eq, cpuStep_i0c]; exact hs3_sp
  have hs4_a0 : s4.reg 10#5 = addr a.store := by rw [hs4_eq, cpuStep_i0c]; exact hs3_a0
  have hs4_a2 : s4.reg 12#5 = addr a.current_time_ms := by rw [hs4_eq, cpuStep_i0c]; exact hs3_a2
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (a.slot * slotDurationMs m a % 2 ^ 64) := by
    rw [hs4_eq, cpuStep_i0c]; exact hs3_a3
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    rw [hs4_eq, cpuStep_i0c]; exact hs3_pres
  let ev00 : Contract.Event := ⟨e.cpu.pc, e.cpu.reg 2#5, [⟨false, addr a.store + 416#64, 8⟩], none⟩
  let ev04 : Contract.Event := ⟨s1.pc, s1.reg 2#5, [], none⟩
  let ev08 : Contract.Event := ⟨s2.pc, s2.reg 2#5, [], none⟩
  let ev0c : Contract.Event := ⟨s3.pc, s3.reg 2#5, [], none⟩
  have hdiv_lt : (a.slot * slotDurationMs m a) / 2 ^ 64 < 2 ^ 64 := by
    have : a.slot * slotDurationMs m a ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  by_cases hmul : 2 ^ 64 ≤ a.slot * slotDurationMs m a
  · -- Branch 1: mulOvf = true -> jump to 0x1a (c.li a3, -1)
    have ha7_nz : s3.reg 17#5 ≠ 0#64 := by
      rw [hs3_a7]
      intro h0
      have h0' := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt] at h0'
      change (a.slot * slotDurationMs m a) / 2 ^ 64 = 0 at h0'
      omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 26 := by
      rw [hs4_eq, cpuStep_i0c]; dsimp only; rw [ite_eq_left ha7_nz, hs3_pc, BitVec.add_assoc]; rfl
    -- Step 1a: c.li a3, -1
    obtain ⟨m5, hm5, hb5, hag5⟩ :=
      step_1a m4 s4 e.base hag4 hb4 hwin hba himg4 himgRead hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i1a := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_i1a]; exact hs4_mem
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 28 := by
      rw [hs5_eq, cpuStep_i1a, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_eq, cpuStep_i1a, cpuPut_reg_ne (by decide)]; exact hs4_ra
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_eq, cpuStep_i1a, cpuPut_reg_ne (by decide)]; exact hs4_sp
    have hs5_a0 : s5.reg 10#5 = addr a.store := by
      rw [hs5_eq, cpuStep_i1a, cpuPut_reg_ne (by decide)]; exact hs4_a0
    have hs5_a2 : s5.reg 12#5 = addr a.current_time_ms := by
      rw [hs5_eq, cpuStep_i1a, cpuPut_reg_ne (by decide)]; exact hs4_a2
    have hsat_eq : slotTimeSat m a = 2 ^ 64 - 1 := by unfold slotTimeSat; omega
    have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (slotTimeSat m a) := by
      rw [hs5_eq, cpuStep_i1a, cpuPut_reg_self (by decide), hsat_eq]; decide
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs5_eq, cpuStep_i1a]; exact reg_pres_write (by right; left; rfl) _ hs4_pres
    obtain ⟨fSail, fCpu, evs_t, hwalk_t, hflat_t, hlen_t, hsp_t, hnc_t, hf_mem, hf_a0, hf_ret⟩ :=
      eval_tail e m a hwin hba himg himgRead hrw hadm.memory ht_lt hlatest_lt hdisp_fit hdisp_al hperm_disp
        m5 s5 hag5 hb5 hs5_mem hs5_pc hs5_ra hs5_sp hs5_a0 hs5_a2 hs5_a3 hs5_pres hadm.raEven
    let ev1a : Contract.Event := ⟨s4.pc, s4.reg 2#5, [], none⟩
    let evs : List Contract.Event := ev00 :: ev04 :: ev08 :: ev0c :: ev1a :: evs_t
    have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu evs :=
      walk_step rfl hm1 hs1_eq hag1 (by simp [ev00, dataAccessesAt, ha0]) <|
      walk_step rfl hm2 hs2_eq hag2 rfl <|
      walk_step rfl hm3 hs3_eq hag3 rfl <|
      walk_step rfl hm4 hs4_eq hag4 rfl <|
      walk_step rfl hm5 hs5_eq hag5 rfl hwalk_t
    have hflat : evs.flatMap Event.accesses =
        [⟨false, addr a.store + 416#64, 8⟩, ⟨false, addr a.store + 640#64, 8⟩] := by
      simp [evs, ev00, ev04, ev08, ev0c, ev1a, hflat_t]
    have hcalls : calls e evs = [] := by
      simp only [evs, calls, List.filterMap_cons, ev00, ev04, ev08, ev0c, ev1a, Option.map_none]
      apply List.filterMap_eq_nil_iff.mpr; intro ev hev
      rw [hnc_t ev hev]; rfl
    have hstk : stackUse e evs = 0 := by
      have hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
        intro ev hev; simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | hev_t
        · rfl
        · exact hs1_sp
        · exact hs2_sp
        · exact hs3_sp
        · exact hs4_sp
        · exact hsp_t ev hev_t
      unfold stackUse
      have hzeros : (evs.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
        have h1 : ∀ l : List Event, (∀ ev ∈ l, ev.sp = e.cpu.reg 2#5) →
            (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons, List.foldl_cons]
            rw [hl hd (by simp), show (e.cpu.reg 2 - e.cpu.reg 2#5) = 0#64 from BitVec.sub_self _,
              BitVec.toNat_zero, Nat.zero_max]
            exact ih (fun ev hev => hl ev (by simp [hev]))
        exact h1 evs hsp_all
      exact hzeros
    have hreads_in : ∀ q ∈ dataBytes e false evs, spec.readable m a q := by
      intro q hq
      rcases mem_dataBytes_false_two rfl rfl hflat q hq with hq1 | hq2
      · exact hwithin_of STORE_SLOT_DURATION_MS hdur_fit (by decide) q hq1
      · exact hwithin_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide) q hq2
    have hwrites_in : ∀ q ∈ dataBytes e true evs, spec.writable m a q := by
      intro q hq; simp [dataBytes, hflat] at hq
    refine ⟨fSail, fCpu, evs, hwalk, ?_, ?_, ?_, fun q => by rw [hf_mem, hadm.memory q], hreads_in, hwrites_in, hf_ret⟩
    · simp [hmul, hflat]
    · simp [hmul, evs, hlen_t]
    · dsimp only [project]
      rw [show (10 : Reg) = 10#5 from rfl, hf_a0, hcalls, hstk]
      by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]
  · -- Branch 2: mulOvf = false -> fall through to 0x10 (ld a6, 0x10(a0))
    have hmul_lt : a.slot * slotDurationMs m a < 2 ^ 64 := by omega
    have ha7_z : ¬(s3.reg 17#5 ≠ 0#64) := by
      rw [hs3_a7, Nat.div_eq_of_lt hmul_lt]; decide
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 16 := by
      rw [hs4_eq, cpuStep_i0c]; dsimp only; rw [ite_eq_right ha7_z, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
    -- Step 10: ld a6, 0x10(a0)
    obtain ⟨m5, hm5, hb5, hag5⟩ :=
      step_10 m4 s4 e.base a hgen_fit hgen_al hag4 hb4 hwin hba himg4 himgRead hrw hs4_pc hs4_a0 hperm_gen
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i10 := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_i10]; exact hs4_mem
    have himg5 : ∀ i < bytes0.size, s5.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
      rw [hs5_mem]; exact himg
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 20 := by
      rw [hs5_eq, cpuStep_i10, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs5_eq, cpuStep_i10, cpuPut_reg_ne (by decide)]; exact hs4_ra
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs5_eq, cpuStep_i10, cpuPut_reg_ne (by decide)]; exact hs4_sp
    have hs5_a0 : s5.reg 10#5 = addr a.store := by
      rw [hs5_eq, cpuStep_i10, cpuPut_reg_ne (by decide)]; exact hs4_a0
    have hs5_a2 : s5.reg 12#5 = addr a.current_time_ms := by
      rw [hs5_eq, cpuStep_i10, cpuPut_reg_ne (by decide)]; exact hs4_a2
    have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (a.slot * slotDurationMs m a) := by
      rw [hs5_eq, cpuStep_i10, cpuPut_reg_ne (by decide), cpuAdvance_reg, hs4_a3, Nat.mod_eq_of_lt hmul_lt]
    have hs5_a6 : s5.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_eq, cpuStep_i10, cpuPut_reg_self (by decide), hs4_mem, hs4_a0,
        addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)]
      have hmem' : read64Mem e.cpu.mem (addr (a.store + 16)) = read64Mem m (addr (a.store + 16)) := by
        congr 1; funext p; exact hadm.memory p
      rw [hmem', read64Mem_eq_ofNat_u64At m _ (by simpa [STORE_GENESIS_TIME_MS] using hgen_fit)]
      rfl
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs5_eq, cpuStep_i10]; exact reg_pres_write (by right; right; right; left; rfl) _ hs4_pres
    -- Step 14: c.add a3, a6
    obtain ⟨m6, hm6, hb6, hag6⟩ :=
      step_14 m5 s5 e.base hag5 hb5 hwin hba himg5 himgRead hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i14 := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_eq, cpuStep_i14]; exact hs5_mem
    have himg6 : ∀ i < bytes0.size, s6.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
      rw [hs6_mem]; exact himg
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs6_eq, cpuStep_i14, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs6_eq, cpuStep_i14, cpuPut_reg_ne (by decide)]; exact hs5_ra
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs6_eq, cpuStep_i14, cpuPut_reg_ne (by decide)]; exact hs5_sp
    have hs6_a0 : s6.reg 10#5 = addr a.store := by
      rw [hs6_eq, cpuStep_i14, cpuPut_reg_ne (by decide)]; exact hs5_a0
    have hs6_a2 : s6.reg 12#5 = addr a.current_time_ms := by
      rw [hs6_eq, cpuStep_i14, cpuPut_reg_ne (by decide)]; exact hs5_a2
    have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs6_eq, cpuStep_i14, cpuPut_reg_self (by decide), hs5_a3, hs5_a6]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hgen_lt]
    have hs6_a6 : s6.reg 16#5 = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs6_eq, cpuStep_i14, cpuPut_reg_ne (by decide)]; exact hs5_a6
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs6_eq, cpuStep_i14]; exact reg_pres_write (by right; left; rfl) _ hs5_pres
    -- Step 16: bgeu a3, a6, +6
    obtain ⟨m7, hm7, hb7, hag7⟩ :=
      step_16 m6 s6 e.base hag6 hb6 hwin hba himg6 himgRead hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i16 := ⟨_, rfl⟩
    rw [← hs7_eq] at hag7
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_eq, cpuStep_i16]; exact hs6_mem
    have himg7 : ∀ i < bytes0.size, s7.mem (e.base + BitVec.ofNat 64 i) = imgByte i := by
      rw [hs7_mem]; exact himg
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq, cpuStep_i16]; exact hs6_ra
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuStep_i16]; exact hs6_sp
    have hs7_a0 : s7.reg 10#5 = addr a.store := by rw [hs7_eq, cpuStep_i16]; exact hs6_a0
    have hs7_a2 : s7.reg 12#5 = addr a.current_time_ms := by rw [hs7_eq, cpuStep_i16]; exact hs6_a2
    have hs7_a3 : s7.reg 13#5 = BitVec.ofNat 64 (a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs7_eq, cpuStep_i16]; exact hs6_a3
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      rw [hs7_eq, cpuStep_i16]; exact hs6_pres
    let ev10 : Contract.Event := ⟨s4.pc, s4.reg 2#5, [⟨false, addr a.store + 16#64, 8⟩], none⟩
    let ev14 : Contract.Event := ⟨s5.pc, s5.reg 2#5, [], none⟩
    let ev16 : Contract.Event := ⟨s6.pc, s6.reg 2#5, [], none⟩
    have hsum_mod : (s6.reg 13#5).toNat = (a.slot * slotDurationMs m a + genesisTimeMs m a) % 2 ^ 64 := by
      rw [hs6_a3, BitVec.toNat_ofNat]
    have ha6_nat : (s6.reg 16#5).toNat = genesisTimeMs m a := by
      rw [hs6_a6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgen_lt]
    by_cases hadd : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a
    · -- Branch 2a: addOvf = true -> (prod + gen) % 2^64 < gen -> fall through to 0x1a
      have hlt_bge : ¬((s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat) := by
        rw [hsum_mod, ha6_nat]
        have hlt2 : a.slot * slotDurationMs m a + genesisTimeMs m a < 2 ^ 64 + genesisTimeMs m a := by omega
        have hmod : (a.slot * slotDurationMs m a + genesisTimeMs m a) % 2 ^ 64 =
            a.slot * slotDurationMs m a + genesisTimeMs m a - 2 ^ 64 := by omega
        omega
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 26 := by
        rw [hs7_eq, cpuStep_i16]; dsimp only; rw [ite_eq_right hlt_bge, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
      -- Step 1a: c.li a3, -1
      obtain ⟨m8, hm8, hb8, hag8⟩ :=
        step_1a m7 s7 e.base hag7 hb7 hwin hba himg7 himgRead hs7_pc
      obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i1a := ⟨_, rfl⟩
      rw [← hs8_eq] at hag8
      have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_eq, cpuStep_i1a]; exact hs7_mem
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 28 := by
        rw [hs8_eq, cpuStep_i1a, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs8_eq, cpuStep_i1a, cpuPut_reg_ne (by decide)]; exact hs7_ra
      have hs8_sp : s8.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs8_eq, cpuStep_i1a, cpuPut_reg_ne (by decide)]; exact hs7_sp
      have hs8_a0 : s8.reg 10#5 = addr a.store := by
        rw [hs8_eq, cpuStep_i1a, cpuPut_reg_ne (by decide)]; exact hs7_a0
      have hs8_a2 : s8.reg 12#5 = addr a.current_time_ms := by
        rw [hs8_eq, cpuStep_i1a, cpuPut_reg_ne (by decide)]; exact hs7_a2
      have hsat_eq : slotTimeSat m a = 2 ^ 64 - 1 := by unfold slotTimeSat; omega
      have hs8_a3 : s8.reg 13#5 = BitVec.ofNat 64 (slotTimeSat m a) := by
        rw [hs8_eq, cpuStep_i1a, cpuPut_reg_self (by decide), hsat_eq]; decide
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        rw [hs8_eq, cpuStep_i1a]; exact reg_pres_write (by right; left; rfl) _ hs7_pres
      obtain ⟨fSail, fCpu, evs_t, hwalk_t, hflat_t, hlen_t, hsp_t, hnc_t, hf_mem, hf_a0, hf_ret⟩ :=
        eval_tail e m a hwin hba himg himgRead hrw hadm.memory ht_lt hlatest_lt hdisp_fit hdisp_al hperm_disp
          m8 s8 hag8 hb8 hs8_mem hs8_pc hs8_ra hs8_sp hs8_a0 hs8_a2 hs8_a3 hs8_pres hadm.raEven
      let ev1a : Contract.Event := ⟨s7.pc, s7.reg 2#5, [], none⟩
      let evs : List Contract.Event := ev00 :: ev04 :: ev08 :: ev0c :: ev10 :: ev14 :: ev16 :: ev1a :: evs_t
      have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu evs :=
        walk_step rfl hm1 hs1_eq hag1 (by simp [ev00, dataAccessesAt, ha0]) <|
        walk_step rfl hm2 hs2_eq hag2 rfl <|
        walk_step rfl hm3 hs3_eq hag3 rfl <|
        walk_step rfl hm4 hs4_eq hag4 rfl <|
        walk_step rfl hm5 hs5_eq hag5 (by simp [ev10, dataAccessesAt, hs4_a0]) <|
        walk_step rfl hm6 hs6_eq hag6 rfl <|
        walk_step rfl hm7 hs7_eq hag7 rfl <|
        walk_step rfl hm8 hs8_eq hag8 rfl hwalk_t
      have hflat : evs.flatMap Event.accesses =
          [⟨false, addr a.store + 416#64, 8⟩, ⟨false, addr a.store + 16#64, 8⟩, ⟨false, addr a.store + 640#64, 8⟩] := by
        simp [evs, ev00, ev04, ev08, ev0c, ev10, ev14, ev16, ev1a, hflat_t]
      have hcalls : calls e evs = [] := by
        simp only [evs, calls, List.filterMap_cons, ev00, ev04, ev08, ev0c, ev10, ev14, ev16, ev1a, Option.map_none]
        apply List.filterMap_eq_nil_iff.mpr; intro ev hev
        rw [hnc_t ev hev]; rfl
      have hstk : stackUse e evs = 0 := by
        have hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
          intro ev hev; simp only [evs, List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_t
          · rfl
          · exact hs1_sp
          · exact hs2_sp
          · exact hs3_sp
          · exact hs4_sp
          · exact hs5_sp
          · exact hs6_sp
          · exact hs7_sp
          · exact hsp_t ev hev_t
        unfold stackUse
        have h1 : ∀ l : List Event, (∀ ev ∈ l, ev.sp = e.cpu.reg 2#5) →
            (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons, List.foldl_cons]
            rw [hl hd (by simp), show (e.cpu.reg 2 - e.cpu.reg 2#5) = 0#64 from BitVec.sub_self _,
              BitVec.toNat_zero, Nat.zero_max]
            exact ih (fun ev hev => hl ev (by simp [hev]))
        exact h1 evs hsp_all
      have hreads_in : ∀ q ∈ dataBytes e false evs, spec.readable m a q := by
        intro q hq
        rcases mem_dataBytes_false_three rfl rfl rfl hflat q hq with hq1 | hq2 | hq3
        · exact hwithin_of STORE_SLOT_DURATION_MS hdur_fit (by decide) q hq1
        · exact hwithin_of STORE_GENESIS_TIME_MS hgen_fit (by decide) q hq2
        · exact hwithin_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide) q hq3
      have hwrites_in : ∀ q ∈ dataBytes e true evs, spec.writable m a q := by
        intro q hq; simp [dataBytes, hflat] at hq
      refine ⟨fSail, fCpu, evs, hwalk, ?_, ?_, ?_, fun q => by rw [hf_mem, hadm.memory q], hreads_in, hwrites_in, hf_ret⟩
      · simp [hmul, hflat]
      · simp [hmul, hadd, evs, hlen_t]
      · dsimp only [project]
        rw [show (10 : Reg) = 10#5 from rfl, hf_a0, hcalls, hstk]
        by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]
    · -- Branch 2b: addOvf = false -> jump directly to 0x1c (tail)
      have hge_bge : (s6.reg 16#5).toNat ≤ (s6.reg 13#5).toNat := by
        rw [hsum_mod, ha6_nat, Nat.mod_eq_of_lt (by omega)]; omega
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 28 := by
        rw [hs7_eq, cpuStep_i16]; dsimp only; rw [ite_eq_left hge_bge, hs6_pc, BitVec.add_assoc]; rfl
      have hsat_eq : slotTimeSat m a = a.slot * slotDurationMs m a + genesisTimeMs m a := by
        unfold slotTimeSat; omega
      have hs7_a3' : s7.reg 13#5 = BitVec.ofNat 64 (slotTimeSat m a) := by rw [hs7_a3, hsat_eq]
      obtain ⟨fSail, fCpu, evs_t, hwalk_t, hflat_t, hlen_t, hsp_t, hnc_t, hf_mem, hf_a0, hf_ret⟩ :=
        eval_tail e m a hwin hba himg himgRead hrw hadm.memory ht_lt hlatest_lt hdisp_fit hdisp_al hperm_disp
          m7 s7 hag7 hb7 hs7_mem hs7_pc hs7_ra hs7_sp hs7_a0 hs7_a2 hs7_a3' hs7_pres hadm.raEven
      let evs : List Contract.Event := ev00 :: ev04 :: ev08 :: ev0c :: ev10 :: ev14 :: ev16 :: evs_t
      have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu evs :=
        walk_step rfl hm1 hs1_eq hag1 (by simp [ev00, dataAccessesAt, ha0]) <|
        walk_step rfl hm2 hs2_eq hag2 rfl <|
        walk_step rfl hm3 hs3_eq hag3 rfl <|
        walk_step rfl hm4 hs4_eq hag4 rfl <|
        walk_step rfl hm5 hs5_eq hag5 (by simp [ev10, dataAccessesAt, hs4_a0]) <|
        walk_step rfl hm6 hs6_eq hag6 rfl <|
        walk_step rfl hm7 hs7_eq hag7 rfl hwalk_t
      have hflat : evs.flatMap Event.accesses =
          [⟨false, addr a.store + 416#64, 8⟩, ⟨false, addr a.store + 16#64, 8⟩, ⟨false, addr a.store + 640#64, 8⟩] := by
        simp [evs, ev00, ev04, ev08, ev0c, ev10, ev14, ev16, hflat_t]
      have hcalls : calls e evs = [] := by
        simp only [evs, calls, List.filterMap_cons, ev00, ev04, ev08, ev0c, ev10, ev14, ev16, Option.map_none]
        apply List.filterMap_eq_nil_iff.mpr; intro ev hev
        rw [hnc_t ev hev]; rfl
      have hstk : stackUse e evs = 0 := by
        have hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
          intro ev hev; simp only [evs, List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_t
          · rfl
          · exact hs1_sp
          · exact hs2_sp
          · exact hs3_sp
          · exact hs4_sp
          · exact hs5_sp
          · exact hs6_sp
          · exact hsp_t ev hev_t
        unfold stackUse
        have h1 : ∀ l : List Event, (∀ ev ∈ l, ev.sp = e.cpu.reg 2#5) →
            (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons, List.foldl_cons]
            rw [hl hd (by simp), show (e.cpu.reg 2 - e.cpu.reg 2#5) = 0#64 from BitVec.sub_self _,
              BitVec.toNat_zero, Nat.zero_max]
            exact ih (fun ev hev => hl ev (by simp [hev]))
        exact h1 evs hsp_all
      have hreads_in : ∀ q ∈ dataBytes e false evs, spec.readable m a q := by
        intro q hq
        rcases mem_dataBytes_false_three rfl rfl rfl hflat q hq with hq1 | hq2 | hq3
        · exact hwithin_of STORE_SLOT_DURATION_MS hdur_fit (by decide) q hq1
        · exact hwithin_of STORE_GENESIS_TIME_MS hgen_fit (by decide) q hq2
        · exact hwithin_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide) q hq3
      have hwrites_in : ∀ q ∈ dataBytes e true evs, spec.writable m a q := by
        intro q hq; simp [dataBytes, hflat] at hq
      refine ⟨fSail, fCpu, evs, hwalk, ?_, ?_, ?_, fun q => by rw [hf_mem, hadm.memory q], hreads_in, hwrites_in, hf_ret⟩
      · simp [hmul, hflat]
      · simp [hmul, hadd, evs, hlen_t]
      · dsimp only [project]
        rw [show (10 : Reg) = 10#5 from rfl, hf_a0, hcalls, hstk]
        by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hentry ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, _, hlen, hproj, hafter, hreads, hwrites, hret⟩ :=
    eval_fn e m a hentry hfix hadm
  have hwalk_exec : e.execRun e.sail e.cpu fSail fCpu evs := by
    rw [hfix.2.2.2.2.2.2.2]; exact hwalk
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, hwalk_exec, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj'⟩
  have hw'' : SailWalk e.canRead e.sail e.cpu f'.sail f'.cpu evs' := by
    rw [← hfix.2.2.2.2.2.2.2]; exact hw'
  obtain ⟨hm_eq, hs_eq, rfl⟩ := SailWalk.unique hwalk hw''
  have hf_eq : f' = ⟨fSail, fCpu⟩ := by cases f'; cases hm_eq; cases hs_eq; rfl
  subst hf_eq
  rw [hproj', hproj]
  refine ⟨?_, hret⟩
  refine
    { result := (result_iff hentry).mpr ⟨hafter, by
        by_cases hlt : latestTime m a < slotTimeSat m a <;> simp only [hlt, ↓reduceIte]⟩
      writes := fun p hp => by
        have h := hwrites p hp
        simp only [spec, IsFutureSlot.spec, writable] at h
      reads := fun p hp => Or.inl (hreads p hp)
      unchanged := fun p _ _ _ => hafter p
      rollback := fun _ p _ => hafter p
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by cases hc
      stack := by dsimp only [spec, IsFutureSlot.spec, stackBytes]; exact Nat.le_refl _
      steps := by
        rw [hlen]
        dsimp only [stepBound]
        by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a
        · simp only [h1, ↓reduceIte]; decide
        · by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a
          · simp only [h1, h2, ↓reduceIte]; decide
          · simp only [h1, h2, ↓reduceIte]; decide
      effects := rfl }

private theorem u64At_eq_of_readable {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits a.store STORE_FIXED)
    (hagree : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 →
      readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w := by
    intro w
    induction w with
    | zero => intro k _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hlt : a.store + off + k < 2 ^ 64 := by unfold Fits at hfit; omega
      have haddr : (addr (a.store + off + k)).toNat = a.store + off + k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hwithin : spec.readable m₁ a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        rw [Within, haddr]; omega
      have hbyte : m₁ (addr (a.store + off + k)) = m₂ (addr (a.store + off + k)) :=
        hagree _ hwithin (by simp [spec, IsFutureSlot.spec])
      have htail := ih (k + 1) (by omega)
      rw [← Nat.add_assoc] at htail
      rw [hbyte, htail]
  exact hstep 8 0 (by omega)

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Contract.Env) (e₂ : Contract.Env) m₁ m₂ a f₁ f₂ r₁ r₂
    hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩ hpub hagree ⟨evs₁, hw₁, hr₁⟩ ⟨evs₂, hw₂, hr₂⟩
  obtain ⟨hbase, htb, _, hbound, _, _, hsp, _⟩ := hpub
  have hfilt_eq : (fun p => !(decide (Contract.stack e₁ p)) && !(decide (Contract.image e₁ p))) =
      (fun p => !(decide (Contract.stack e₂ p)) && !(decide (Contract.image e₂ p))) := by
    funext p
    have h1 : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
      have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by rw [show (2 : Reg) = 2#5 from rfl] at hsp; simp [Contract.stack, hsp, hbound]
      by_cases h : Contract.stack e₁ p
      · simp [h, hs.mp h]
      · simp [h, mt hs.mpr h]
    have h2 : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) := by
      have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by simp [Contract.image, hbase, htb]
      by_cases h : Contract.image e₁ p
      · simp [h, hi.mp h]
      · simp [h, mt hi.mpr h]
    rw [h1, h2]
  obtain ⟨fS₁, fC₁, evs₁', hdw₁, hflat₁, hlen₁, hproj₁, _⟩ := eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨fS₂, fC₂, evs₂', hdw₂, hflat₂, hlen₂, hproj₂, _⟩ := eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  have hw₁' : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ := by
    rw [← hfix₁.2.2.2.2.2.2.2]; exact hw₁
  have hw₂' : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ := by
    rw [← hfix₂.2.2.2.2.2.2.2]; exact hw₂
  obtain ⟨hm₁, hs₁, rfl⟩ := SailWalk.unique hdw₁ hw₁'
  obtain ⟨hm₂, hs₂, rfl⟩ := SailWalk.unique hdw₂ hw₂'
  have hf₁ : f₁ = ⟨fS₁, fC₁⟩ := by cases f₁; cases hm₁; cases hs₁; rfl
  have hf₂ : f₂ = ⟨fS₂, fC₂⟩ := by cases f₂; cases hm₂; cases hs₂; rfl
  subst hf₁; subst hf₂
  have hdur : slotDurationMs m₁ a = slotDurationMs m₂ a :=
    u64At_eq_of_readable hent₁.2.1 hagree STORE_SLOT_DURATION_MS (by decide)
  have hgen : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_eq_of_readable hent₁.2.1 hagree STORE_GENESIS_TIME_MS (by decide)
  rw [hr₁, hr₂, hproj₁, hproj₂]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · unfold dataBytes
    rw [hflat₁, hflat₂, hdur, hfilt_eq]
  · unfold dataBytes
    rw [hflat₁, hflat₂, hdur, hfilt_eq]
  · rw [hlen₁, hlen₂, hdur, hgen]

/-! ### Non-Vacuity Witness -/

private def nvBase : Addr := 0x80001000#64
private def nvSp : Addr := 0x80010000#64
private def nvRa : Addr := 0x80008000#64
private def nvArgs : Args := ⟨0x80020000, 5, 1000⟩

private def nvCanRead : Addr → Nat → Bool := fun p n =>
  if n == 1 then
    decide ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) ∨
            (0x80020000 ≤ p.toNat ∧ p.toNat < 0x800208b0))
  else false

private def nvCanWrite : Addr → Nat → Bool := fun _ _ => false

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030 then imgByte (p.toNat - 0x80001000)
  else if p.toNat = 0x800201a0 then 1#8
  else 0#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.store
      else if r = 11#5 then addr nvArgs.slot
      else if r = 12#5 then addr nvArgs.current_time_ms
      else 0#64
    mem := nvMem }

private def nvAddrs : List Nat :=
  (List.range 48).map (0x80001000 + ·) ++
  (List.range 2224).map (0x80020000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private theorem range_map_pairwise_lt (n s : Nat) :
    ((List.range n).map (s + ·)).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.pairwise_cons, List.mem_map, List.mem_range, Function.comp_def, Nat.add_zero]
    refine ⟨fun y ⟨k, _, hy⟩ => by omega, ?_⟩
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using ih (s + 1)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hpw_lt : nvAddrs.Pairwise (· < ·) := by
    unfold nvAddrs
    rw [List.pairwise_append]
    refine ⟨range_map_pairwise_lt 48 0x80001000, range_map_pairwise_lt 2224 0x80020000, ?_⟩
    intro x hx y hy
    simp only [List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨kx, hkx, rfl⟩
    rcases hy with ⟨ky, hky, rfl⟩
    omega
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) :=
    hpw_lt.imp (fun h => by simp [BEq.beq]; omega)
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x800208b0) := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h
      · left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hdur_nz : slotDurationMs nvMem nvArgs ≠ 0 := by
    have hbyte0 : (byteAt nvMem (nvArgs.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      unfold byteAt nvArgs STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS nvMem
      have haddr : (addr (0x80020000 + (296 + 120))).toNat = 0x800201a0 := by decide
      rw [haddr]
      decide
    intro h0
    have hu : slotDurationMs nvMem nvArgs =
        (byteAt nvMem (nvArgs.store + STORE_SLOT_DURATION_MS)).toNat + 256 * readLE nvMem (nvArgs.store + STORE_SLOT_DURATION_MS + 1) 7 := by
      unfold slotDurationMs u64At readLE; rfl
    omega
  have hdisp_zero : maxGossipClockDisparity nvMem nvArgs = 0 := by
    have hbyte : ∀ k, k < 8 → nvMem (addr (nvArgs.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)) = 0#8 := by
      intro k hk
      unfold nvMem
      have hk1 : (addr (nvArgs.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat = 0x80020280 + k := by
        simp only [addr, nvArgs, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hk1]
      have hnc : ¬(0x80001000 ≤ 0x80020280 + k ∧ 0x80020280 + k < 0x80001030) := by omega
      have hne : 0x80020280 + k ≠ 0x800201a0 := by omega
      rw [ite_eq_right (fun h => absurd h hnc), ite_eq_right (fun h => absurd h hne)]
    have hstep : ∀ w k, k + w ≤ 8 →
        readLE nvMem (nvArgs.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w = 0 := by
      intro w
      induction w with
      | zero => intro k _; rfl
      | succ w ih =>
        intro k hk
        unfold readLE byteAt
        rw [hbyte k (by omega)]
        have htail := ih (k + 1) (by omega)
        rw [← Nat.add_assoc] at htail
        rw [htail]
        rfl
    exact hstep 8 0 (by omega)
  have hlatest_lt : latestTime nvMem nvArgs < 2 ^ 64 - 1 := by
    unfold latestTime; rw [hdisp_zero]; simp only [nvArgs]; omega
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
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = imgByte i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase bytes0.size ∧ nvBase.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = imgByte i := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hi48 : i < 48 := by rw [bytes0_size] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001030 := by omega
    simp [nvCpu, nvMem, hnat, hc]
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE nvArgs; decide,
    by decide, by decide, hdur_nz, hlatest_lt⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030) ∨
          (0x80020000 ≤ p.toNat ∧ p.toNat < 0x800208b0) := by
        simpa [e, nvCanRead] using hp
      rcases hp' with h | h <;> exact ⟨by omega, by omega⟩, rfl⟩,
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase, bytes0_size] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001030 := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, this]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, nvArgs] at hx; rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun _ hw => by cases hw
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + STORE_FIXED at hp
        have hp' : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x800208b0 := by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hp; exact hp
        dsimp only [e, nvCanRead]
        simp [hp'.1, hp'.2]
      writePerm := fun _ hw => by cases hw }⟩

end Lantern.RISCV64.lantern_is_future_slot
