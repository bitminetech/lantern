import LanternReference.Zero
import LanternReference.ZeroDeltas
import LanternModels.RISCV64.lantern_zeroImage
import LanternModels.RISCV64.lantern_zero_deltasImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_zero.Equal

/-!
RISC-V (`RV64GC`, LP64D) `equal`, `publicTrace`, and `nonVacuity` proofs for
`lantern_zero_deltas` on the built-code image
`Lantern.Models.RISCV64.lantern_zero_deltas.{bytes0, relocations0}`,
composing `Lantern.RISCV64.lantern_zero.equal` across the tail call
`auipc t1, hi20; jalr x0, lo12(t1)` (`R_RISCV_CALL_PLT` at `+0xa`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_zero_deltas
open Lantern.Reference
open Lantern.Reference.ZeroDeltas
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

private abbrev CalleeBytes := Lantern.Models.RISCV64.lantern_zero.bytes0

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  5 * a.n + 13

/-! ## Linked Built-Code Image (`bytes0` + `R_RISCV_CALL_PLT` at `+0xa`) -/

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  (hi20.setWidth 32 <<< 12) ||| (0x00000317#32 : BitVec 32)

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  (lo12.signExtend 32 <<< 20) ||| (0x00030067#32 : BitVec 32)

def linkedByte (hi20 : BitVec 20) (lo12 : BitVec 12) (i : Nat) : BitVec 8 :=
  let w10 := auipcWord hi20
  let w14 := jalrWord lo12
  if i = 10 then w10.extractLsb' 0 8
  else if i = 11 then w10.extractLsb' 8 8
  else if i = 12 then w10.extractLsb' 16 8
  else if i = 13 then w10.extractLsb' 24 8
  else if i = 14 then w14.extractLsb' 0 8
  else if i = 15 then w14.extractLsb' 8 8
  else if i = 16 then w14.extractLsb' 16 8
  else if i = 17 then w14.extractLsb' 24 8
  else bytes0[i]!.toBitVec

private theorem bytes0_size : bytes0.size = 18 := by decide
private theorem calleeBytes_size : CalleeBytes.size = 36 := by decide

private abbrev i0 : instruction := .Make_instruction_C (.C_LI (24#6, .Regidx 12#5))
private abbrev i1 : instruction := .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 4#3))
private abbrev i2 : instruction := .Make_instruction_C (.C_SD (2#5, .Cregidx 2#3, .Cregidx 3#3))
private abbrev i3 : instruction := .Make_instruction_C (.C_ADDI (24#6, .Regidx 10#5))
private abbrev i4 : instruction := .Make_instruction_C (.C_SLLI (3#6, .Regidx 11#5))
private abbrev i5 (hi20 : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (hi20, .Regidx 6#5, .AUIPC))
private abbrev i6 (lo12 : BitVec 12) : instruction := .Make_instruction_J (.JALR (lo12, .Regidx 6#5, .Regidx 0#5))

private abbrev c_andi : instruction := .Make_instruction_I (.ITYPE (7#12, .Regidx 10#5, .Regidx 12#5, .ANDI))
private abbrev c_bnez : instruction := .Make_instruction_C (.C_BNEZ (9#8, .Cregidx 4#3))
private abbrev c_li8  : instruction := .Make_instruction_C (.C_LI (8#6, .Regidx 12#5))
private abbrev c_bltu : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 12#5, .Regidx 11#5, .BLTU))
private abbrev c_sd   : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 10#5, 8))
private abbrev c_add8 : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 10#5))
private abbrev c_sub8 : instruction := .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 11#5))
private abbrev c_j_w  : instruction := .Make_instruction_C (.C_J 0x7fa#11)
private abbrev c_beqz : instruction := .Make_instruction_C (.C_BEQZ (6#8, .Cregidx 3#3))
private abbrev c_jr   : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def store64Mem (m : Lantern.Reference.Memory) (a v : BitVec 64) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 7#64 then v.extractLsb' 56 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a then v.extractLsb' 0 8
    else m p

def instRet (ins : instruction) : Bool :=
  Lantern.RISCV64.lantern_zero.instRet ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      [⟨true, s.reg 10#5 + 8#64, 8⟩]
  | .Make_instruction_C (.C_SD (2#5, .Cregidx 2#3, .Cregidx 3#3)) =>
      [⟨true, s.reg 10#5 + 16#64, 8⟩]
  | i =>
      Lantern.RISCV64.lantern_zero.dataAccessesAt s i

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LI (24#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 24#64
  | .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 8#64) (s.reg 12#5) }
  | .Make_instruction_C (.C_SD (2#5, .Cregidx 2#3, .Cregidx 3#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 16#64) (s.reg 11#5) }
  | .Make_instruction_C (.C_ADDI (24#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 24#64)
  | .Make_instruction_C (.C_SLLI (3#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 <<< 3)
  | .Make_instruction_U (.UTYPE (hi20, .Regidx 6#5, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) 6#5 (s.pc + (hi20 +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo12, .Regidx 6#5, .Regidx 0#5)) =>
      { s with pc := Sail.BitVec.update (s.reg 6#5 + lo12.signExtend 64) 0 0#1 }
  | i =>
      Lantern.RISCV64.lantern_zero.cpuStep s i

private theorem cpuStep_i0 (s : CPU) :
    cpuStep s i0 = cpuPut (cpuAdvance s 2) 12#5 24#64 := rfl
private theorem cpuStep_i1 (s : CPU) :
    cpuStep s i1 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 8#64) (s.reg 12#5) } := rfl
private theorem cpuStep_i2 (s : CPU) :
    cpuStep s i2 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 16#64) (s.reg 11#5) } := rfl
private theorem cpuStep_i3 (s : CPU) :
    cpuStep s i3 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 24#64) := rfl
private theorem cpuStep_i4 (s : CPU) :
    cpuStep s i4 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 <<< 3) := rfl
private theorem cpuStep_i5 (s : CPU) (hi20 : BitVec 20) :
    cpuStep s (i5 hi20) = cpuPut (cpuAdvance s 4) 6#5 (s.pc + (hi20 +++ 0#12).signExtend 64) := rfl
private theorem cpuStep_i6 (s : CPU) (lo12 : BitVec 12) :
    cpuStep s (i6 lo12) = { s with pc := Sail.BitVec.update (s.reg 6#5 + lo12.signExtend 64) 0 0#1 } := rfl

private theorem cpuStep_c_andi (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_andi = cpuPut (cpuAdvance s 4) 12#5 (s.reg 10#5 &&& 7#64) := rfl
private theorem cpuStep_c_bnez (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_bnez =
      { s with pc := if s.reg 12#5 ≠ 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_c_li8 (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_li8 = cpuPut (cpuAdvance s 2) 12#5 8#64 := rfl
private theorem cpuStep_c_bltu (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_bltu =
      { s with pc := if (s.reg 11#5).toNat < (s.reg 12#5).toNat then s.pc + 14#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_c_sd (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_sd =
      { s with pc := (cpuAdvance s 4).pc, mem := store64Mem s.mem (s.reg 10#5) 0#64 } := rfl
private theorem cpuStep_c_add8 (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_add8 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 8#64) := rfl
private theorem cpuStep_c_sub8 (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_sub8 =
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 0xfffffffffffffff8#64) := rfl
private theorem cpuStep_c_jw (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_j_w = { s with pc := s.pc + 0xfffffffffffffff4#64 } := rfl
private theorem cpuStep_c_beqz (s : CPU) :
    Lantern.RISCV64.lantern_zero.cpuStep s c_beqz =
      { s with pc := if s.reg 11#5 = 0#64 then s.pc + 12#64 else (cpuAdvance s 2).pc } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead ∧
  ∃ calleeBase : Addr, ∃ hi20 : BitVec 20, ∃ lo12 : BitVec 12,
    relocations0 = [⟨0xa, "lantern_zero", "R_RISCV_CALL_PLT"⟩] ∧
    e.calleeName calleeBase = "lantern_zero" ∧
    (e.base + 10#64 + (hi20.signExtend 64 <<< 12)) + lo12.signExtend 64 = calleeBase ∧
    e.placed = (RAMWindow e.base 18 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) ∧
    Lantern.RISCV64.lantern_zero.Loaded calleeBase e.cpu ∧
    (∀ p, Within calleeBase.toNat CalleeBytes.size p →
      e.canRead p 1 = true ∧ ¬stack e p ∧ ¬image e p ∧ ¬e.canWrite p 1 = true)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Word Arithmetic & Symbolic Decode Proofs -/

private theorem or_add_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : a * 2 ^ k = a <<< k := (Nat.shiftLeft_eq a k).symm
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.testBit_or]

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x317 := by
  have h1 : (auipcWord hi20).toNat = (hi20.setWidth 32 <<< 12).toNat ||| 0x317 := rfl
  have h2 : (hi20.setWidth 32 <<< 12).toNat = hi20.toNat * 4096 := by
    have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  simpa using or_add_of_lt (a := hi20.toNat) (b := 0x317) (k := 12) (by omega)

private theorem jalrWord_toNat (lo12 : BitVec 12) :
    (jalrWord lo12).toNat = lo12.toNat * 1048576 + 0x30067 := by
  have hdisj : (jalrWord lo12).toNat = (lo12.signExtend 32 <<< 20).toNat ||| 0x30067 := rfl
  have hsh : (lo12.signExtend 32 <<< 20).toNat = lo12.toNat * 1048576 := by
    have hlt : lo12.toNat < 4096 := lo12.isLt
    rw [BitVec.toNat_shiftLeft]
    have hse0 : BitVec.setWidth 12 (lo12.signExtend 32) = lo12 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h32 : i < 32 := by omega
      simp [hi, h32, BitVec.getElem_signExtend]
    have hse : (lo12.signExtend 32).toNat % 4096 = lo12.toNat := by
      simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hse0
    have hpow : (2 ^ 32 : Nat) = 4096 * 2 ^ 20 := by decide
    have hmod : (lo12.signExtend 32).toNat * 2 ^ 20 % 2 ^ 32 = lo12.toNat * 2 ^ 20 := by
      calc (lo12.signExtend 32).toNat * 2 ^ 20 % 2 ^ 32
          = ((lo12.signExtend 32).toNat * 2 ^ 20) % (4096 * 2 ^ 20) := by rw [hpow]
        _ = ((lo12.signExtend 32).toNat % 4096) * 2 ^ 20 := by rw [Nat.mul_mod_mul_right]
        _ = lo12.toNat * 2 ^ 20 := by rw [hse]
    simpa [Nat.shiftLeft_eq] using hmod
  rw [hdisj, hsh]
  simpa using or_add_of_lt (a := lo12.toNat) (b := 0x30067) (k := 20) (by omega)

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 12) :
    Sail.BitVec.extractLsb (auipcWord hi20) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x317 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  have h1 : (hi20.toNat * 4096 + 0x317) >>> lo =
      hi20.toNat * 2 ^ (12 - lo) + (0x317 >>> lo) := by
    rw [Nat.shiftRight_eq_div_pow, show (4096 : Nat) = 2 ^ (12 - lo) * 2 ^ lo by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← Nat.mul_assoc, Nat.add_comm (hi20.toNat * 2 ^ (12 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (12 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show hi20.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (hi20.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem auipc_extract_31_12 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 31 12 = hi20 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  have : (hi20.toNat * 4096 + 0x317) / 2 ^ 12 = hi20.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem jalr_extract_lt20 (lo12 : BitVec 12) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 20) :
    Sail.BitVec.extractLsb (jalrWord lo12) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x30067 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  have h1 : (lo12.toNat * 1048576 + 0x30067) >>> lo =
      lo12.toNat * 2 ^ (20 - lo) + (0x30067 >>> lo) := by
    rw [Nat.shiftRight_eq_div_pow, show (1048576 : Nat) = 2 ^ (20 - lo) * 2 ^ lo by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
    rw [← Nat.mul_assoc, Nat.add_comm (lo12.toNat * 2 ^ (20 - lo) * 2 ^ lo),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow, Nat.add_comm]
  rw [h1]
  have hdiv : 2 ^ (hi - lo + 1) ∣ 2 ^ (20 - lo) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdiv with ⟨q, hq⟩
  rw [hq, show lo12.toNat * (2 ^ (hi - lo + 1) * q) = 2 ^ (hi - lo + 1) * (lo12.toNat * q) by
    rw [Nat.mul_left_comm]]
  rw [Nat.mul_add_mod_self_left]

private theorem jalr_extract_31_20 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 31 20 = lo12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : lo12.toNat < 2 ^ 12 := lo12.isLt
  have : (lo12.toNat * 1048576 + 0x30067) / 2 ^ 20 = lo12.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem auipc_ne_11_0 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 11 0 == 0x017#12) = false := by
  rw [auipc_extract_lt12 hi20 11 0 (by omega) (by omega)]; rfl

private theorem auipc_ne_24595 (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 14 0 == 24595#15) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h1 : 24595 % 2 ^ (14 - 0 + 1) % 4096 = 19 := by decide
  have h2 : (hi20.toNat * 4096 + 0x317) >>> 0 % 2 ^ (14 - 0 + 1) % 4096 = 0x317 := by
    have : 2 ^ (14 - 0 + 1) = 4096 * 8 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 8)]
    omega
  rw [h1, h2] at h; omega

private theorem auipc_ne_32 (hi20 : BitVec 20) :
    (auipcWord hi20 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 4096 = 0xF := rfl
  rw [auipcWord_toNat, h0] at h; omega

private theorem auipc_ne_ntl (hi20 : BitVec 20) :
    (Sail.BitVec.extractLsb (auipcWord hi20) 19 0 == 0x00033#20) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 4096) (beq_iff_eq.mp heq)
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat] at h
  have h0 : 0x00033 % 2 ^ (19 - 0 + 1) % 4096 = 0x33 := by decide
  have h1 : (hi20.toNat * 4096 + 0x317) >>> 0 % 2 ^ (19 - 0 + 1) % 4096 = 0x317 := by
    have : 2 ^ (19 - 0 + 1) = 4096 * 256 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]
    omega
  rw [h0, h1] at h; omega

private theorem auipc_reg6 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 11 7 = 6#5 := by
  rw [auipc_extract_lt12 hi20 11 7 (by omega) (by omega)]; rfl

private theorem auipc_op (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 6 0 = 0b0010111#7 := by
  rw [auipc_extract_lt12 hi20 6 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_24595 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 14 0 == 24595#15) = false := by
  rw [jalr_extract_lt20 lo12 14 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_19_0 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 19 0 == 0x00033#20) = false := by
  rw [jalr_extract_lt20 lo12 19 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_pause (lo12 : BitVec 12) :
    (jalrWord lo12 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 1048576) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 1048576 = 0xF := rfl
  rw [jalrWord_toNat, h0] at h; omega

private theorem jalr_ne_lpad (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 11 0 == 0x017#12) = false := by
  rw [jalr_extract_lt20 lo12 11 0 (by omega) (by omega)]; rfl

private theorem jalr_rs1 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 19 15 = 6#5 := by
  rw [jalr_extract_lt20 lo12 19 15 (by omega) (by omega)]; rfl

private theorem jalr_funct3 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 14 12 = 0#3 := by
  rw [jalr_extract_lt20 lo12 14 12 (by omega) (by omega)]; rfl

private theorem jalr_rd (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 11 7 = 0#5 := by
  rw [jalr_extract_lt20 lo12 11 7 (by omega) (by omega)]; rfl

private theorem jalr_op (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 6 0 = 0b1100111#7 := by
  rw [jalr_extract_lt20 lo12 6 0 (by omega) (by omega)]; rfl

private theorem run_pause_ok (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_encdec_reg_ok (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem dec0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4661#16).run s = .ok i0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe510#16).run s = .ok i1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i1
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe90c#16).run s = .ok i2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i2
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0561#16).run s = .ok i3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i3
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec4 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x058e#16).run s = .ok i4 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec5 (s : SailMachine) (b : ScalarBoard s) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run s = .ok (i5 hi20) s := by
  unfold ext_decode encdec_backwards i5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg6, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec6 (s : SailMachine) (b : ScalarBoard s) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run s = .ok (i6 lo12) s := by
  unfold ext_decode encdec_backwards i6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]
  rfl

/-! ## Callee Wide-Path Decodes (`lantern_zero` aligned 8-byte loop) -/

private def clHalf (off : Nat) : BitVec 16 :=
  (Lantern.RISCV64.lantern_zero.linkedByte (off + 1)).append
    (Lantern.RISCV64.lantern_zero.linkedByte off)

private def clWord (off : Nat) : BitVec 32 :=
  (((Lantern.RISCV64.lantern_zero.linkedByte (off + 3)).append
    (Lantern.RISCV64.lantern_zero.linkedByte (off + 2))).append
    (Lantern.RISCV64.lantern_zero.linkedByte (off + 1))).append
    (Lantern.RISCV64.lantern_zero.linkedByte off)

private theorem clw_00 : clWord 0x00 = 0x00757613#32 := by decide
private theorem clh_04 : clHalf 0x04 = 0xea09#16 := by decide
private theorem clh_06 : clHalf 0x06 = 0x4621#16 := by decide
private theorem clw_08 : clWord 0x08 = 0x00c5e763#32 := by decide
private theorem clw_0c : clWord 0x0c = 0x00053023#32 := by decide
private theorem clh_10 : clHalf 0x10 = 0x0521#16 := by decide
private theorem clh_12 : clHalf 0x12 = 0x15e1#16 := by decide
private theorem clh_14 : clHalf 0x14 = 0xbfd5#16 := by decide
private theorem clh_16 : clHalf 0x16 = 0xc591#16 := by decide
private theorem clh_22 : clHalf 0x22 = 0x8082#16 := by decide
private theorem cnrvc_00 : isRVC (clHalf 0x00) = false := by decide
private theorem cnrvc_08 : isRVC (clHalf 0x08) = false := by decide
private theorem cnrvc_0c : isRVC (clHalf 0x0c) = false := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_andi (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00757613#32).run s = .ok c_andi s := by
  unfold ext_decode encdec_backwards c_andi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem cdec_bnez (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xea09#16).run s = .ok c_bnez s := by
  unfold ext_decode_compressed encdec_compressed_backwards c_bnez
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem cdec_li8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4621#16).run s = .ok c_li8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c_li8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_bltu (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00c5e763#32).run s = .ok c_bltu s := by
  unfold ext_decode encdec_backwards c_bltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem cdec_sd (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00053023#32).run s = .ok c_sd s := by
  unfold ext_decode encdec_backwards c_sd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem cdec_add8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0521#16).run s = .ok c_add8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c_add8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cdec_sub8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x15e1#16).run s = .ok c_sub8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards c_sub8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cdec_jw (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xbfd5#16).run s = .ok c_j_w s := by
  unfold ext_decode_compressed encdec_compressed_backwards c_j_w
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem cdec_beqz (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xc591#16).run s = .ok c_beqz s := by
  unfold ext_decode_compressed encdec_compressed_backwards c_beqz
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem cdec_jr (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok c_jr s := by
  unfold ext_decode_compressed encdec_compressed_backwards c_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Common Memory, Alignment, and Retirement Helpers -/

private theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

private theorem cpuPut_reg_self (s : CPU) {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [hd]

private theorem cpuPut_reg_ne (s : CPU) {d r : Reg} (hr : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hr]

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool h0

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]; omega

private theorem sail_update_even (target : Addr) (h : target.toNat % 2 = 0) :
    Sail.BitVec.update target 0 0#1 = target := by
  have h0 : target[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', this]

private theorem isRVC_of_low3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 = 3) :
    isRVC (b1.append b0) = false := by
  have hextr : Sail.BitVec.extractLsb (b1.append b0) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = 3
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      BitVec.toNat_append, Nat.shiftLeft_eq]
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt
    rw [or_add_of_lt hlt]
    omega
  unfold isRVC
  rw [hextr]
  rfl

private theorem auipc_low_mod4 (hi20 : BitVec 20) :
    ((auipcWord hi20).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat]
  omega

private theorem jalr_low_mod4 (lo12 : BitVec 12) :
    ((jalrWord lo12).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, jalrWord_toNat]
  omega

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) :=
  BitVec.getLsbD_append

private theorem signExtend_auipc_shift (hi20 : BitVec 20) :
    (hi20 +++ 0#12).signExtend 64 = hi20.signExtend 64 <<< 12 := by
  have hmsb : (hi20 +++ 0#12).msb = hi20.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    change (hi20.append 0#12).getLsbD 31 = hi20.getLsbD 19
    rw [getLsbD_bvAppend]
    simp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (BitVec.signExtend 64 (hi20.append 0#12)).getLsbD k =
    (BitVec.signExtend 64 hi20 <<< 12).getLsbD k
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, getLsbD_bvAppend]
  by_cases h12 : k < 12
  · have hlt32 : k < 32 := by omega
    simp [hk, h12, hlt32]
  · by_cases h32 : k < 32
    · have hsub : k - 12 < 20 := by omega
      have hk64 : k - 12 < 64 := by omega
      simp [hk, h12, h32, hsub, hk64]
    · have hge20 : ¬(k - 12 < 20) := by omega
      have hk64 : k - 12 < 64 := by omega
      have hnot32 : ¬(k < 20 + 12) := by omega
      simp [hk, h12, hnot32, hge20, hk64, hmsb]

private theorem is_aligned4_false_of_mod2 {base : Addr} {n off : Nat}
    (hba : base.toNat % 4 = 0) (hwin : RAMWindow base n) (hoff : off < n) (hmod : off % 4 = 2) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false := by
  by_cases hal : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true
  · exfalso
    have hm : ((base + BitVec.ofNat 64 off).toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast] using hal
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _),
      show (4 : Int) = ((4 : Nat) : Int) from rfl, ← Int.natCast_emod] at hm
    have hm4 : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := Int.ofNat.inj hm
    have hno := hwin.noWrap
    have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hnat] at hm4
    omega
  · exact Bool.eq_false_iff.mpr hal

private theorem pc_mod2_at (base : Addr) (_hba : base.toNat % 4 = 0) {n : Nat} (hwin : RAMWindow base n)
    (off : Nat) (hoff : off < n) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hnat]; omega

private theorem codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr} {n : Nat}
    (hwin : RAMWindow base n)
    (himgRead : ∀ p, Within base.toNat n p → canRead p 1 = true)
    (off k : Nat) (hk : off + k ≤ n) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply himgRead
      unfold Within
      have hno := hwin.noWrap
      have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [hnat]; omega
    · rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
      exact ih (off + 1) (by omega)

private theorem read16_linked (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (off : Nat) (hoff : off + 1 < 18)
    (hMem : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte hi20 lo12 (off + 1)).append (linkedByte hi20 lo12 off)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

private theorem read32_linked (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (off : Nat) (hoff : off + 3 < 18)
    (hMem : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte hi20 lo12 (off + 3)).append (linkedByte hi20 lo12 (off + 2))).append
        (linkedByte hi20 lo12 (off + 1))).append (linkedByte hi20 lo12 off)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) (by omega)
  have h2 := hMem (off + 2) (by omega)
  have h3 := hMem (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

private theorem chalfAt_readValue {base : Addr} {mem : Lantern.Reference.Memory}
    (hmem : ∀ i < 36, mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ 36) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = clHalf off := by
  simp only [readValue, clHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h1, hmem (off + 1) (by omega), hmem off (by omega)]

private theorem cwordAt_readValue {base : Addr} {mem : Lantern.Reference.Memory}
    (hmem : ∀ i < 36, mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ 36) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = clWord off := by
  simp only [readValue, clWord]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h2 : base + BitVec.ofNat 64 off + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [h1, BitVec.add_assoc, show BitVec.ofNat 64 (off + 1) + 1#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h3 : base + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [h2, BitVec.add_assoc, show BitVec.ofNat 64 (off + 2) + 1#64 = BitVec.ofNat 64 (off + 3) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h3, h2, h1, hmem (off + 3) (by omega), hmem (off + 2) (by omega),
    hmem (off + 1) (by omega), hmem off (by omega)]

private theorem word32_bytes_roundtrip (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _hk
  simp only [getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have h : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) := by omega
  rcases h with h | h | h | h
  · simp [show k < 8 by omega]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega,
      show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega,
      show 24 + (k - 8 - 8 - 8) = k by omega]

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
    (hfit : base.toNat + 8 ≤ 2 ^ 64) (p : Address) (hnot : ¬Within base.toNat 8 p) :
    store64Mem m base v p = m p := by
  have heq : ∀ j < 8, p ≠ base + BitVec.ofNat 64 j := by
    intro j hj heqp
    apply hnot
    unfold Within
    have h1 : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
    rw [heqp, h1]; omega
  have h0 := heq 0 (by omega); have h1 := heq 1 (by omega)
  have h2 := heq 2 (by omega); have h3 := heq 3 (by omega)
  have h4 := heq 4 (by omega); have h5 := heq 5 (by omega)
  have h6 := heq 6 (by omega); have h7 := heq 7 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [store64Mem, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readLE_eq_of_pointwise (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have hb : byteAt m1 a = byteAt m2 a := by
      simpa [byteAt] using h 0 (by omega)
    have htail := ih (a + 1) fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega)
    rw [hb, htail]

private theorem readLE_bitVec_ofNat_gen (k : Nat) :
    ∀ (v : Nat), v < 2 ^ (8 * k) →
    ∀ (m : Lantern.Reference.Memory) (a : Nat),
      (∀ j < k, m (addr (a + j)) = (BitVec.ofNat (8 * k) v).extractLsb' (8 * j) 8) →
      readLE m a k = v := by
  induction k with
  | zero =>
    intro v hv _ _ _
    simp at hv
    simp [readLE, hv]
  | succ k ih =>
    intro v hv m a h
    unfold readLE
    have hb0 : (byteAt m a).toNat = v % 256 := by
      have h0 : m (addr a) = (BitVec.ofNat (8 * (k + 1)) v).extractLsb' 0 8 := by
        simpa using h 0 (by omega)
      change (m (addr a)).toNat = v % 256
      rw [h0]
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
      rw [Nat.mod_eq_of_lt hv]
    have htail : readLE m (a + 1) k = v / 256 := by
      apply ih (v / 256) (by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add] at hv; exact Nat.div_lt_of_lt_mul (by omega))
      intro j hj
      have hj1 := h (j + 1) (by omega)
      rw [show a + (j + 1) = (a + 1) + j by omega] at hj1
      rw [hj1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
      have hdiv_lt : v / 256 < 2 ^ (8 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add] at hv
        exact Nat.div_lt_of_lt_mul (by omega)
      rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hdiv_lt, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show 8 * (j + 1) = 8 + 8 * j by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [hb0, htail]
    omega

private theorem readLE_bitVec_ofNat_eq (m : Lantern.Reference.Memory) (a v : Nat)
    (hv : v < 2 ^ 64)
    (h : ∀ j < 8, m (addr (a + j)) = (BitVec.ofNat 64 v).extractLsb' (8 * j) 8) :
    readLE m a 8 = v :=
  readLE_bitVec_ofNat_gen 8 v (by simpa using hv) m a h

private theorem store64Mem_byte (m : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
    (hfit : base.toNat + 8 ≤ 2 ^ 64) (j : Nat) (hj : j < 8) :
    store64Mem m base v (base + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 8, (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + k < 2 ^ 64)]
  have hne : ∀ k < 8, k ≠ j → base + BitVec.ofNat 64 j ≠ base + BitVec.ofNat 64 k := fun k hk hne heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [hnat j hj, hnat k hk] at h1
    omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [store64Mem] <;> omega

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := store64Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexpand hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem run_JALR_any (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let target := s.reg x + imm.signExtend 64
  have hMask : Sail.BitVec.update target 0 0#1 = target := sail_update_even target hx2
  have hJump := run_jump_to m target board.bare (access0_of_mod2_local hx2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr, target]

private theorem retire_jalr_zero {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (imm : BitVec 12) (x : Reg)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let target := s.reg x + imm.signExtend 64
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx 0#5)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := target } := by
  intro target
  let link := (cpuAdvance s bytes).pc
  let next := setNextPC m link
  have hboardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have hregsNext := agree.regs.next link
  have hlink : next.regs.get? .nextPC = some link := lookup_setNextPC m link
  have hexec := run_JALR_any next s hregsNext hboardNext imm x 0#5 link hlink hx2
  let written := writeGpr (setNextPC next target) 0#5 link
  have hwritten : written = setNextPC next target := by simp [written, writeGpr]
  have hnextT : written.regs.get? .nextPC = some target := by
    rw [hwritten]; exact lookup_setNextPC next target
  have hboardW : ScalarBoard written := by
    rw [hwritten]; exact hboardNext.of_system (SystemRegistersAgree.setNextPC next target)
  have hregsNT : RegistersAgree written s := by
    rw [hwritten]; exact hregsNext.next target
  have hregsFinal : RegistersAgree (setPC written target) { s with pc := target } :=
    ⟨(hregsNT.setPC target).pc, (hregsNT.setPC target).gprs⟩
  refine ⟨setPC written target, ?_, ?_, ⟨hregsFinal, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [next, link] at hexec ⊢
    simp only [hexec]
    change (do tick_pc (); pure true).run written = .ok true (setPC written target)
    rw [run_bind, run_tick_pc written target hnextT]
    rfl
  · exact hboardW.of_system (SystemRegistersAgree.setPC written target)
  · have hmem : (setPC written target).mem = m.mem := by
      rw [hwritten]; rfl
    exact agree.ram.of_mem_eq hmem

private theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2_local (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BLTU).run m = _
  unfold execute_BTYPE
  by_cases hlt : (s.reg x).toNat < (s.reg y).toNat
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = true := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_lt.mpr hlt)
    simp [hlt, hz, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = false := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_lt.mp hlt)
    simp [hlt, hz, run_readGpr _ _ h, RETIRE_SUCCESS]

/-! ## Prefix Step Lemmas (`step_0 .. step_6`) -/

private theorem step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 18) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 18 p → canRead p 1 = true)
    (hCode : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + 0#64) :
    ∃ m', stepScalar.run m = .ok (some i0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact pc_mod2_at base hBase4 hPlaced 0 (by decide) (by decide)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 0) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 0) (size := 4) (by decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 0 2 (by decide)
  have hSpan4 : canReadSpan canRead s.pc 4 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 0 4 (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x4661#16 := by
    rw [hPc, read16_linked s base hi20 lo12 0 (by decide) hCode]
    simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (24#12, zreg, .Regidx 12#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i0).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i0, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 12#5 24#64) := by
    have hr1 := hAgree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have h24 : (24#12 : BitVec 12).signExtend 64 = 24#64 := by decide
    have he := exec_ITYPE next s hr1 24#12 0#5 12#5 .ADDI
    dsimp only [exp]; rw [hz]; simpa [h0, h24] using he
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i0 exp 12#5 24#64 hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) (fun _ => hSpan4) 0x4661#16 hw16 (by decide) i0 (dec0 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 18) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 18 p → canRead p 1 = true)
    (hCode : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + 2#64)
    (hWin_d : RAMWindow (s.reg 10#5 + 8#64) 8)
    (hAl_d : (s.reg 10#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact pc_mod2_at base hBase4 hPlaced 2 (by decide) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hPc]; exact is_aligned4_false_of_mod2 hBase4 hPlaced (by decide) (by decide)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 2) (size := 2) (by decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 2 2 (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0xe510#16 := by
    rw [hPc, read16_linked s base hi20 lo12 2 (by decide) hCode]
    simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_S (.STORE (8#12, .Regidx 12#5, .Regidx 10#5, 8))
  have hexpand : (executeSupported i1).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  have h8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 i1 12#5 10#5 8#12
      (by rwa [h8]) (by rwa [h8]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2
    (fun hal => by rw [hal] at hnot4; contradiction)
    (fun _ => hSpan2)
    (fun hal => by rw [hal] at hnot4; contradiction)
    0xe510#16 hw16 (by decide) i1 (dec1 m hBoard) hret
  have hcpu : CPU.mk (cpuAdvance s 2).pc s.regs
      (store64Mem s.mem (s.reg 10#5 + (8#12 : BitVec 12).signExtend 64) (s.reg 12#5)) =
      cpuStep s i1 := by
    rw [h8, cpuStep_i1]; rfl
  rw [hcpu] at hagree'
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 18) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 18 p → canRead p 1 = true)
    (hCode : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + 4#64)
    (hWin_d : RAMWindow (s.reg 10#5 + 16#64) 8)
    (hAl_d : (s.reg 10#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i2) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact pc_mod2_at base hBase4 hPlaced 4 (by decide) (by decide)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 4) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 4) (size := 4) (by decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 4 2 (by decide)
  have hSpan4 : canReadSpan canRead s.pc 4 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 4 4 (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0xe90c#16 := by
    rw [hPc, read16_linked s base hi20 lo12 4 (by decide) hCode]
    simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_S (.STORE (16#12, .Regidx 11#5, .Regidx 10#5, 8))
  have hexpand : (executeSupported i2).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, exp]; rfl
  have h16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 i2 11#5 10#5 16#12
      (by rwa [h16]) (by rwa [h16]) hexpand
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) (fun _ => hSpan4) 0xe90c#16 hw16 (by decide) i2 (dec2 m hBoard) hret
  have hcpu : CPU.mk (cpuAdvance s 2).pc s.regs
      (store64Mem s.mem (s.reg 10#5 + (16#12 : BitVec 12).signExtend 64) (s.reg 11#5)) =
      cpuStep s i2 := by
    rw [h16, cpuStep_i2]; rfl
  rw [hcpu] at hagree'
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_3 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 18) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 18 p → canRead p 1 = true)
    (hCode : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + 6#64) :
    ∃ m', stepScalar.run m = .ok (some i3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i3) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact pc_mod2_at base hBase4 hPlaced 6 (by decide) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hPc]; exact is_aligned4_false_of_mod2 hBase4 hPlaced (by decide) (by decide)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 6) (size := 2) (by decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 6 2 (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x0561#16 := by
    rw [hPc, read16_linked s base hi20 lo12 6 (by decide) hCode]
    simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_I (.ITYPE (24#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i3).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i3, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 (s.reg 10#5 + 24#64)) := by
    have hr1 := hAgree.regs.next (cpuAdvance s 2).pc
    have h24 : (24#12 : BitVec 12).signExtend 64 = 24#64 := by decide
    simpa [exp, h24] using exec_ITYPE next s hr1 24#12 10#5 10#5 .ADDI
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i3 exp 10#5 (s.reg 10#5 + 24#64) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2
    (fun hal => by rw [hal] at hnot4; contradiction)
    (fun _ => hSpan2)
    (fun hal => by rw [hal] at hnot4; contradiction)
    0x0561#16 hw16 (by decide) i3 (dec3 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 18) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 18 p → canRead p 1 = true)
    (hCode : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + 8#64) :
    ∃ m', stepScalar.run m = .ok (some i4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i4) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact pc_mod2_at base hBase4 hPlaced 8 (by decide) (by decide)
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := 8) (size := 2) (by decide)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := 8) (size := 4) (by decide)
  have hSpan2 : canReadSpan canRead s.pc 2 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 8 2 (by decide)
  have hSpan4 : canReadSpan canRead s.pc 4 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 8 4 (by decide)
  have hw16 : readValue s.mem s.pc 2 = 0x058e#16 := by
    rw [hPc, read16_linked s base hi20 lo12 8 (by decide) hCode]
    simp [linkedByte]; decide
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 11#5, .Regidx 11#5, .SLLI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i4).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 11#5 (s.reg 11#5 <<< 3)) := by
    simpa [exp] using exec_SHIFTIOP next s (hAgree.regs.next (cpuAdvance s 2).pc) 3#6 11#5 11#5 .SLLI
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i4 exp 11#5 (s.reg 11#5 <<< 3) hexpand hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4
    (fun _ => hSpan2) (fun _ => hSpan4) 0x058e#16 hw16 (by decide) i4 (dec4 m hBoard) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 18) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 18 p → canRead p 1 = true)
    (hCode : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + 10#64) :
    ∃ m', stepScalar.run m = .ok (some (i5 hi20)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i5 hi20)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact pc_mod2_at base hBase4 hPlaced 10 (by decide) (by decide)
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 10) (size := 4) (by decide)
  have hSpan4 : canReadSpan canRead s.pc 4 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 10 4 (by decide)
  have hSpan2a : canReadSpan canRead s.pc 2 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 10 2 (by decide)
  have hSpan2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hPlaced hImgRead 12 2 (by decide)
  have hw32 : readValue s.mem s.pc 4 = auipcWord hi20 := by
    rw [hPc, read32_linked s base hi20 lo12 10 (by decide) hCode]
    simpa [linkedByte] using word32_bytes_roundtrip (auipcWord hi20)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi20 lo12 10 (by decide) hCode]
    simp only [linkedByte]
    exact isRVC_of_low3 _ _ (auipc_low_mod4 hi20)
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 6#5 hi20
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 (i5 hi20) 6#5 (s.pc + (hi20 +++ 0#12).signExtend 64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan4) (fun _ => hSpan2a) (fun _ => hSpan2b)
    (auipcWord hi20) hw32 hnrvc (i5 hi20) (dec5 m hBoard hi20) hret
  exact ⟨m', hstep, hboard', hagree'⟩

private theorem step_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 18) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 18 p → canRead p 1 = true)
    (hCode : ∀ i < 18, s.mem (base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i)
    (hPc : s.pc = base + 14#64)
    (hTargetMod : (s.reg 6#5 + lo12.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (i6 lo12)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (i6 lo12)) := by
  have hm2 : s.pc.toNat % 2 = 0 := by rw [hPc]; exact pc_mod2_at base hBase4 hPlaced 14 (by decide) (by decide)
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := 14) (size := 4) (by decide)
  have hSpan4 : canReadSpan canRead s.pc 4 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 14 4 (by decide)
  have hSpan2a : canReadSpan canRead s.pc 2 = true := by
    rw [hPc]; exact codeSpan_ok hPlaced hImgRead 14 2 (by decide)
  have hSpan2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact codeSpan_ok hPlaced hImgRead 16 2 (by decide)
  have hw32 : readValue s.mem s.pc 4 = jalrWord lo12 := by
    rw [hPc, read32_linked s base hi20 lo12 14 (by decide) hCode]
    simp only [linkedByte]
    exact word32_bytes_roundtrip (jalrWord lo12)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base hi20 lo12 14 (by decide) hCode]
    simp only [linkedByte]
    exact isRVC_of_low3 _ _ (jalr_low_mod4 lo12)
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_jalr_zero m s hAgree hBoard 4 lo12 6#5 hTargetMod
  have hstep := stepScalar_base m m' s hAgree hBoard hm2 hWin4
    (fun _ => hSpan4) (fun _ => hSpan2a) (fun _ => hSpan2b)
    (jalrWord lo12) hw32 hnrvc (i6 lo12) (dec6 m hBoard lo12) hret
  have hMask : Sail.BitVec.update (s.reg 6#5 + lo12.signExtend 64) 0 0#1 =
      s.reg 6#5 + lo12.signExtend 64 := sail_update_even _ hTargetMod
  have hagree'' : StateAgrees canRead m' (cpuStep s (i6 lo12)) := by
    simpa [cpuStep, hMask] using hagree'
  exact ⟨m', hstep, hboard', hagree''⟩

/-! ## Callee Wide-Path Step Lemmas -/

private theorem callee_loaded_of_mem_eq {base : Addr} {s s0 : CPU}
    (hl : Lantern.RISCV64.lantern_zero.Loaded base s0) (hm : s.mem = s0.mem) :
    Lantern.RISCV64.lantern_zero.Loaded base s :=
  ⟨hl.1, hl.2.1, fun i hi => by rw [hm]; exact hl.2.2 i hi⟩

private theorem ramWindow_of_sub {dst n off k : Nat}
    (hwin : ∀ p, Within dst n p → RAMWindow p 1) (hFit : Fits dst n)
    (hk : 0 < k) (hoff : off + k ≤ n) :
    RAMWindow (addr (dst + off)) k := by
  have h0 : RAMWindow (addr (dst + off)) 1 := by
    apply hwin
    unfold Within
    have hf : dst + off < 2 ^ 64 := by unfold Fits at hFit; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega
  have h1 : RAMWindow (addr (dst + (off + (k - 1)))) 1 := by
    apply hwin
    unfold Within
    have hf : dst + (off + (k - 1)) < 2 ^ 64 := by unfold Fits at hFit; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega
  have hf1 : dst + off < 2 ^ 64 := by unfold Fits at hFit; omega
  have hf2 : dst + (off + (k - 1)) < 2 ^ 64 := by unfold Fits at hFit; omega
  have hn1 : (addr (dst + off)).toNat = dst + off := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1]
  have hn2 : (addr (dst + (off + (k - 1)))).toNat = dst + (off + (k - 1)) := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf2]
  unfold RAMWindow at h0 h1 ⊢
  rw [hn1] at h0 ⊢
  rw [hn2] at h1
  omega

private theorem cstep_andi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0#64) :
    ∃ m1, stepScalar.run m = .ok (some c_andi) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_andi) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 0 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00757613#32 := by
    rw [hpc, cwordAt_readValue hmem 0 (by decide), clw_00]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, chalfAt_readValue hmem 0 (by decide), cnrvc_00]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported c_andi).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 10#5 &&& 7#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have h7 : (7#12 : BitVec 12).signExtend 64 = 7#64 := by decide
    simpa [c_andi, h7] using exec_ITYPE next s hr1 7#12 10#5 12#5 .ANDI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 c_andi 12#5 (s.reg 10#5 &&& 7#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 0 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 0 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 2 2 (by decide))
    0x00757613#32 hread4 hnrvc c_andi (cdec_andi m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem cstep_bnez {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x04#64) :
    ∃ m1, stepScalar.run m = .ok (some c_bnez) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_bnez) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 4 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xea09#16 := by
    rw [hpc, chalfAt_readValue hmem 4 (by decide), clh_04]
  let exp : instruction := .Make_instruction_B (.BTYPE (18#13, zreg, .Regidx 12#5, .BNE))
  have hcr : creg2reg_idx (.Cregidx 4#3) = .Regidx 12#5 := rfl
  have hexpand : (executeSupported c_bnez).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, c_bnez, exp]
    simp [hcr, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (if decide (s.reg 12#5 ≠ 0#64) then setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.pc + 18#64)
         else setNextPC m (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BNE (setNextPC m (cpuAdvance s 2).pc) s hr1 hb1 12#5 0#5 18#13 (by decide) hpc2
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have h18 : (18#13 : BitVec 13).signExtend 64 = 18#64 := by decide
    simpa [exp, hz, h0, h18] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch_expanded m s hagree hboard 2 c_bnez exp (decide (s.reg 12#5 ≠ 0#64)) (s.pc + 18#64)
      hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 4) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 4 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 4 4 (by decide))
    0xea09#16 hread2 (by decide) c_bnez (cdec_bnez m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 12#5 ≠ 0#64) = true then s.pc + 18#64 else (cpuAdvance s 2).pc } =
      Lantern.RISCV64.lantern_zero.cpuStep s c_bnez := by
    simp [Lantern.RISCV64.lantern_zero.cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem cstep_li8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x06#64) :
    ∃ m1, stepScalar.run m = .ok (some c_li8) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_li8) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 6 (by decide) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hpc]; exact is_aligned4_false_of_mod2 hba hwin (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4621#16 := by
    rw [hpc, chalfAt_readValue hmem 6 (by decide), clh_06]
  let exp : instruction := .Make_instruction_I (.ITYPE (8#12, zreg, .Regidx 12#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported c_li8).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, c_li8, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 12#5 8#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have h8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := by decide
    have he := exec_ITYPE next s hr1 8#12 0#5 12#5 .ADDI
    dsimp only [exp]; rw [hz]; simpa [h0, h8] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 c_li8 exp 12#5 8#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 6) (size := 2) (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 6 2 (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    0x4621#16 hread2 (by decide) c_li8 (cdec_li8 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem cstep_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x08#64) :
    ∃ m1, stepScalar.run m = .ok (some c_bltu) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_bltu) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 8 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00c5e763#32 := by
    rw [hpc, cwordAt_readValue hmem 8 (by decide), clw_08]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, chalfAt_readValue hmem 8 (by decide), cnrvc_08]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported c_bltu).run next = .ok (.Retire_Success ())
      (if decide ((s.reg 11#5).toNat < (s.reg 12#5).toNat) then setNextPC next (s.pc + 14#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have he := run_BTYPE_BLTU next s hr1 hb1 11#5 12#5 14#13 (by decide) hpc2
    have h14 : (14#13 : BitVec 13).signExtend 64 = 14#64 := by decide
    rw [h14] at he
    by_cases hlt : (s.reg 11#5).toNat < (s.reg 12#5).toNat
    · simp [hlt, he]
    · simp [hlt, he]
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch m s hagree hboard 4 c_bltu (decide ((s.reg 11#5).toNat < (s.reg 12#5).toNat))
      (s.pc + 14#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 8 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 8 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 10 2 (by decide))
    0x00c5e763#32 hread4 hnrvc c_bltu (cdec_bltu m hboard) hret
  have hcpu : { s with pc := if decide ((s.reg 11#5).toNat < (s.reg 12#5).toNat) = true
      then s.pc + 14#64 else (cpuAdvance s 4).pc } =
      Lantern.RISCV64.lantern_zero.cpuStep s c_bltu := by
    simp [Lantern.RISCV64.lantern_zero.cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem cstep_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x0c#64)
    (hwin_d : RAMWindow (s.reg 10#5) 8)
    (hal_d : (s.reg 10#5).toNat % 8 = 0) :
    ∃ m1, stepScalar.run m = .ok (some c_sd) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_sd) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 12 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00053023#32 := by
    rw [hpc, cwordAt_readValue hmem 12 (by decide), clw_0c]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, chalfAt_readValue hmem 12 (by decide), cnrvc_0c]
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hret := retire_store_8 m s hagree hboard 0#5 10#5 0#12
    (by simpa [h0, BitVec.add_zero] using hwin_d)
    (by simpa [h0, BitVec.add_zero] using hal_d)
  rcases hret with ⟨m1, hm1_ret, hboard1, hagree1⟩
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 12) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 12 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 12 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 14 2 (by decide))
    0x00053023#32 hread4 hnrvc c_sd (cdec_sd m hboard) hm1_ret
  have hzr : s.reg 0#5 = 0#64 := rfl
  have hcpu : { s with
      pc := (cpuAdvance s 4).pc
      mem := fun p =>
        if p = s.reg 10#5 + 7#64 then (0#64 : Addr).extractLsb' 56 8
        else if p = s.reg 10#5 + 6#64 then (0#64 : Addr).extractLsb' 48 8
        else if p = s.reg 10#5 + 5#64 then (0#64 : Addr).extractLsb' 40 8
        else if p = s.reg 10#5 + 4#64 then (0#64 : Addr).extractLsb' 32 8
        else if p = s.reg 10#5 + 3#64 then (0#64 : Addr).extractLsb' 24 8
        else if p = s.reg 10#5 + 2#64 then (0#64 : Addr).extractLsb' 16 8
        else if p = s.reg 10#5 + 1#64 then (0#64 : Addr).extractLsb' 8 8
        else if p = s.reg 10#5 then (0#64 : Addr).extractLsb' 0 8
        else s.mem p } = Lantern.RISCV64.lantern_zero.cpuStep s c_sd := rfl
  have hagree1' : StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_sd) := by
    rw [← hcpu]; simpa [h0, BitVec.add_zero, hzr] using hagree1
  exact ⟨m1, hstep, hboard1, hagree1'⟩

private theorem cstep_add8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x10#64) :
    ∃ m1, stepScalar.run m = .ok (some c_add8) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_add8) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 16 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x0521#16 := by
    rw [hpc, chalfAt_readValue hmem 16 (by decide), clh_10]
  let exp : instruction := .Make_instruction_I (.ITYPE (8#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported c_add8).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, c_add8, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 (s.reg 10#5 + 8#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have h8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := by decide
    simpa [exp, h8] using exec_ITYPE next s hr1 8#12 10#5 10#5 .ADDI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 c_add8 exp 10#5 (s.reg 10#5 + 8#64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 16) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 16) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 16 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 16 4 (by decide))
    0x0521#16 hread2 (by decide) c_add8 (cdec_add8 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem cstep_sub8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x12#64) :
    ∃ m1, stepScalar.run m = .ok (some c_sub8) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_sub8) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 18 (by decide) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hpc]; exact is_aligned4_false_of_mod2 hba hwin (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x15e1#16 := by
    rw [hpc, chalfAt_readValue hmem 18 (by decide), clh_12]
  let exp : instruction := .Make_instruction_I (.ITYPE (0xff8#12, .Regidx 11#5, .Regidx 11#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported c_sub8).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, c_sub8, exp]
    simp [sign_extend, Sail.BitVec.signExtend, show (0x38#6 : BitVec 6).signExtend 12 = 0xff8#12 from by decide]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 11#5 (s.reg 11#5 + 0xfffffffffffffff8#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have h8 : (0xff8#12 : BitVec 12).signExtend 64 = 0xfffffffffffffff8#64 := by decide
    simpa [exp, h8] using exec_ITYPE next s hr1 0xff8#12 11#5 11#5 .ADDI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 c_sub8 exp 11#5 (s.reg 11#5 + 0xfffffffffffffff8#64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 18) (size := 2) (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 18 2 (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    0x15e1#16 hread2 (by decide) c_sub8 (cdec_sub8 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem cstep_jw {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x14#64) :
    ∃ m1, stepScalar.run m = .ok (some c_j_w) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_j_w) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 20 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xbfd5#16 := by
    rw [hpc, chalfAt_readValue hmem 20 (by decide), clh_14]
  let imm21 : BitVec 21 := (0x7fa#11 +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, zreg))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported c_j_w).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, c_j_w, exp, imm21]
    simp [sign_extend, Sail.BitVec.signExtend]
  have himm64 : imm21.signExtend 64 = (0x7fa#11 +++ 0#1).signExtend 64 := by decide
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.pc + (0x7fa#11 +++ 0#1).signExtend 64)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_JAL next s hr1 hb1 0#5 imm21 (cpuAdvance s 2).pc (lookup_setNextPC m _) himm2 hpc2
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz, himm64] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_jump_expanded m s hagree hboard 2 c_j_w exp (s.pc + (0x7fa#11 +++ 0#1).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 20) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 20) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 20 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 20 4 (by decide))
    0xbfd5#16 hread2 (by decide) c_j_w (cdec_jw m hboard) hret
  have hcpu : { s with pc := s.pc + (0x7fa#11 +++ 0#1).signExtend 64 } =
      Lantern.RISCV64.lantern_zero.cpuStep s c_j_w := by
    simp [Lantern.RISCV64.lantern_zero.cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem cstep_beqz {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x16#64) :
    ∃ m1, stepScalar.run m = .ok (some c_beqz) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_beqz) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 22 (by decide) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hpc]; exact is_aligned4_false_of_mod2 hba hwin (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xc591#16 := by
    rw [hpc, chalfAt_readValue hmem 22 (by decide), clh_16]
  let exp : instruction := .Make_instruction_B (.BTYPE (12#13, zreg, .Regidx 11#5, .BEQ))
  have hcr : creg2reg_idx (.Cregidx 3#3) = .Regidx 11#5 := rfl
  have hexpand : (executeSupported c_beqz).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, c_beqz, exp]
    simp [hcr, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (if decide (s.reg 11#5 = 0#64) then setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.pc + 12#64)
         else setNextPC m (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 2).pc) s hr1 hb1 11#5 0#5 12#13 (by decide) hpc2
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have h12 : (12#13 : BitVec 13).signExtend 64 = 12#64 := by decide
    simpa [exp, hz, h0, h12] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch_expanded m s hagree hboard 2 c_beqz exp (decide (s.reg 11#5 = 0#64)) (s.pc + 12#64)
      hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 22) (size := 2) (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 22 2 (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    0xc591#16 hread2 (by decide) c_beqz (cdec_beqz m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 11#5 = 0#64) = true then s.pc + 12#64 else (cpuAdvance s 2).pc } =
      Lantern.RISCV64.lantern_zero.cpuStep s c_beqz := by
    simp [Lantern.RISCV64.lantern_zero.cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem cstep_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x22#64)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m1, stepScalar.run m = .ok (some c_jr) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (Lantern.RISCV64.lantern_zero.cpuStep s c_jr) := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = Lantern.RISCV64.lantern_zero.linkedByte i := by
    simpa [calleeBytes_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 34 (by decide) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hpc]; exact is_aligned4_false_of_mod2 hba hwin (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, chalfAt_readValue hmem 34 (by decide), clh_22]
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hz : zreg = .Regidx 0#5 := rfl
  have hexpand : (executeSupported c_jr).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp [executeSupported, executeScalar, exp, zeros]
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hr1 hb1 1#5 0#5
      (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
    simpa [exp, hz] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_jump_expanded m s hagree hboard 2 c_jr exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 34) (size := 2) (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 34 2 (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    0x8082#16 hread2 (by decide) c_jr (cdec_jr m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

/-! ## Canonical Event Sequences -/

private def prefixEvents (base sp : Addr) (list : Nat) : List Event :=
  [⟨base + 0#64, sp, [], none⟩,
   ⟨base + 2#64, sp, [⟨true, addr list + 8#64, 8⟩], none⟩,
   ⟨base + 4#64, sp, [⟨true, addr list + 16#64, 8⟩], none⟩,
   ⟨base + 6#64, sp, [], none⟩,
   ⟨base + 8#64, sp, [], none⟩,
   ⟨base + 10#64, sp, [], none⟩,
   ⟨base + 14#64, sp, [], none⟩]

private def calleeWideLoopEvents (base sp : Addr) (dst : Nat) : Nat → Nat → List Event
  | _, 0 =>
    [⟨base + 0x08#64, sp, [], none⟩,
     ⟨base + 0x16#64, sp, [], none⟩,
     ⟨base + 0x22#64, sp, [], none⟩]
  | written, q + 1 =>
    [⟨base + 0x08#64, sp, [], none⟩,
     ⟨base + 0x0c#64, sp, [⟨true, addr (dst + written), 8⟩], none⟩,
     ⟨base + 0x10#64, sp, [], none⟩,
     ⟨base + 0x12#64, sp, [], none⟩,
     ⟨base + 0x14#64, sp, [], none⟩] ++ calleeWideLoopEvents base sp dst (written + 8) q

private def calleeWideEvents (base sp : Addr) (dst n : Nat) : List Event :=
  [⟨base + 0x00#64, sp, [], none⟩,
   ⟨base + 0x04#64, sp, [], none⟩,
   ⟨base + 0x06#64, sp, [], none⟩] ++ calleeWideLoopEvents base sp dst 0 n

private theorem calleeWideLoopEvents_len (b sp : Addr) (dst : Nat) :
    ∀ written q, (calleeWideLoopEvents b sp dst written q).length = 5 * q + 3
  | _, 0 => rfl
  | written, q + 1 => by
    simp only [calleeWideLoopEvents, List.length_append, List.length_cons, List.length_nil]
    rw [calleeWideLoopEvents_len b sp dst (written + 8) q]
    omega

private theorem calleeWideEvents_len (b sp : Addr) (dst n : Nat) :
    (calleeWideEvents b sp dst n).length = 5 * n + 6 := by
  simp only [calleeWideEvents, List.length_append, List.length_cons, List.length_nil]
  rw [calleeWideLoopEvents_len b sp dst 0 n]
  omega

private theorem calleeWideLoopEvents_reads (b sp : Addr) (dst : Nat) :
    ∀ written q,
      ((calleeWideLoopEvents b sp dst written q).flatMap Event.accesses).filter (fun d => d.write == false) = []
  | _, 0 => rfl
  | written, q + 1 => by
    simp only [calleeWideLoopEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_append, List.filter_cons, List.filter_nil]
    exact calleeWideLoopEvents_reads b sp dst (written + 8) q

private theorem calleeWideEvents_reads (b sp : Addr) (dst n : Nat) :
    ((calleeWideEvents b sp dst n).flatMap Event.accesses).filter (fun d => d.write == false) = [] := by
  simp only [calleeWideEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append]
  exact calleeWideLoopEvents_reads b sp dst 0 n

private def calleeWideWrites (dst : Nat) : Nat → Nat → List Address
  | _, 0 => []
  | written, q + 1 => (List.range 8).map (fun j => addr (dst + written) + BitVec.ofNat 64 j) ++
      calleeWideWrites dst (written + 8) q

private theorem calleeWideLoopEvents_writes (b sp : Addr) (dst : Nat) :
    ∀ written q,
      (((calleeWideLoopEvents b sp dst written q).flatMap Event.accesses).filter
        (fun d => d.write == true)).flatMap DataAccess.addresses =
      calleeWideWrites dst written q
  | _, 0 => rfl
  | written, q + 1 => by
    simp only [calleeWideLoopEvents, calleeWideWrites, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.nil_append, List.filter_append, List.filter_cons,
      List.filter_nil, beq_self_eq_true, ↓reduceIte, DataAccess.addresses]
    congr 1
    exact calleeWideLoopEvents_writes b sp dst (written + 8) q

private theorem calleeWideEvents_writes (b sp : Addr) (dst n : Nat) :
    (((calleeWideEvents b sp dst n).flatMap Event.accesses).filter
      (fun d => d.write == true)).flatMap DataAccess.addresses =
    calleeWideWrites dst 0 n := by
  simp only [calleeWideEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append]
  exact calleeWideLoopEvents_writes b sp dst 0 n

private theorem calleeWideLoopEvents_calls (b sp : Addr) (dst : Nat) (cn : Addr → String) :
    ∀ written q, (calleeWideLoopEvents b sp dst written q).filterMap (fun ev => ev.target.map cn) = []
  | _, 0 => rfl
  | written, q + 1 => by
    simp only [calleeWideLoopEvents, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      Option.map_none, List.nil_append]
    exact calleeWideLoopEvents_calls b sp dst cn (written + 8) q

private theorem calleeWideEvents_calls (b sp : Addr) (dst n : Nat) (cn : Addr → String) :
    (calleeWideEvents b sp dst n).filterMap (fun ev => ev.target.map cn) = [] := by
  simp only [calleeWideEvents, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    Option.map_none, List.nil_append]
  exact calleeWideLoopEvents_calls b sp dst cn 0 n

private theorem calleeWideLoopEvents_sp (b sp : Addr) (dst : Nat) :
    ∀ written q, ∀ ev ∈ calleeWideLoopEvents b sp dst written q, ev.sp = sp
  | _, 0, ev, hev => by
    simp only [calleeWideLoopEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rfl
  | written, q + 1, ev, hev => by
    simp only [calleeWideLoopEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact calleeWideLoopEvents_sp b sp dst (written + 8) q ev hev

private theorem calleeWideEvents_sp (b sp : Addr) (dst n : Nat) :
    ∀ ev ∈ calleeWideEvents b sp dst n, ev.sp = sp := by
  intro ev hev
  simp only [calleeWideEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with (rfl | rfl | rfl) | hev
  · rfl
  · rfl
  · rfl
  · exact calleeWideLoopEvents_sp b sp dst 0 n ev hev

private theorem foldl_max_zero {α : Type} (l : List α) (f : α → Nat) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).foldl max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    have ha : f a = 0 := hf a List.mem_cons_self
    rw [ha, show max 0 0 = 0 from rfl]
    exact ih fun x hx => hf x (List.mem_cons_of_mem a hx)

/-! ## Callee Wide-Path Execution (`SailWalk` & `lantern_zero.SailWalk`) -/

private structure CalleeLoopInv (calleeBase : Addr) (sp : Addr) (dst qTotal : Nat)
    (written remCount : Nat) (s : CPU) : Prop where
  placed : Lantern.RISCV64.lantern_zero.Loaded calleeBase s
  a0 : s.reg 10#5 = addr (dst + written)
  a1 : s.reg 11#5 = BitVec.ofNat 64 (8 * remCount)
  ra : (s.reg 1#5).toNat % 2 = 0
  sp : s.reg 2#5 = sp

private theorem callee_wide_loop
    (canRead : Addr → Nat → Bool) (calleeBase sp : Addr) (dst qTotal : Nat)
    (himgRead : ∀ p, Within calleeBase.toNat 36 p → canRead p 1 = true)
    (hwin_all : ∀ p, Within dst (8 * qTotal) p → RAMWindow p 1)
    (hfit : Fits dst (8 * qTotal))
    (h8q_lt : 8 * qTotal < 2 ^ 64)
    (hdmod : dst % 8 = 0)
    (hCalleeDisj : ∀ p, Within dst (8 * qTotal) p → ¬Within calleeBase.toNat 36 p) :
    ∀ rem written ms s, written + 8 * rem = 8 * qTotal → written % 8 = 0 →
      s.pc = calleeBase + 0x08#64 → s.reg 12#5 = 8#64 →
      ScalarBoard ms → StateAgrees canRead ms s →
      CalleeLoopInv calleeBase sp dst qTotal written rem s →
      ∃ fSail fCpu,
        SailWalk canRead ms s fSail fCpu (calleeWideLoopEvents calleeBase sp dst written rem) ∧
        Lantern.RISCV64.lantern_zero.SailWalk canRead ms s fSail fCpu
          (calleeWideLoopEvents calleeBase sp dst written rem) := by
  intro rem
  induction rem with
  | zero =>
    intro written ms s _hsum _hwmod hpc ha2 hbd hag hs
    have hlt : (s.reg 11#5).toNat < (s.reg 12#5).toNat := by
      rw [hs.a1, ha2]; decide
    obtain ⟨m1, hm1, hbd1, hag1⟩ := cstep_bltu ms s calleeBase hag hbd hs.placed himgRead hpc
    obtain ⟨s1, hs1_zero⟩ : ∃ s1, s1 = Lantern.RISCV64.lantern_zero.cpuStep s c_bltu := ⟨_, rfl⟩
    have hs1_def : s1 = cpuStep s c_bltu := hs1_zero
    have hs1_pc : s1.pc = calleeBase + 0x16#64 := by
      rw [hs1_zero, cpuStep_c_bltu]; simp [hlt, hpc, BitVec.add_assoc]
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun _ => by rw [hs1_zero, cpuStep_c_bltu]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1_zero, cpuStep_c_bltu]
    have hpl1 : Lantern.RISCV64.lantern_zero.Loaded calleeBase s1 :=
      callee_loaded_of_mem_eq hs.placed hs1_mem
    rw [← hs1_zero] at hag1
    obtain ⟨m2, hm2, hbd2, hag2⟩ := cstep_beqz m1 s1 calleeBase hag1 hbd1 hpl1 himgRead hs1_pc
    obtain ⟨s2, hs2_zero⟩ : ∃ s2, s2 = Lantern.RISCV64.lantern_zero.cpuStep s1 c_beqz := ⟨_, rfl⟩
    have hs2_def : s2 = cpuStep s1 c_beqz := hs2_zero
    have ha1_z : s1.reg 11#5 = 0#64 := by
      rw [hs1_reg, hs.a1]
    have hs2_pc : s2.pc = calleeBase + 0x22#64 := by
      rw [hs2_zero, cpuStep_c_beqz]; simp [ha1_z, hs1_pc, BitVec.add_assoc]
    have hs2_reg : ∀ r, s2.reg r = s.reg r := fun r => by rw [hs2_zero, cpuStep_c_beqz]; exact hs1_reg r
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_zero, cpuStep_c_beqz]
    have hpl2 : Lantern.RISCV64.lantern_zero.Loaded calleeBase s2 :=
      callee_loaded_of_mem_eq hpl1 hs2_mem
    rw [← hs2_zero] at hag2
    obtain ⟨m3, hm3, _hbd3, hag3⟩ :=
      cstep_jr m2 s2 calleeBase hag2 hbd2 hpl2 himgRead hs2_pc (by rw [hs2_reg]; exact hs.ra)
    obtain ⟨s3, hs3_zero⟩ : ∃ s3, s3 = Lantern.RISCV64.lantern_zero.cpuStep s2 c_jr := ⟨_, rfl⟩
    have hs3_def : s3 = cpuStep s2 c_jr := hs3_zero
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s c_bltu, none⟩ : Event) =
        ⟨calleeBase + 0x08#64, sp, [], none⟩ := by rw [hpc, hs.sp]; rfl
    have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 c_beqz, none⟩ : Event) =
        ⟨calleeBase + 0x16#64, sp, [], none⟩ := by rw [hs1_pc, hs1_reg, hs.sp]; rfl
    have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 c_jr, none⟩ : Event) =
        ⟨calleeBase + 0x22#64, sp, [], none⟩ := by rw [hs2_pc, hs2_reg, hs.sp]; rfl
    refine ⟨m3, s3, ?_, ?_⟩
    · dsimp only [calleeWideLoopEvents]
      rw [← hev0, ← hev1, ← hev2]
      exact GenericSailWalk.step (i := c_bltu) rfl hm1 hs1_def hag1
        (GenericSailWalk.step (i := c_beqz) rfl hm2 hs2_def hag2
          (GenericSailWalk.last (i := c_jr) rfl hm3 hs3_def (hs3_zero ▸ hag3)))
    · have hev0' : (⟨s.pc, s.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s c_bltu, none⟩ : Event) =
          ⟨calleeBase + 0x08#64, sp, [], none⟩ := by rw [hpc, hs.sp]; rfl
      have hev1' : (⟨s1.pc, s1.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s1 c_beqz, none⟩ : Event) =
          ⟨calleeBase + 0x16#64, sp, [], none⟩ := by rw [hs1_pc, hs1_reg, hs.sp]; rfl
      have hev2' : (⟨s2.pc, s2.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s2 c_jr, none⟩ : Event) =
          ⟨calleeBase + 0x22#64, sp, [], none⟩ := by rw [hs2_pc, hs2_reg, hs.sp]; rfl
      dsimp only [calleeWideLoopEvents]
      rw [← hev0', ← hev1', ← hev2']
      exact GenericSailWalk.step (i := c_bltu) rfl hm1 hs1_zero hag1
        (GenericSailWalk.step (i := c_beqz) rfl hm2 hs2_zero hag2
          (GenericSailWalk.last (i := c_jr) rfl hm3 hs3_zero (hs3_zero ▸ hag3)))
  | succ rem ih =>
    intro written ms s hsum hwmod hpc ha2 hbd hag hs
    have hfitrem : 8 * (rem + 1) < 2 ^ 64 := by omega
    have hge8 : ¬((s.reg 11#5).toNat < (s.reg 12#5).toNat) := by
      rw [hs.a1, ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfitrem]
      change ¬(8 * (rem + 1) < 8)
      omega
    obtain ⟨m1, hm1, hbd1, hag1⟩ := cstep_bltu ms s calleeBase hag hbd hs.placed himgRead hpc
    obtain ⟨s1, hs1_zero⟩ : ∃ s1, s1 = Lantern.RISCV64.lantern_zero.cpuStep s c_bltu := ⟨_, rfl⟩
    have hs1_def : s1 = cpuStep s c_bltu := hs1_zero
    have hs1_pc : s1.pc = calleeBase + 0x0c#64 := by
      rw [hs1_zero, cpuStep_c_bltu]; simp [hge8, cpuAdvance, hpc, BitVec.add_assoc]
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun _ => by rw [hs1_zero, cpuStep_c_bltu]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1_zero, cpuStep_c_bltu]
    have hpl1 : Lantern.RISCV64.lantern_zero.Loaded calleeBase s1 :=
      callee_loaded_of_mem_eq hs.placed hs1_mem
    have hwin_w : RAMWindow (s1.reg 10#5) 8 := by
      rw [hs1_reg, hs.a0]
      exact ramWindow_of_sub hwin_all hfit (by omega) (by omega)
    have hal_w : (s1.reg 10#5).toNat % 8 = 0 := by
      rw [hs1_reg, hs.a0]
      have hfw : dst + written < 2 ^ 64 := by unfold Fits at hfit; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfw]; omega
    rw [← hs1_zero] at hag1
    obtain ⟨m2, hm2, hbd2, hag2⟩ := cstep_sd m1 s1 calleeBase hag1 hbd1 hpl1 himgRead hs1_pc hwin_w hal_w
    obtain ⟨s2, hs2_zero⟩ : ∃ s2, s2 = Lantern.RISCV64.lantern_zero.cpuStep s1 c_sd := ⟨_, rfl⟩
    have hs2_def : s2 = cpuStep s1 c_sd := hs2_zero
    have hs2_pc : s2.pc = calleeBase + 0x10#64 := by
      rw [hs2_zero, cpuStep_c_sd]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
    have hs2_reg : ∀ r, s2.reg r = s.reg r := fun r => by rw [hs2_zero, cpuStep_c_sd]; exact hs1_reg r
    have hfit8 : (addr (dst + written)).toNat + 8 ≤ 2 ^ 64 := by
      have hf : dst + written + 8 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
      have hfw : dst + written < 2 ^ 64 := by omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfw]; omega
    have hpl2 : Lantern.RISCV64.lantern_zero.Loaded calleeBase s2 := by
      refine ⟨hs.placed.1, hs.placed.2.1, fun i hi => ?_⟩
      have hmem2 : s2.mem (calleeBase + BitVec.ofNat 64 i) =
          store64Mem s1.mem (s1.reg 10#5) 0#64 (calleeBase + BitVec.ofNat 64 i) := by
        rw [hs2_zero, cpuStep_c_sd]
      rw [hmem2, hs1_reg, hs.a0, store64Mem_outside s1.mem (addr (dst + written)) 0#64 hfit8]
      · exact hpl1.2.2 i hi
      · intro hw8
        have hw_all : Within dst (8 * qTotal) (calleeBase + BitVec.ofNat 64 i) := by
          unfold Within at hw8 ⊢
          have hfw : dst + written < 2 ^ 64 := by unfold Fits at hfit; omega
          simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfw] at hw8
          omega
        apply hCalleeDisj _ hw_all
        have hi36 : i < 36 := by
          have hsz : Lantern.Models.RISCV64.lantern_zero.bytes0.size = 36 := calleeBytes_size
          omega
        unfold Within
        have hno := hs.placed.1.noWrap
        have hnat : (calleeBase + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
    rw [← hs2_zero] at hag2
    obtain ⟨m3, hm3, hbd3, hag3⟩ := cstep_add8 m2 s2 calleeBase hag2 hbd2 hpl2 himgRead hs2_pc
    obtain ⟨s3, hs3_zero⟩ : ∃ s3, s3 = Lantern.RISCV64.lantern_zero.cpuStep s2 c_add8 := ⟨_, rfl⟩
    have hs3_def : s3 = cpuStep s2 c_add8 := hs3_zero
    have hs3_pc : s3.pc = calleeBase + 0x12#64 := by
      rw [hs3_zero, cpuStep_c_add8, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
    have hs3_a0 : s3.reg 10#5 = addr (dst + (written + 8)) := by
      rw [hs3_zero, cpuStep_c_add8, cpuPut_reg_self _ (by decide), hs2_reg, hs.a0]
      simp only [addr, Lantern.Reference.addr]
      simpa [Nat.add_assoc] using (BitVec.ofNat_add (n := 64) (dst + written) 8).symm
    have hs3_reg_ne : ∀ r, r ≠ 10#5 → s3.reg r = s.reg r := fun r hr => by
      rw [hs3_zero, cpuStep_c_add8, cpuPut_reg_ne _ hr, cpuAdvance_reg]; exact hs2_reg r
    have hs3_mem : s3.mem = s2.mem := by rw [hs3_zero, cpuStep_c_add8]; rfl
    have hpl3 : Lantern.RISCV64.lantern_zero.Loaded calleeBase s3 :=
      callee_loaded_of_mem_eq hpl2 hs3_mem
    rw [← hs3_zero] at hag3
    obtain ⟨m4, hm4, hbd4, hag4⟩ := cstep_sub8 m3 s3 calleeBase hag3 hbd3 hpl3 himgRead hs3_pc
    obtain ⟨s4, hs4_zero⟩ : ∃ s4, s4 = Lantern.RISCV64.lantern_zero.cpuStep s3 c_sub8 := ⟨_, rfl⟩
    have hs4_def : s4 = cpuStep s3 c_sub8 := hs4_zero
    have hs4_pc : s4.pc = calleeBase + 0x14#64 := by
      rw [hs4_zero, cpuStep_c_sub8, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
    have hs4_a1 : s4.reg 11#5 = BitVec.ofNat 64 (8 * rem) := by
      rw [hs4_zero, cpuStep_c_sub8, cpuPut_reg_self _ (by decide),
        hs3_reg_ne 11#5 (by decide), hs.a1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      have h1 : (BitVec.ofNat 64 (8 * (rem + 1))).toNat = 8 * (rem + 1) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfitrem]
      have h2 : (0xfffffffffffffff8#64 : Addr).toNat = 2 ^ 64 - 8 := by decide
      have h3 : (BitVec.ofNat 64 (8 * rem)).toNat = 8 * rem := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, h3, show 8 * (rem + 1) + (2 ^ 64 - 8) = 2 ^ 64 + 8 * rem by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hs4_reg_ne : ∀ r, r ≠ 11#5 → s4.reg r = s3.reg r := fun r hr => by
      rw [hs4_zero, cpuStep_c_sub8, cpuPut_reg_ne _ hr, cpuAdvance_reg]
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_zero, cpuStep_c_sub8]; rfl
    have hpl4 : Lantern.RISCV64.lantern_zero.Loaded calleeBase s4 :=
      callee_loaded_of_mem_eq hpl3 hs4_mem
    rw [← hs4_zero] at hag4
    obtain ⟨m5, hm5, hbd5, hag5⟩ := cstep_jw m4 s4 calleeBase hag4 hbd4 hpl4 himgRead hs4_pc
    obtain ⟨s5, hs5_zero⟩ : ∃ s5, s5 = Lantern.RISCV64.lantern_zero.cpuStep s4 c_j_w := ⟨_, rfl⟩
    have hs5_def : s5 = cpuStep s4 c_j_w := hs5_zero
    have hs5_pc : s5.pc = calleeBase + 0x08#64 := by
      rw [hs5_zero, cpuStep_c_jw]; dsimp only
      rw [hs4_pc, BitVec.add_assoc, show (20#64 + 0xfffffffffffffff4#64 : Addr) = 8#64 from by decide]
    have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun _ => by rw [hs5_zero, cpuStep_c_jw]; dsimp only [CPU.reg]
    have hs5_a2 : s5.reg 12#5 = 8#64 := by
      rw [hs5_reg, hs4_reg_ne 12#5 (by decide), hs3_reg_ne 12#5 (by decide), ha2]
    have hinv5 : CalleeLoopInv calleeBase sp dst qTotal (written + 8) rem s5 :=
      { placed := callee_loaded_of_mem_eq hpl4 (by rw [hs5_zero, cpuStep_c_jw])
        a0 := by rw [hs5_reg, hs4_reg_ne 10#5 (by decide), hs3_a0]
        a1 := by rw [hs5_reg]; exact hs4_a1
        ra := by rw [hs5_reg, hs4_reg_ne 1#5 (by decide), hs3_reg_ne 1#5 (by decide)]; exact hs.ra
        sp := by rw [hs5_reg, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp] }
    rw [← hs5_zero] at hag5
    obtain ⟨fSail, fCpu, hwalk, hwalkC⟩ :=
      ih (written + 8) m5 s5 (by omega) (by omega) hs5_pc hs5_a2 hbd5 hag5 hinv5
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s c_bltu, none⟩ : Event) =
        ⟨calleeBase + 0x08#64, sp, [], none⟩ := by rw [hpc, hs.sp]; rfl
    have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 c_sd, none⟩ : Event) =
        ⟨calleeBase + 0x0c#64, sp, [⟨true, addr (dst + written), 8⟩], none⟩ := by
      rw [hs1_pc, hs1_reg, hs.sp]; simp [dataAccessesAt, Lantern.RISCV64.lantern_zero.dataAccessesAt, c_sd, hs1_reg, hs.a0]
    have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 c_add8, none⟩ : Event) =
        ⟨calleeBase + 0x10#64, sp, [], none⟩ := by rw [hs2_pc, hs2_reg, hs.sp]; rfl
    have hev3 : (⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 c_sub8, none⟩ : Event) =
        ⟨calleeBase + 0x12#64, sp, [], none⟩ := by rw [hs3_pc, hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    have hev4 : (⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 c_j_w, none⟩ : Event) =
        ⟨calleeBase + 0x14#64, sp, [], none⟩ := by
      rw [hs4_pc, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    have hev0' : (⟨s.pc, s.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s c_bltu, none⟩ : Event) =
        ⟨calleeBase + 0x08#64, sp, [], none⟩ := by rw [hpc, hs.sp]; rfl
    have hev1' : (⟨s1.pc, s1.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s1 c_sd, none⟩ : Event) =
        ⟨calleeBase + 0x0c#64, sp, [⟨true, addr (dst + written), 8⟩], none⟩ := by
      rw [hs1_pc, hs1_reg, hs.sp]; simp [Lantern.RISCV64.lantern_zero.dataAccessesAt, c_sd, hs1_reg, hs.a0]
    have hev2' : (⟨s2.pc, s2.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s2 c_add8, none⟩ : Event) =
        ⟨calleeBase + 0x10#64, sp, [], none⟩ := by rw [hs2_pc, hs2_reg, hs.sp]; rfl
    have hev3' : (⟨s3.pc, s3.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s3 c_sub8, none⟩ : Event) =
        ⟨calleeBase + 0x12#64, sp, [], none⟩ := by rw [hs3_pc, hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    have hev4' : (⟨s4.pc, s4.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s4 c_j_w, none⟩ : Event) =
        ⟨calleeBase + 0x14#64, sp, [], none⟩ := by
      rw [hs4_pc, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    refine ⟨fSail, fCpu, ?_, ?_⟩
    · dsimp only [calleeWideLoopEvents]
      rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4]
      exact GenericSailWalk.step (i := c_bltu) rfl hm1 hs1_def hag1
        (GenericSailWalk.step (i := c_sd) rfl hm2 hs2_def hag2
          (GenericSailWalk.step (i := c_add8) rfl hm3 hs3_def hag3
            (GenericSailWalk.step (i := c_sub8) rfl hm4 hs4_def hag4
              (GenericSailWalk.step (i := c_j_w) rfl hm5 hs5_def hag5 hwalk))))
    · dsimp only [calleeWideLoopEvents]
      rw [← hev0', ← hev1', ← hev2', ← hev3', ← hev4']
      exact GenericSailWalk.step (i := c_bltu) rfl hm1 hs1_zero hag1
        (GenericSailWalk.step (i := c_sd) rfl hm2 hs2_zero hag2
          (GenericSailWalk.step (i := c_add8) rfl hm3 hs3_zero hag3
            (GenericSailWalk.step (i := c_sub8) rfl hm4 hs4_zero hag4
              (GenericSailWalk.step (i := c_j_w) rfl hm5 hs5_zero hag5 hwalkC))))

private theorem callee_wide_entry
    (canRead : Addr → Nat → Bool) (calleeBase sp : Addr) (dst qTotal : Nat)
    (ms : SailMachine) (s : CPU)
    (himgRead : ∀ p, Within calleeBase.toNat 36 p → canRead p 1 = true)
    (hwin_all : ∀ p, Within dst (8 * qTotal) p → RAMWindow p 1)
    (hfit : Fits dst (8 * qTotal))
    (hd_lt : dst < 2 ^ 64)
    (h8q_lt : 8 * qTotal < 2 ^ 64)
    (hdmod : dst % 8 = 0)
    (hCalleeDisj : ∀ p, Within dst (8 * qTotal) p → ¬Within calleeBase.toNat 36 p)
    (hplaced : Lantern.RISCV64.lantern_zero.Loaded calleeBase s)
    (hbd : ScalarBoard ms) (hag : StateAgrees canRead ms s)
    (hpc : s.pc = calleeBase)
    (ha0 : s.reg 10#5 = addr dst) (ha1 : s.reg 11#5 = BitVec.ofNat 64 (8 * qTotal))
    (hsp : s.reg 2#5 = sp) (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ fSail fCpu,
      SailWalk canRead ms s fSail fCpu (calleeWideEvents calleeBase sp dst qTotal) ∧
      Lantern.RISCV64.lantern_zero.SailWalk canRead ms s fSail fCpu
        (calleeWideEvents calleeBase sp dst qTotal) := by
  obtain ⟨m1, hm1, hbd1, hag1⟩ := cstep_andi ms s calleeBase hag hbd hplaced himgRead (by simpa using hpc)
  obtain ⟨s1, hs1_zero⟩ : ∃ s1, s1 = Lantern.RISCV64.lantern_zero.cpuStep s c_andi := ⟨_, rfl⟩
  have hs1_def : s1 = cpuStep s c_andi := hs1_zero
  have hs1_pc : s1.pc = calleeBase + 0x04#64 := by
    rw [hs1_zero, cpuStep_c_andi, cpuPut_pc, cpuAdvance_pc, hpc]
  have hs1_a2 : s1.reg 12#5 = 0#64 := by
    rw [hs1_zero, cpuStep_c_andi, cpuPut_reg_self _ (by decide), ha0]
    apply BitVec.eq_of_toNat_eq
    have hand7 : dst &&& 7 = dst % 8 := by
      rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64), hand7, hdmod]
    rfl
  have hs1_reg_ne : ∀ r, r ≠ 12#5 → s1.reg r = s.reg r := fun r hr => by
    rw [hs1_zero, cpuStep_c_andi, cpuPut_reg_ne _ hr, cpuAdvance_reg]
  have hpl1 : Lantern.RISCV64.lantern_zero.Loaded calleeBase s1 :=
    callee_loaded_of_mem_eq hplaced (by rw [hs1_zero, cpuStep_c_andi]; rfl)
  rw [← hs1_zero] at hag1
  obtain ⟨m2, hm2, hbd2, hag2⟩ := cstep_bnez m1 s1 calleeBase hag1 hbd1 hpl1 himgRead hs1_pc
  obtain ⟨s2, hs2_zero⟩ : ∃ s2, s2 = Lantern.RISCV64.lantern_zero.cpuStep s1 c_bnez := ⟨_, rfl⟩
  have hs2_def : s2 = cpuStep s1 c_bnez := hs2_zero
  have hs2_pc : s2.pc = calleeBase + 0x06#64 := by
    rw [hs2_zero, cpuStep_c_bnez]; simp [hs1_a2, cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_reg : ∀ r, s2.reg r = s1.reg r := fun _ => by rw [hs2_zero, cpuStep_c_bnez]; rfl
  have hpl2 : Lantern.RISCV64.lantern_zero.Loaded calleeBase s2 :=
    callee_loaded_of_mem_eq hpl1 (by rw [hs2_zero, cpuStep_c_bnez])
  rw [← hs2_zero] at hag2
  obtain ⟨m3, hm3, hbd3, hag3⟩ := cstep_li8 m2 s2 calleeBase hag2 hbd2 hpl2 himgRead hs2_pc
  obtain ⟨s3, hs3_zero⟩ : ∃ s3, s3 = Lantern.RISCV64.lantern_zero.cpuStep s2 c_li8 := ⟨_, rfl⟩
  have hs3_def : s3 = cpuStep s2 c_li8 := hs3_zero
  have hs3_pc : s3.pc = calleeBase + 0x08#64 := by
    rw [hs3_zero, cpuStep_c_li8, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_a2 : s3.reg 12#5 = 8#64 := by
    rw [hs3_zero, cpuStep_c_li8, cpuPut_reg_self _ (by decide)]
  have hs3_reg_ne : ∀ r, r ≠ 12#5 → s3.reg r = s.reg r := fun r hr => by
    rw [hs3_zero, cpuStep_c_li8, cpuPut_reg_ne _ hr, cpuAdvance_reg, hs2_reg, hs1_reg_ne r hr]
  rw [← hs3_zero] at hag3
  have hinv3 : CalleeLoopInv calleeBase sp dst qTotal 0 qTotal s3 :=
    { placed := callee_loaded_of_mem_eq hpl2 (by rw [hs3_zero, cpuStep_c_li8]; rfl)
      a0 := by rw [hs3_reg_ne 10#5 (by decide), ha0, Nat.add_zero]
      a1 := by rw [hs3_reg_ne 11#5 (by decide), ha1]
      ra := by rw [hs3_reg_ne 1#5 (by decide)]; exact hra
      sp := by rw [hs3_reg_ne 2#5 (by decide), hsp] }
  obtain ⟨fSail, fCpu, hwalk, hwalkC⟩ :=
    callee_wide_loop canRead calleeBase sp dst qTotal himgRead hwin_all hfit h8q_lt hdmod hCalleeDisj
      qTotal 0 m3 s3 (Nat.zero_add _) rfl hs3_pc hs3_a2 hbd3 hag3 hinv3
  have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s c_andi, none⟩ : Event) =
      ⟨calleeBase + 0x00#64, sp, [], none⟩ := by rw [hpc, BitVec.add_zero, hsp]; rfl
  have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 c_bnez, none⟩ : Event) =
      ⟨calleeBase + 0x04#64, sp, [], none⟩ := by rw [hs1_pc, hs1_reg_ne 2#5 (by decide), hsp]; rfl
  have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 c_li8, none⟩ : Event) =
      ⟨calleeBase + 0x06#64, sp, [], none⟩ := by rw [hs2_pc, hs2_reg, hs1_reg_ne 2#5 (by decide), hsp]; rfl
  have hev0' : (⟨s.pc, s.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s c_andi, none⟩ : Event) =
      ⟨calleeBase + 0x00#64, sp, [], none⟩ := by rw [hpc, BitVec.add_zero, hsp]; rfl
  have hev1' : (⟨s1.pc, s1.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s1 c_bnez, none⟩ : Event) =
      ⟨calleeBase + 0x04#64, sp, [], none⟩ := by rw [hs1_pc, hs1_reg_ne 2#5 (by decide), hsp]; rfl
  have hev2' : (⟨s2.pc, s2.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s2 c_li8, none⟩ : Event) =
      ⟨calleeBase + 0x06#64, sp, [], none⟩ := by rw [hs2_pc, hs2_reg, hs1_reg_ne 2#5 (by decide), hsp]; rfl
  refine ⟨fSail, fCpu, ?_, ?_⟩
  · dsimp only [calleeWideEvents]
    rw [← hev0, ← hev1, ← hev2]
    exact GenericSailWalk.step (i := c_andi) rfl hm1 hs1_def hag1
      (GenericSailWalk.step (i := c_bnez) rfl hm2 hs2_def hag2
        (GenericSailWalk.step (i := c_li8) rfl hm3 hs3_def hag3 hwalk))
  · dsimp only [calleeWideEvents]
    rw [← hev0', ← hev1', ← hev2']
    exact GenericSailWalk.step (i := c_andi) rfl hm1 hs1_zero hag1
      (GenericSailWalk.step (i := c_bnez) rfl hm2 hs2_zero hag2
        (GenericSailWalk.step (i := c_li8) rfl hm3 hs3_zero hag3 hwalkC))

/-! ## Full Function Execution & Composition with `Lantern.RISCV64.lantern_zero.equal` -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (calleeBase : Addr) (fSail : SailMachine) (fCpu : CPU),
      SailWalk e.canRead e.sail e.cpu fSail fCpu
        (prefixEvents e.base (e.cpu.reg 2#5) a.list ++
          calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      listOffset fCpu.mem a.list = 24 ∧
      listCount fCpu.mem a.list = a.n ∧
      Lantern.Reference.Zero.ZeroBytes fCpu.mem (a.list + 24) (8 * a.n) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → fCpu.mem p = m p) := by
  rcases hfix with ⟨hText, hEntOff, hBoardEq, hViewEq, hImgReadEq, hCanReadRAM, hExecEq,
    calleeBase, hi20, lo12, _hReloc, _hCalleeName, hRelocTarget, hPlacedEq, hCalleeLoaded, hCalleeProps⟩
  have hboard : ScalarBoard e.sail := by rw [← hBoardEq]; exact hadm.board
  have hagree : StateAgrees e.canRead e.sail e.cpu := by rw [← hViewEq]; exact hadm.view
  have hplaced : RAMWindow e.base 18 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 18, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := by
    have hp := hadm.placed
    rw [hPlacedEq, bytes0_size] at hp
    exact hp
  have himgRead : ∀ p, Within e.base.toNat 18 p → e.canRead p 1 = true := by
    have hir := hadm.imageRead
    rw [hImgReadEq] at hir
    intro p hp; apply hir; unfold image; rw [hText, bytes0_size]; exact hp
  have hpc0 : e.cpu.pc = e.base + 0#64 := by
    have hp := hadm.pc; rw [hEntOff] at hp; simpa using hp
  have ha0 : e.cpu.reg 10#5 = addr a.list := by
    simpa [argsList, ZeroDeltas.argsList] using hadm.argRegs 0 (by simp [argsList, ZeroDeltas.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.n := by
    simpa [argsList, ZeroDeltas.argsList] using hadm.argRegs 1 (by simp [argsList, ZeroDeltas.argsList])
  have hfitList : Fits a.list (24 + 8 * a.n) := hent.2.2
  have hlt24 : a.list + 24 < 2 ^ 64 := hent.2.1
  have hmodList : a.list % 8 = 0 := hent.1
  have hwin_w : ∀ p, spec.writable m a p → RAMWindow p 1 := fun p hp =>
    hCanReadRAM p (hadm.writePerm p hp).1
  have hwin_w' : ∀ p, Within (a.list + 8) (16 + 8 * a.n) p → RAMWindow p 1 := hwin_w
  have hfit_w : Fits (a.list + 8) (16 + 8 * a.n) := by unfold Fits at hfitList ⊢; omega
  have hwin8 : RAMWindow (e.cpu.reg 10#5 + 8#64) 8 := by
    rw [ha0, addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)]
    have h := ramWindow_of_sub hwin_w' hfit_w (off := 0) (k := 8) (by omega) (by omega)
    simpa using h
  have hal8 : (e.cpu.reg 10#5 + 8#64).toNat % 8 = 0 := by
    rw [ha0, addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)]
    have hf : a.list + 8 < 2 ^ 64 := by unfold Fits at hfitList; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega
  have hwin16 : RAMWindow (e.cpu.reg 10#5 + 16#64) 8 := by
    rw [ha0, addr_add_nat a.list 16 (by unfold Fits at hfitList; omega),
      show a.list + 16 = (a.list + 8) + 8 by omega]
    exact ramWindow_of_sub hwin_w' hfit_w (by omega) (by omega)
  have hal16 : (e.cpu.reg 10#5 + 16#64).toNat % 8 = 0 := by
    rw [ha0, addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)]
    have hf : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega
  -- Step 0: c.li a2, 24
  obtain ⟨m1, hm1, hbd1, hag1⟩ :=
    step_0 e.sail e.cpu e.base hi20 lo12 hboard hagree hplaced.1 hplaced.2.1 himgRead hplaced.2.2 hpc0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + 2#64 := by
    rw [hs1_def, cpuStep_i0, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hs1_a2 : s1.reg 12#5 = 24#64 := by
    rw [hs1_def, cpuStep_i0, cpuPut_reg_self _ (by decide)]
  have hs1_reg_ne : ∀ r, r ≠ 12#5 → s1.reg r = e.cpu.reg r := fun r hr => by
    rw [hs1_def, cpuStep_i0, cpuPut_reg_ne _ hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuStep_i0]; rfl
  -- Step 1: c.sd a2, 8(a0)
  rw [← hs1_def] at hag1
  obtain ⟨m2, hm2, hbd2, hag2⟩ :=
    step_1 m1 s1 e.base hi20 lo12 hbd1 hag1 hplaced.1 hplaced.2.1 himgRead
      (fun i hi => by rw [hs1_mem]; exact hplaced.2.2 i hi) hs1_pc
      (by rwa [hs1_reg_ne 10#5 (by decide)]) (by rwa [hs1_reg_ne 10#5 (by decide)])
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 i1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = e.base + 4#64 := by
    rw [hs2_def, cpuStep_i1]; dsimp only; rw [cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_reg : ∀ r, s2.reg r = s1.reg r := fun _ => by rw [hs2_def, cpuStep_i1]; rfl
  have hfit8 : (addr a.list + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)]
    have hf : a.list + 8 < 2 ^ 64 := by unfold Fits at hfitList; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; unfold Fits at hfitList; omega
  have hnot_img8 : ∀ i < 18, ¬Within (addr a.list + 8#64).toNat 8 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    have hp_w : spec.writable m a (e.base + BitVec.ofNat 64 i) := by
      rw [addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)] at hw
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within at hw ⊢
      have hf : a.list + 8 < 2 ^ 64 := by unfold Fits at hfitList; omega
      have hno := hplaced.1.noWrap
      have hbi : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at hw
      rw [hbi] at hw ⊢; omega
    apply hadm.dataApart _ hp_w
    unfold image Within; rw [hText, bytes0_size]
    have hno := hplaced.1.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs2_code : ∀ i < 18, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := fun i hi => by
    have hmem2 : s2.mem (e.base + BitVec.ofNat 64 i) =
        store64Mem s1.mem (s1.reg 10#5 + 8#64) (s1.reg 12#5) (e.base + BitVec.ofNat 64 i) := by
      rw [hs2_def]; rfl
    rw [hmem2, hs1_reg_ne 10#5 (by decide), ha0,
      store64Mem_outside s1.mem (addr a.list + 8#64) (s1.reg 12#5) hfit8 _ (hnot_img8 i hi), hs1_mem]
    exact hplaced.2.2 i hi
  -- Step 2: c.sd a1, 16(a0)
  rw [← hs2_def] at hag2
  obtain ⟨m3, hm3, hbd3, hag3⟩ :=
    step_2 m2 s2 e.base hi20 lo12 hbd2 hag2 hplaced.1 hplaced.2.1 himgRead hs2_code hs2_pc
      (by rwa [hs2_reg, hs1_reg_ne 10#5 (by decide)]) (by rwa [hs2_reg, hs1_reg_ne 10#5 (by decide)])
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 i2 := ⟨_, rfl⟩
  have hs3_pc : s3.pc = e.base + 6#64 := by
    rw [hs3_def, cpuStep_i2]; dsimp only; rw [cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_reg : ∀ r, s3.reg r = s1.reg r := fun r => by rw [hs3_def, cpuStep_i2]; exact hs2_reg r
  have hfit16 : (addr a.list + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)]
    have hf : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; unfold Fits at hfitList; omega
  have hnot_img16 : ∀ i < 18, ¬Within (addr a.list + 16#64).toNat 8 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    have hp_w : spec.writable m a (e.base + BitVec.ofNat 64 i) := by
      rw [addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)] at hw
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within at hw ⊢
      have hf : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
      have hno := hplaced.1.noWrap
      have hbi : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at hw
      rw [hbi] at hw ⊢; omega
    apply hadm.dataApart _ hp_w
    unfold image Within; rw [hText, bytes0_size]
    have hno := hplaced.1.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs3_code : ∀ i < 18, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := fun i hi => by
    have hmem3 : s3.mem (e.base + BitVec.ofNat 64 i) =
        store64Mem s2.mem (s2.reg 10#5 + 16#64) (s2.reg 11#5) (e.base + BitVec.ofNat 64 i) := by
      rw [hs3_def]; rfl
    rw [hmem3, hs2_reg, hs1_reg_ne 10#5 (by decide), ha0,
      store64Mem_outside s2.mem (addr a.list + 16#64) (s2.reg 11#5) hfit16 _ (hnot_img16 i hi)]
    exact hs2_code i hi
  -- Step 3: c.addi a0, 24
  rw [← hs3_def] at hag3
  obtain ⟨m4, hm4, hbd4, hag4⟩ :=
    step_3 m3 s3 e.base hi20 lo12 hbd3 hag3 hplaced.1 hplaced.2.1 himgRead hs3_code hs3_pc
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 i3 := ⟨_, rfl⟩
  have hs4_pc : s4.pc = e.base + 8#64 := by
    rw [hs4_def, cpuStep_i3, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_a0 : s4.reg 10#5 = addr (a.list + 24) := by
    rw [hs4_def, cpuStep_i3, cpuPut_reg_self _ (by decide), hs3_reg,
      hs1_reg_ne 10#5 (by decide), ha0]
    exact addr_add_nat a.list 24 hlt24
  have hs4_reg_ne : ∀ r, r ≠ 10#5 → s4.reg r = s3.reg r := fun r hr => by
    rw [hs4_def, cpuStep_i3, cpuPut_reg_ne _ hr, cpuAdvance_reg]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_def, cpuStep_i3]; rfl
  have hs4_code : ∀ i < 18, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := fun i hi => by
    rw [hs4_mem]; exact hs3_code i hi
  -- Step 4: c.slli a1, 3
  rw [← hs4_def] at hag4
  obtain ⟨m5, hm5, hbd5, hag5⟩ :=
    step_4 m4 s4 e.base hi20 lo12 hbd4 hag4 hplaced.1 hplaced.2.1 himgRead hs4_code hs4_pc
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 i4 := ⟨_, rfl⟩
  have hs5_pc : s5.pc = e.base + 10#64 := by
    rw [hs5_def, cpuStep_i4, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
  have hs5_a1 : s5.reg 11#5 = addr (8 * a.n) := by
    rw [hs5_def, cpuStep_i4, cpuPut_reg_self _ (by decide),
      hs4_reg_ne 11#5 (by decide), hs3_reg, hs1_reg_ne 11#5 (by decide), ha1]
    apply BitVec.eq_of_toNat_eq
    have hn8 : 8 * a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
    simp only [addr, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn8]
    rw [Nat.mod_eq_of_lt (by omega : a.n < 2 ^ 64), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hs5_reg_ne : ∀ r, r ≠ 11#5 → s5.reg r = s4.reg r := fun r hr => by
    rw [hs5_def, cpuStep_i4, cpuPut_reg_ne _ hr, cpuAdvance_reg]
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_def, cpuStep_i4]; exact hs4_mem
  have hs5_code : ∀ i < 18, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := fun i hi => by
    rw [hs5_mem]; exact hs3_code i hi
  -- Step 5: auipc t1, hi20
  rw [← hs5_def] at hag5
  obtain ⟨m6, hm6, hbd6, hag6⟩ :=
    step_5 m5 s5 e.base hi20 lo12 hbd5 hag5 hplaced.1 hplaced.2.1 himgRead hs5_code hs5_pc
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 (i5 hi20) := ⟨_, rfl⟩
  have hs6_pc : s6.pc = e.base + 14#64 := by
    rw [hs6_def, cpuStep_i5, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
  have hs6_t1 : s6.reg 6#5 = e.base + 10#64 + (hi20.signExtend 64 <<< 12) := by
    rw [hs6_def, cpuStep_i5, cpuPut_reg_self _ (by decide), hs5_pc, signExtend_auipc_shift]
  have hs6_reg_ne : ∀ r, r ≠ 6#5 → s6.reg r = s5.reg r := fun r hr => by
    rw [hs6_def, cpuStep_i5, cpuPut_reg_ne _ hr, cpuAdvance_reg]
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_def, cpuStep_i5]; exact hs5_mem
  have hs6_code : ∀ i < 18, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi20 lo12 i := fun i hi => by
    rw [hs6_mem]; exact hs3_code i hi
  -- Step 6: jalr x0, lo12(t1)
  have hT6 : s6.reg 6#5 + lo12.signExtend 64 = calleeBase := by
    rw [hs6_t1, hRelocTarget]
  have hT6Mod : (s6.reg 6#5 + lo12.signExtend 64).toNat % 2 = 0 := by
    rw [hT6]; have := hCalleeLoaded.2.1; omega
  rw [← hs6_def] at hag6
  obtain ⟨m7, hm7, hbd7, hag7⟩ :=
    step_6 m6 s6 e.base hi20 lo12 hbd6 hag6 hplaced.1 hplaced.2.1 himgRead hs6_code hs6_pc hT6Mod
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 (i6 lo12) := ⟨_, rfl⟩
  have hs7_pc : s7.pc = calleeBase := by
    rw [hs7_def, cpuStep_i6]; dsimp only
    rw [sail_update_even _ hT6Mod, hT6]
  have hs7_reg : ∀ r, s7.reg r = s6.reg r := fun _ => by rw [hs7_def, cpuStep_i6]; rfl
  have hs7_mem : s7.mem = s3.mem := by rw [hs7_def, cpuStep_i6]; exact hs6_mem
  rw [← hs7_def] at hag7
  have hs7_a0 : s7.reg 10#5 = addr (a.list + 24) := by
    rw [hs7_reg, hs6_reg_ne 10#5 (by decide), hs5_reg_ne 10#5 (by decide), hs4_a0]
  have hs7_a1 : s7.reg 11#5 = addr (8 * a.n) := by
    rw [hs7_reg, hs6_reg_ne 11#5 (by decide), hs5_a1]
  have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs7_reg, hs6_reg_ne 2#5 (by decide), hs5_reg_ne 2#5 (by decide),
      hs4_reg_ne 2#5 (by decide), hs3_reg, hs1_reg_ne 2#5 (by decide)]
  have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_reg, hs6_reg_ne 1#5 (by decide), hs5_reg_ne 1#5 (by decide),
      hs4_reg_ne 1#5 (by decide), hs3_reg, hs1_reg_ne 1#5 (by decide)]
  have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne : BitVec.ofNat 5 r ≠ 6#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
        BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 := by
      revert r hr; decide
    have hr6 := hne.1; have hr10 := hne.2.1; have hr11 := hne.2.2.1; have hr12 := hne.2.2.2
    rw [hs7_reg, hs6_reg_ne _ hr6, hs5_reg_ne _ hr11, hs4_reg_ne _ hr10, hs3_reg, hs1_reg_ne _ hr12]
  -- Disjointness of writes from callee image & stack
  have hCalleeWritableDisj : ∀ p, Within (a.list + 8) (16 + 8 * a.n) p → ¬Within calleeBase.toNat 36 p := by
    intro p hw hc
    have hc_nw : ¬e.canWrite p 1 = true := (hCalleeProps p (by simpa [calleeBytes_size] using hc)).2.2.2
    exact hc_nw (hadm.writePerm p hw).2
  have hs7_callee_loaded : Lantern.RISCV64.lantern_zero.Loaded calleeBase s7 := by
    refine ⟨hCalleeLoaded.1, hCalleeLoaded.2.1, fun i hi => ?_⟩
    have hi36 : i < 36 := by rw [calleeBytes_size] at hi; exact hi
    have hnot_16 : ¬Within (addr a.list + 16#64).toNat 8 (calleeBase + BitVec.ofNat 64 i) := by
      intro hw
      apply hCalleeWritableDisj (calleeBase + BitVec.ofNat 64 i)
      · rw [addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)] at hw
        unfold Within at hw ⊢
        have hf : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at hw
        omega
      · unfold Within
        have hno := hCalleeLoaded.1.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hnot_8 : ¬Within (addr a.list + 8#64).toNat 8 (calleeBase + BitVec.ofNat 64 i) := by
      intro hw
      apply hCalleeWritableDisj (calleeBase + BitVec.ofNat 64 i)
      · rw [addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)] at hw
        unfold Within at hw ⊢
        have hf : a.list + 8 < 2 ^ 64 := by unfold Fits at hfitList; omega
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at hw
        omega
      · unfold Within
        have hno := hCalleeLoaded.1.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hs7_mem]
    have hm3 : s3.mem (calleeBase + BitVec.ofNat 64 i) =
        store64Mem s2.mem (s2.reg 10#5 + 16#64) (s2.reg 11#5) (calleeBase + BitVec.ofNat 64 i) := by
      rw [hs3_def]; rfl
    have hm2 : s2.mem (calleeBase + BitVec.ofNat 64 i) =
        store64Mem s1.mem (s1.reg 10#5 + 8#64) (s1.reg 12#5) (calleeBase + BitVec.ofNat 64 i) := by
      rw [hs2_def]; rfl
    rw [hm3, hs2_reg, hs1_reg_ne 10#5 (by decide), ha0,
      store64Mem_outside s2.mem (addr a.list + 16#64) _ hfit16 _ hnot_16,
      hm2, hs1_reg_ne 10#5 (by decide), ha0,
      store64Mem_outside s1.mem (addr a.list + 8#64) _ hfit8 _ hnot_8, hs1_mem]
    exact hCalleeLoaded.2.2 i hi
  -- Compose with `Lantern.RISCV64.lantern_zero.equal`
  let cArgs : Lantern.Reference.Zero.Args := ⟨a.list + 24, 8 * a.n⟩
  let eC : Env :=
    { sail := m7
      cpu := s7
      base := calleeBase
      textBytes := Lantern.Models.RISCV64.lantern_zero.bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := e.calleeName
      view := StateAgrees e.canRead m7 s7
      board := Lantern.RISCV64.lantern_zero.Board calleeBase m7
      placed := Lantern.RISCV64.lantern_zero.Loaded calleeBase s7
      imageRead := ∀ p, Within calleeBase.toNat Lantern.Models.RISCV64.lantern_zero.bytes0.size p →
        e.canRead p 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.RISCV64.lantern_zero.SailWalk e.canRead }
  have hcEnt : Lantern.Reference.Zero.spec.entry s7.mem cArgs := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [cArgs]; exact hlt24
    · dsimp only [cArgs]; unfold Fits at hfitList; omega
    · change (a.list + 24) + 8 * a.n ≤ 2 ^ 64; unfold Fits at hfitList; omega
  have hcFix : Lantern.RISCV64.lantern_zero.fixEnv eC :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hCanReadRAM, rfl⟩
  have hcAdm : Admissible (Lantern.Reference.Zero.argsList cArgs)
      (Lantern.Reference.Zero.spec.stackBound .riscv64 s7.mem cArgs)
      (Lantern.Reference.Zero.spec.readable s7.mem cArgs)
      (Lantern.Reference.Zero.spec.writable s7.mem cArgs) eC s7.mem :=
    { board := hbd7
      view := hag7
      placed := hs7_callee_loaded
      imageRead := fun p hp => (hCalleeProps p (by simpa [calleeBytes_size] using hp)).1
      memory := fun _ => rfl
      pc := by dsimp [eC]; rw [hs7_pc]; exact (BitVec.add_zero calleeBase).symm
      argCount := by simp [Lantern.Reference.Zero.argsList]
      argRegs := fun i hi => by
        match i with
        | 0 => simpa [Lantern.Reference.Zero.argsList, cArgs] using hs7_a0
        | 1 => simpa [Lantern.Reference.Zero.argsList, cArgs] using hs7_a1
        | k + 2 => simp [Lantern.Reference.Zero.argsList] at hi; omega
      argFit := fun x hx => by
        simp [Lantern.Reference.Zero.argsList, cArgs] at hx
        unfold Fits at hfitList
        rcases hx with rfl | rfl <;> omega
      spAligned := by change (s7.reg 2#5).toNat % 16 = 0; rw [hs7_sp]; exact hadm.spAligned
      stackBound := rfl
      stackRAM := by
        change 0x80000000 + 0 ≤ (s7.reg 2#5).toNat ∧ (s7.reg 2#5).toNat ≤ 0x100000000
        rw [hs7_sp]; exact hadm.stackRAM
      raEven := by change (s7.reg 1#5).toNat % 2 = 0; rw [hs7_ra]; exact hadm.raEven
      stackApart := fun p hst => by
        change (s7.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s7.reg 2#5).toNat at hst; omega
      dataApart := fun p hwc himg => by
        have hp_w : spec.writable m a p := by
          change Within (a.list + 24) (8 * a.n) p at hwc
          change Within (a.list + 8) (16 + 8 * a.n) p
          unfold Within at hwc ⊢; omega
        exact hCalleeWritableDisj p hp_w (by simpa [image, eC, calleeBytes_size] using himg)
      stackPerm := fun p hst => by
        change (s7.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s7.reg 2#5).toNat at hst; omega
      readPerm := fun _ hr => False.elim hr
      writePerm := fun p hwc => by
        apply hadm.writePerm p
        change Within (a.list + 24) (8 * a.n) p at hwc
        change Within (a.list + 8) (16 + 8 * a.n) p
        unfold Within at hwc ⊢; omega }
  obtain ⟨⟨fC, rC, hExecC⟩, hAllC⟩ :=
    Lantern.RISCV64.lantern_zero.equal eC s7.mem cArgs hcEnt ⟨hcFix, hcAdm⟩
  obtain ⟨hGC, hRetC⟩ := hAllC fC rC hExecC
  rcases hExecC with ⟨evsC, hWalkC, rfl⟩
  -- Deterministic wide-path walk from (m7, s7)
  have hImgCallee : ∀ p, Within calleeBase.toNat 36 p → e.canRead p 1 = true := fun p hp =>
    (hCalleeProps p (by simpa [calleeBytes_size] using hp)).1
  have hWinCallee : ∀ p, Within (a.list + 24) (8 * a.n) p → RAMWindow p 1 := fun p hp => by
    apply hwin_w p
    change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hp ⊢; omega
  have hFitCallee : Fits (a.list + 24) (8 * a.n) := by unfold Fits at hfitList ⊢; omega
  have h8n_lt : 8 * a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
  have hModCallee : (a.list + 24) % 8 = 0 := by omega
  have hDisjCallee : ∀ p, Within (a.list + 24) (8 * a.n) p → ¬Within calleeBase.toNat 36 p := fun p hp hc => by
    apply hCalleeWritableDisj p _ hc
    change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hp ⊢; omega
  obtain ⟨fSail_w, fCpu_w, hWalk_w, hWalkC_w⟩ :=
    callee_wide_entry e.canRead calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n m7 s7
      hImgCallee hWinCallee hFitCallee hlt24 h8n_lt hModCallee hDisjCallee
      hs7_callee_loaded hbd7 hag7 hs7_pc hs7_a0 hs7_a1 hs7_sp (by rw [hs7_ra]; exact hadm.raEven)
  obtain ⟨hm_eq, hcpu_eq, _hevs_eq⟩ := GenericSailWalk.unique hWalkC hWalkC_w
  have hfC_cpu : fC.cpu = fCpu_w := hcpu_eq
  -- Assemble full SailWalk for `lantern_zero_deltas`
  have hev0 : (⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i0, none⟩ : Event) =
      ⟨e.base + 0#64, e.cpu.reg 2#5, [], none⟩ := by rw [hpc0]; rfl
  have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i1, none⟩ : Event) =
      ⟨e.base + 2#64, e.cpu.reg 2#5, [⟨true, addr a.list + 8#64, 8⟩], none⟩ := by
    rw [hs1_pc, hs1_reg_ne 2#5 (by decide)]
    simp [dataAccessesAt, i1, hs1_reg_ne 10#5 (by decide), ha0]
  have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2, none⟩ : Event) =
      ⟨e.base + 4#64, e.cpu.reg 2#5, [⟨true, addr a.list + 16#64, 8⟩], none⟩ := by
    rw [hs2_pc, hs2_reg, hs1_reg_ne 2#5 (by decide)]
    simp [dataAccessesAt, i2, hs2_reg, hs1_reg_ne 10#5 (by decide), ha0]
  have hev3 : (⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i3, none⟩ : Event) =
      ⟨e.base + 6#64, e.cpu.reg 2#5, [], none⟩ := by
    rw [hs3_pc, hs3_reg, hs1_reg_ne 2#5 (by decide)]; rfl
  have hev4 : (⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i4, none⟩ : Event) =
      ⟨e.base + 8#64, e.cpu.reg 2#5, [], none⟩ := by
    rw [hs4_pc, hs4_reg_ne 2#5 (by decide), hs3_reg, hs1_reg_ne 2#5 (by decide)]; rfl
  have hev5 : (⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (i5 hi20), none⟩ : Event) =
      ⟨e.base + 10#64, e.cpu.reg 2#5, [], none⟩ := by
    rw [hs5_pc, hs5_reg_ne 2#5 (by decide), hs4_reg_ne 2#5 (by decide), hs3_reg, hs1_reg_ne 2#5 (by decide)]; rfl
  have hev6 : (⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 (i6 lo12), none⟩ : Event) =
      ⟨e.base + 14#64, e.cpu.reg 2#5, [], none⟩ := by
    rw [hs6_pc, hs6_reg_ne 2#5 (by decide), hs5_reg_ne 2#5 (by decide), hs4_reg_ne 2#5 (by decide),
      hs3_reg, hs1_reg_ne 2#5 (by decide)]; rfl
  have hwalk_full : SailWalk e.canRead e.sail e.cpu fSail_w fCpu_w
      (prefixEvents e.base (e.cpu.reg 2#5) a.list ++
        calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n) := by
    dsimp only [prefixEvents]
    rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4, ← hev5, ← hev6]
    exact GenericSailWalk.step (i := i0) rfl hm1 hs1_def hag1
      (GenericSailWalk.step (i := i1) rfl hm2 hs2_def hag2
        (GenericSailWalk.step (i := i2) rfl hm3 hs3_def hag3
          (GenericSailWalk.step (i := i3) rfl hm4 hs4_def hag4
            (GenericSailWalk.step (i := i4) rfl hm5 hs5_def hag5
              (GenericSailWalk.step (i := i5 hi20) rfl hm6 hs6_def hag6
                (GenericSailWalk.step (i := i6 lo12) (by simp [instRet, Lantern.RISCV64.lantern_zero.instRet, isRetIns, i6]) hm7 hs7_def hag7 hWalk_w))))))
  -- Post-conditions on fCpu_w
  have hf_pc : fCpu_w.pc = e.cpu.reg 1#5 := by
    rw [← hfC_cpu, hRetC.1, ← hs7_ra]; rfl
  have hf_pres : ∀ r ∈ lp64dPreservedRegs, fCpu_w.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rw [← hfC_cpu, hRetC.2 r hr]
    exact hs7_pres r hr
  have hf_hdr : ∀ j < 16, fCpu_w.mem (addr (a.list + 8 + j)) = s7.mem (addr (a.list + 8 + j)) := by
    intro j hj
    have hnw : ¬Lantern.Reference.Zero.writable s7.mem cArgs (addr (a.list + 8 + j)) := by
      change ¬Within (a.list + 24) (8 * a.n) (addr (a.list + 8 + j))
      unfold Within
      have hf : a.list + 8 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega
    have hns : ¬stack eC (addr (a.list + 8 + j)) := by
      intro hst; change (s7.reg 2#5).toNat - 0 ≤ _ ∧ _ < (s7.reg 2#5).toNat at hst; omega
    have hu := hGC.unchanged (addr (a.list + 8 + j)) hnw (fun h => h) hns
    dsimp only [project] at hu
    rwa [hfC_cpu] at hu
  have hs3_off : listOffset s3.mem a.list = 24 := by
    change readLE s3.mem (a.list + 8) 8 = 24
    have hdisj816 : ∀ j < 8, ¬Within (addr a.list + 16#64).toNat 8 (addr (a.list + 8 + j)) := by
      intro j hj hw; unfold Within at hw
      rw [addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)] at hw
      have hf1 : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
      have hf2 : a.list + 8 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1, Nat.mod_eq_of_lt hf2] at hw
      omega
    have hpt : ∀ j < 8, s3.mem (addr (a.list + 8 + j)) = (24#64 : BitVec 64).extractLsb' (8 * j) 8 := by
      intro j hj
      have hm3 : s3.mem (addr (a.list + 8 + j)) =
          store64Mem s2.mem (s2.reg 10#5 + 16#64) (s2.reg 11#5) (addr (a.list + 8 + j)) := by
        rw [hs3_def]; rfl
      have hm2 : s2.mem (addr (a.list + 8 + j)) =
          store64Mem s1.mem (s1.reg 10#5 + 8#64) (s1.reg 12#5) (addr (a.list + 8 + j)) := by
        rw [hs2_def]; rfl
      rw [hm3, hs2_reg, hs1_reg_ne 10#5 (by decide), ha0,
        store64Mem_outside s2.mem (addr a.list + 16#64) _ hfit16 _ (hdisj816 j hj),
        hm2, hs1_reg_ne 10#5 (by decide), ha0, hs1_a2,
        addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)]
      have hfit8' : (addr (a.list + 8)).toNat + 8 ≤ 2 ^ 64 := by
        have hf : a.list + 8 < 2 ^ 64 := by unfold Fits at hfitList; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; unfold Fits at hfitList; omega
      rw [show addr (a.list + 8 + j) = addr (a.list + 8) + BitVec.ofNat 64 j from
        (addr_add_nat (a.list + 8) j (by unfold Fits at hfitList; omega)).symm,
        store64Mem_byte s1.mem (addr (a.list + 8)) 24#64 hfit8' j hj]
    exact readLE_bitVec_ofNat_eq s3.mem (a.list + 8) 24 (by omega) hpt
  have hs3_cnt : listCount s3.mem a.list = a.n := by
    change readLE s3.mem (a.list + 16) 8 = a.n
    have hn_lt : a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
    have hpt : ∀ j < 8, s3.mem (addr (a.list + 16 + j)) =
        (BitVec.ofNat 64 a.n).extractLsb' (8 * j) 8 := by
      intro j hj
      have hm3 : s3.mem (addr (a.list + 16 + j)) =
          store64Mem s2.mem (s2.reg 10#5 + 16#64) (s2.reg 11#5) (addr (a.list + 16 + j)) := by
        rw [hs3_def]; rfl
      rw [hm3, hs2_reg 10#5, hs2_reg 11#5, hs1_reg_ne 10#5 (by decide), hs1_reg_ne 11#5 (by decide), ha0, ha1,
        addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)]
      have hfit16' : (addr (a.list + 16)).toNat + 8 ≤ 2 ^ 64 := by
        have hf : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; unfold Fits at hfitList; omega
      rw [show addr (a.list + 16 + j) = addr (a.list + 16) + BitVec.ofNat 64 j from
        (addr_add_nat (a.list + 16) j (by unfold Fits at hfitList; omega)).symm,
        store64Mem_byte s2.mem (addr (a.list + 16)) (BitVec.ofNat 64 a.n) hfit16' j hj]
    exact readLE_bitVec_ofNat_eq s3.mem (a.list + 16) a.n hn_lt hpt
  have hf_off : listOffset fCpu_w.mem a.list = 24 := by
    change readLE fCpu_w.mem (a.list + 8) 8 = 24
    rw [← hs3_off, ← hs7_mem]
    exact readLE_eq_of_pointwise fCpu_w.mem s7.mem (a.list + 8) 8 fun j hj => hf_hdr j (by omega)
  have hf_cnt : listCount fCpu_w.mem a.list = a.n := by
    change readLE fCpu_w.mem (a.list + 16) 8 = a.n
    rw [← hs3_cnt, ← hs7_mem]
    exact readLE_eq_of_pointwise fCpu_w.mem s7.mem (a.list + 16) 8 fun j hj => by
      rw [show a.list + 16 + j = a.list + 8 + (8 + j) by omega]
      exact hf_hdr (8 + j) (by omega)
  have hf_zero : Lantern.Reference.Zero.ZeroBytes fCpu_w.mem (a.list + 24) (8 * a.n) := by
    have hz := hGC.result
    dsimp only [project] at hz
    rwa [hfC_cpu] at hz
  have hf_unch : ∀ p, ¬spec.writable m a p → ¬stack e p → fCpu_w.mem p = m p := by
    intro p hnw _hns
    have hnwC : ¬Lantern.Reference.Zero.writable s7.mem cArgs p := by
      intro hw; apply hnw
      change Within (a.list + 8) (16 + 8 * a.n) p
      unfold Lantern.Reference.Zero.writable at hw
      dsimp only [cArgs] at hw
      unfold Within at hw ⊢; omega
    have hnsC : ¬stack eC p := by
      intro hst; change (s7.reg 2#5).toNat - 0 ≤ p.toNat ∧ p.toNat < (s7.reg 2#5).toNat at hst; omega
    have hu := hGC.unchanged p hnwC (fun h => h) hnsC
    dsimp only [project] at hu
    rw [hfC_cpu] at hu
    rw [hu, hs7_mem]
    have hnw16 : ¬Within (addr a.list + 16#64).toNat 8 p := by
      intro hw; apply hnw
      rw [addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)] at hw
      change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hw ⊢
      have hf : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at hw; omega
    have hnw8 : ¬Within (addr a.list + 8#64).toNat 8 p := by
      intro hw; apply hnw
      rw [addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)] at hw
      change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hw ⊢
      have hf : a.list + 8 < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at hw; omega
    have hm3 : s3.mem p = store64Mem s2.mem (s2.reg 10#5 + 16#64) (s2.reg 11#5) p := by
      rw [hs3_def]; rfl
    have hm2 : s2.mem p = store64Mem s1.mem (s1.reg 10#5 + 8#64) (s1.reg 12#5) p := by
      rw [hs2_def]; rfl
    rw [hm3, hs2_reg, hs1_reg_ne 10#5 (by decide), ha0,
      store64Mem_outside s2.mem (addr a.list + 16#64) _ hfit16 p hnw16,
      hm2, hs1_reg_ne 10#5 (by decide), ha0,
      store64Mem_outside s1.mem (addr a.list + 8#64) _ hfit8 p hnw8, hs1_mem]
    exact hadm.memory p
  exact ⟨calleeBase, fSail_w, fCpu_w, hwalk_full, hf_pc, hf_pres, hf_off, hf_cnt, hf_zero, hf_unch⟩

private theorem project_reads (e : Env) (a : Args) (calleeBase : Addr) :
    dataBytes e false (prefixEvents e.base (e.cpu.reg 2#5) a.list ++
      calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n) = [] := by
  unfold dataBytes
  have hf : (((prefixEvents e.base (e.cpu.reg 2#5) a.list ++
      calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n).flatMap Event.accesses).filter
      (fun d => d.write == false)) = [] := by
    simp only [List.flatMap_append, List.filter_append]
    rw [calleeWideEvents_reads]
    simp [prefixEvents]
  rw [hf]; rfl

private theorem calleeWideWrites_within (list n : Nat) (hfit : Fits list (24 + 8 * n)) :
    ∀ q written p, p ∈ calleeWideWrites (list + 24) written q →
      written + 8 * q ≤ 8 * n → Within (list + 24 + written) (8 * q) p := by
  intro q
  induction q with
  | zero => intro _ _ hmem _; cases hmem
  | succ q' ih =>
    intro written p hmem hle
    simp only [calleeWideWrites, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨j, hj, rfl⟩ | hrest
    · unfold Within
      have hf1 : list + 24 + written < 2 ^ 64 := by unfold Fits at hfit; omega
      have hf2 : list + 24 + written + j < 2 ^ 64 := by unfold Fits at hfit; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hf2]
      omega
    · have hw' := ih (written + 8) p hrest (by omega)
      unfold Within at hw' ⊢; omega

private theorem project_writes (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : Addr) (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    dataBytes e true (prefixEvents e.base (e.cpu.reg 2#5) a.list ++
      calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n) =
      (List.range 8).map (fun j => addr a.list + 8#64 + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr a.list + 16#64 + BitVec.ofNat 64 j) ++
        calleeWideWrites (a.list + 24) 0 a.n := by
  have hfitList : Fits a.list (24 + 8 * a.n) := hent.2.2
  unfold dataBytes
  have hflat : (((prefixEvents e.base (e.cpu.reg 2#5) a.list ++
      calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n).flatMap Event.accesses).filter
      (fun d => d.write == true)).flatMap DataAccess.addresses =
      (List.range 8).map (fun j => addr a.list + 8#64 + BitVec.ofNat 64 j) ++
        (List.range 8).map (fun j => addr a.list + 16#64 + BitVec.ofNat 64 j) ++
        calleeWideWrites (a.list + 24) 0 a.n := by
    simp only [List.flatMap_append, List.filter_append]
    rw [calleeWideEvents_writes]
    simp only [prefixEvents, DataAccess.addresses,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
      List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
      List.append_assoc]
  rw [hflat]
  apply List.filter_eq_self.mpr
  intro p hp
  have hwin : spec.writable m a p := by
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hcw
    · change Within (a.list + 8) (16 + 8 * a.n) (addr a.list + 8#64 + BitVec.ofNat 64 j)
      rw [addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)]
      unfold Within
      have hf : a.list + 8 < 2 ^ 64 := by unfold Fits at hfitList; omega
      have hf2 : a.list + 8 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hf2]
      omega
    · change Within (a.list + 8) (16 + 8 * a.n) (addr a.list + 16#64 + BitVec.ofNat 64 j)
      rw [addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)]
      unfold Within
      have hf : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
      have hf2 : a.list + 16 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hf2]
      omega
    · change Within (a.list + 8) (16 + 8 * a.n) p
      have hcw_win := calleeWideWrites_within a.list a.n hfitList a.n 0 p hcw (by omega)
      unfold Within at hcw_win ⊢; omega
  have hns : ¬stack e p := fun hs => (hadm.stackApart p hs).2.2 hwin
  have hni : ¬image e p := fun hi => hadm.dataApart p hwin hi
  simp [hns, hni]

private theorem project_calls (e : Env) (a : Args) (calleeBase : Addr) :
    calls e (prefixEvents e.base (e.cpu.reg 2#5) a.list ++
      calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n) = [] := by
  unfold calls
  rw [List.filterMap_append, calleeWideEvents_calls]
  simp [prefixEvents]

private theorem project_stack (e : Env) (a : Args) (calleeBase : Addr) :
    stackUse e (prefixEvents e.base (e.cpu.reg 2#5) a.list ++
      calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n) = 0 := by
  unfold stackUse
  apply foldl_max_zero
  intro ev hev
  rw [List.mem_append] at hev
  rcases hev with hpre | hcal
  · simp only [prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at hpre
    rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [calleeWideEvents_sp calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n ev hcal]
    simp

private theorem project_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : Addr) (fCpu : CPU)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    let evs := prefixEvents e.base (e.cpu.reg 2#5) a.list ++
      calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n
    let r := project e fCpu evs
    r.reads = [] ∧
    r.writes = (List.range 8).map (fun j => addr a.list + 8#64 + BitVec.ofNat 64 j) ++
      (List.range 8).map (fun j => addr a.list + 16#64 + BitVec.ofNat 64 j) ++
      calleeWideWrites (a.list + 24) 0 a.n ∧
    r.calls = [] ∧
    r.effects = [] ∧
    r.stack = 0 ∧
    r.steps = 5 * a.n + 13 := by
  dsimp only [project]
  have hlen : (prefixEvents e.base (e.cpu.reg 2#5) a.list ++
      calleeWideEvents calleeBase (e.cpu.reg 2#5) (a.list + 24) a.n).length = 5 * a.n + 13 := by
    rw [List.length_append, show (prefixEvents e.base (e.cpu.reg 2#5) a.list).length = 7 from rfl,
      calleeWideEvents_len]
    omega
  exact ⟨project_reads e a calleeBase, project_writes e m a calleeBase hent hadm,
    project_calls e a calleeBase, rfl, project_stack e a calleeBase, hlen⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨calleeBase, fSail, fCpu, hwalk, hpc_f, hpres_f, hoff_f, hcnt_f, hzero_f, hunch_f⟩ :=
    eval_fn e m a hent hfix hadm
  have hproj := project_summary e m a calleeBase fCpu hent hfix hadm
  have hexecEq : e.execRun = SailWalk e.canRead := hfix.2.2.2.2.2.2.1
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu _, _, by rw [hexecEq]; exact hwalk, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨evs', hwalk', rfl⟩
  rw [hexecEq] at hwalk'
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hwalk' hwalk
  refine ⟨?_, ⟨hpc_f, hpres_f⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hoff_f, hcnt_f, hzero_f⟩
  · intro p hp
    rw [hproj.2.1] at hp
    have hfitList : Fits a.list (24 + 8 * a.n) := hent.2.2
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hcw
    · left; change Within (a.list + 8) (16 + 8 * a.n) _
      rw [addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)]
      unfold Within
      have hf1 : a.list + 8 < 2 ^ 64 := by unfold Fits at hfitList; omega
      have hf2 : a.list + 8 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hf2]; omega
    · left; change Within (a.list + 8) (16 + 8 * a.n) _
      rw [addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)]
      unfold Within
      have hf1 : a.list + 16 < 2 ^ 64 := by unfold Fits at hfitList; omega
      have hf2 : a.list + 16 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hf2]; omega
    · left; change Within (a.list + 8) (16 + 8 * a.n) p
      have hmem : ∀ q written, p ∈ calleeWideWrites (a.list + 24) written q →
          written + 8 * q ≤ 8 * a.n → Within (a.list + 24 + written) (8 * q) p := by
        intro q; induction q with
        | zero => intro _ hm _; cases hm
        | succ q' ih =>
          intro written hm hle
          simp only [calleeWideWrites, List.mem_append, List.mem_map, List.mem_range] at hm
          rcases hm with ⟨j, hj, rfl⟩ | hrest
          · unfold Within
            have hf1 : a.list + 24 + written < 2 ^ 64 := by unfold Fits at hfitList; omega
            have hf2 : a.list + 24 + written + j < 2 ^ 64 := by unfold Fits at hfitList; omega
            simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hf2]; omega
          · have hw' := ih (written + 8) hrest (by omega)
            unfold Within at hw' ⊢; omega
      have := hmem a.n 0 hcw (by omega)
      unfold Within at this ⊢; omega
  · intro p hp
    rw [hproj.1] at hp
    simp at hp
  · intro p hnw _ hns
    exact hunch_f p hnw hns
  · intro _ p hst; cases hst
  · intro _; rfl
  · rw [hproj.2.2.1]; intro c hc; cases hc
  · rw [hproj.2.2.2.2.1]; simp [spec]
  · rw [hproj.2.2.2.2.2]; exact Nat.le_refl _
  · simp only [project]; trivial

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a _f₁ _f₂ r₁ r₂ he1 he2 hadm1 hadm2 _hpub _hex hex1 hex2
  rcases hadm1 with ⟨hfix1, hadm1_base⟩
  rcases hadm2 with ⟨hfix2, hadm2_base⟩
  obtain ⟨cb1, fs1, fc1, hw1, _⟩ := eval_fn e₁ m₁ a he1 hfix1 hadm1_base
  obtain ⟨cb2, fs2, fc2, hw2, _⟩ := eval_fn e₂ m₂ a he2 hfix2 hadm2_base
  have hp1 := project_summary e₁ m₁ a cb1 fc1 he1 hfix1 hadm1_base
  have hp2 := project_summary e₂ m₂ a cb2 fc2 he2 hfix2 hadm2_base
  rcases hex1 with ⟨evs1, hw1', rfl⟩
  rcases hex2 with ⟨evs2, hw2', rfl⟩
  have hexecEq1 : e₁.execRun = SailWalk e₁.canRead := hfix1.2.2.2.2.2.2.1
  have hexecEq2 : e₂.execRun = SailWalk e₂.canRead := hfix2.2.2.2.2.2.2.1
  rw [hexecEq1] at hw1'
  rw [hexecEq2] at hw2'
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hw1' hw1
  obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique hw2' hw2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hp1.1, hp2.1]
  · rw [hp1.2.1, hp2.2.1]
  · rw [hp1.2.2.1, hp2.2.2.1]
  · rw [hp1.2.2.2.1, hp2.2.2.2.1]
  · rw [hp1.2.2.2.2.2, hp2.2.2.2.2.2]

namespace Witness

private def nvBase : Addr := 0x80001000#64
private def nvCalleeBase : Addr := 0x80001020#64
private def nvHi20 : BitVec 20 := 0#20
private def nvLo12 : BitVec 12 := 0x16#12
private def nvSp : Addr := 0x80003000#64
private def nvArgs : Args := ⟨0x80002000, 1⟩

private def nvCanRead (a : Addr) (n : Nat) : Bool :=
  decide ((0x80001000 ≤ a.toNat ∧ a.toNat + n ≤ 0x80001012) ∨
    (0x80001020 ≤ a.toNat ∧ a.toNat + n ≤ 0x80001044) ∨
    (0x80002008 ≤ a.toNat ∧ a.toNat + n ≤ 0x80002020))

private def nvCanWrite (a : Addr) (n : Nat) : Bool :=
  decide (0x80002008 ≤ a.toNat ∧ a.toNat + n ≤ 0x80002020)

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001012 then
    linkedByte nvHi20 nvLo12 (p.toNat - 0x80001000)
  else if 0x80001020 ≤ p.toNat ∧ p.toNat < 0x80001044 then
    Lantern.RISCV64.lantern_zero.linkedByte (p.toNat - 0x80001020)
  else 0#8

private def nvAddrs : List Nat :=
  List.range' 0x80001000 18 ++ List.range' 0x80001020 36 ++ List.range' 0x80002008 24

private def nvInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvRegFn : Reg → Addr
  | 1#5  => 0x80001100#64
  | 2#5  => nvSp
  | 10#5 => addr nvArgs.list
  | 11#5 => addr nvArgs.n
  | _    => 0#64

private def nvCpu : CPU := ⟨nvBase, nvRegFn, nvMem⟩
private def nvSail : SailMachine := scalarStateInit nvCpu.pc nvCpu.reg nvInitMem

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hnodup : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
      (fun a b => (a.1 == b.1) = false) := by decide
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvInitMem
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvInitMem
  have hram : RAMAgrees nvCanRead nvMem nvSail := by
    intro p hp
    have hmem_eq : nvSail.mem = nvInitMem := rfl
    rw [hmem_eq]
    have hmem : p.toNat ∈ nvAddrs := by
      dsimp only [nvCanRead] at hp
      rw [decide_eq_true_eq] at hp
      simp only [nvAddrs, List.mem_append, List.mem_range'_1]
      rcases hp with h | h | h
      · exact Or.inl (Or.inl ⟨h.1, by omega⟩)
      · exact Or.inl (Or.inr ⟨h.1, by omega⟩)
      · exact Or.inr ⟨h.1, by omega⟩
    have hpair : (p.toNat, nvMem (BitVec.ofNat 64 p.toNat)) ∈
        nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem, rfl⟩
    have hp_eq : BitVec.ofNat 64 p.toNat = p := by simp
    have hmap : nvInitMem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap, Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hnodup hpair]
    simp [hp_eq]
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => "lantern_zero"
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := (RAMWindow nvBase 18 ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi20 nvLo12 i)
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase 18 ∧ nvBase.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi20 nvLo12 i := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hi18 : i < 18 := by rw [bytes0_size] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      simp [nvBase, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001012 := by omega
    dsimp only [nvCpu, nvMem]; simp [hnat, hc]
  have hcalleeLoaded : Lantern.RISCV64.lantern_zero.Loaded nvCalleeBase nvCpu := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hi36 : i < 36 := by rw [calleeBytes_size] at hi; exact hi
    have hnat : (nvCalleeBase + BitVec.ofNat 64 i).toNat = 0x80001020 + i := by
      simp [nvCalleeBase, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001020 + i < 2 ^ 64)]
    have hc1 : ¬(0x80001000 ≤ 0x80001020 + i ∧ 0x80001020 + i < 0x80001012) := by omega
    have hc2 : 0x80001020 ≤ 0x80001020 + i ∧ 0x80001020 + i < 0x80001044 := by omega
    dsimp only [nvCpu, nvMem]; simp [hnat, hc1, hc2]
  have hent : spec.entry nvMem nvArgs := by
    refine ⟨by unfold nvArgs; decide, by unfold nvArgs; decide, by unfold Fits nvArgs; decide⟩
  have hfix : fixEnv e := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, nvCalleeBase, nvHi20, nvLo12, rfl, rfl, ?_, rfl,
      hcalleeLoaded, ?_⟩
    · rfl
    · intro p hp
      dsimp only [e, nvCanRead] at hp
      rw [decide_eq_true_eq] at hp
      rcases hp with h | h | h <;> exact ⟨by omega, by omega⟩
    · decide
    · intro p hp
      have hp' : Within 0x80001020 36 p := by
        simpa [nvCalleeBase, calleeBytes_size] using hp
      unfold Within at hp'
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [e, nvCanRead]
        rw [decide_eq_true_eq]
        exact Or.inr (Or.inl ⟨hp'.1, by omega⟩)
      · intro hst
        simp only [stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hst
        omega
      · intro himg
        have himg' : Within 0x80001000 18 p := by
          simpa [image, e, nvBase, bytes0_size] using himg
        unfold Within at himg'; omega
      · dsimp only [e, nvCanWrite]
        rw [decide_eq_true_eq]
        omega
  refine ⟨e, nvMem, nvArgs, hent, ⟨hfix, ?_⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        have hp' : Within 0x80001000 18 p := by
          simpa [image, e, nvBase, bytes0_size] using hp
        unfold Within at hp'
        dsimp only [e, nvCanRead]
        rw [decide_eq_true_eq]
        exact Or.inl ⟨hp'.1, by omega⟩
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | k + 2 => simp [argsList, ZeroDeltas.argsList] at hi; omega
      argFit := fun x hx => by
        simp [argsList, ZeroDeltas.argsList, nvArgs] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        simp only [stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      dataApart := fun p hp hc => by
        have hp' : Within (nvArgs.list + 8) (16 + 8 * nvArgs.n) p := hp
        have hc' : Within 0x80001000 18 p := by
          simpa [image, e, nvBase, bytes0_size] using hc
        unfold Within at hp' hc'; dsimp only [nvArgs] at hp'; omega
      stackPerm := fun p hp => by
        simp only [stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      readPerm := fun _ hp => False.elim hp
      writePerm := fun p hp => by
        have hp' : Within (nvArgs.list + 8) (16 + 8 * nvArgs.n) p := hp
        unfold Within at hp'; dsimp only [nvArgs] at hp'
        refine ⟨?_, ?_⟩
        · dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr (Or.inr ⟨hp'.1, by omega⟩)
        · dsimp only [e, nvCanWrite]
          rw [decide_eq_true_eq]
          exact ⟨hp'.1, by omega⟩ }

end Witness

abbrev nonVacuity := Witness.nonVacuity

end Lantern.RISCV64.lantern_zero_deltas
end
