import LanternReference.GetActiveValidatorIndices
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_active_validator_indicesImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_is_active_validator.Equal

/-!
Formal verification of `lantern_get_active_validator_indices` on RISC-V (`RV64GC`, LP64D) against
`Lantern.Reference.GetActiveValidatorIndices.spec` and the built-code images
`Lantern.Models.RISCV64.lantern_get_active_validator_indices.{bytes0, relocations0}` (`mainnet`, 198 bytes)
and `{bytes1, relocations1}` (`minimal`, 194 bytes), executing on `Lantern.Models.RISCV64.stepScalar`
and composing with `Lantern.RISCV64.lantern_is_active_validator.equal`.
-/

noncomputable section

namespace Lantern.RISCV64.lantern_get_active_validator_indices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_active_validator_indices
open Lantern.Reference
open Lantern.Reference.GetActiveValidatorIndices
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData

abbrev Env := Lantern.Proofs.RISCV64.Contract.Env
abbrev Final := Lantern.Proofs.RISCV64.Contract.Final
abbrev Args := Lantern.Reference.GetActiveValidatorIndices.Args
abbrev argsList := Lantern.Reference.GetActiveValidatorIndices.argsList

/-! ## Part 1: Text Image, Relocations, Instructions & Decoders -/

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetTextBytes : Preset → Nat
  | .mainnet => 198
  | .minimal => 194

def fetchTextBytes (p : Preset) : Nat :=
  presetTextBytes p + 2

def pre2Off : Preset → Nat
  | .mainnet => 58
  | .minimal => 54

def loopOff (p : Preset) : Nat :=
  pre2Off p + 28

def relocOff (p : Preset) : Nat :=
  loopOff p + 10

private theorem presetTextBytes_eq :
    presetTextBytes .mainnet = bytes0.size ∧ presetTextBytes .minimal = bytes1.size :=
  ⟨rfl, rfl⟩

private theorem presetText_le_fetchText (p : Preset) : presetTextBytes p ≤ fetchTextBytes p := by
  cases p <;> decide

def auipcWord (hi20 : BitVec 20) : BitVec 32 :=
  BitVec.ofNat 32 (hi20.toNat * 4096 + 0x97)

def jalrWord (lo12 : BitVec 12) : BitVec 32 :=
  BitVec.ofNat 32 (lo12.toNat * 1048576 + 0x80e7)

private theorem auipcWord_toNat (hi20 : BitVec 20) :
    (auipcWord hi20).toNat = hi20.toNat * 4096 + 0x97 := by
  unfold auipcWord
  have hlt : hi20.toNat < 2 ^ 20 := hi20.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem jalrWord_toNat (lo12 : BitVec 12) :
    (jalrWord lo12).toNat = lo12.toNat * 1048576 + 0x80e7 := by
  unfold jalrWord
  have hlt : lo12.toNat < 2 ^ 12 := lo12.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Linked byte at offset `i` for preset `p`, resolving the 4 internal branch/jump relocations
and the `R_RISCV_CALL_PLT` (`auipc ra; jalr ra`) pair at `relocOff p`. -/
def linkedByte (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) (i : Nat) : BitVec 8 :=
  let o2 := pre2Off p
  let ol := loopOff p
  let orl := relocOff p
  if i = o2 + 12 then 0x63#8
  else if i = o2 + 13 then 0xe2#8
  else if i = o2 + 14 then 0x62#8
  else if i = o2 + 15 then 0x06#8
  else if i = ol then 0x63#8
  else if i = ol + 1 then 0x84#8
  else if i = ol + 2 then 0x0a#8
  else if i = ol + 3 then 0x02#8
  else if i = orl then (auipcWord hi20).extractLsb' 0 8
  else if i = orl + 1 then (auipcWord hi20).extractLsb' 8 8
  else if i = orl + 2 then (auipcWord hi20).extractLsb' 16 8
  else if i = orl + 3 then (auipcWord hi20).extractLsb' 24 8
  else if i = orl + 4 then (jalrWord lo12).extractLsb' 0 8
  else if i = orl + 5 then (jalrWord lo12).extractLsb' 8 8
  else if i = orl + 6 then (jalrWord lo12).extractLsb' 16 8
  else if i = orl + 7 then (jalrWord lo12).extractLsb' 24 8
  else if i = ol + 20 then 0x63#8
  else if i = ol + 21 then 0x85#8
  else if i = ol + 22 then 0x02#8
  else if i = ol + 23 then 0x00#8
  else if i = ol + 38 then 0xe9#8
  else if i = ol + 39 then 0xbf#8
  else BitVec.ofNat 8 ((presetBytes p)[i]!.toNat)

def calleeTextBytes : Nat := 24

def calleeByte (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (Lantern.RISCV64.lantern_is_active_validator.imageBytes[i]!.toNat)

private theorem calleeByte_size :
    Lantern.RISCV64.lantern_is_active_validator.imageBytes.size = 24 := rfl

private theorem or_add_of_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : a * 2 ^ k = a <<< k := (Nat.shiftLeft_eq a k).symm
  rw [hmul, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.testBit_or]

private theorem word32_bytes_roundtrip (w : BitVec 32) :
    (((w.extractLsb' 24 8 +++ w.extractLsb' 16 8) +++ w.extractLsb' 8 8) +++ w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have hk8 : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) := by omega
  rcases hk8 with h | h | h | h
  · simp [h]
  · have h1 : ¬(k < 8) := by omega
    have h2 : k - 8 < 8 := by omega
    simp [h1, h2, show 8 + (k - 8) = k from by omega]
  · have h1 : ¬(k < 8) := by omega
    have h2 : ¬(k - 8 < 8) := by omega
    have h3 : k - 8 - 8 < 8 := by omega
    simp [h1, h2, h3, show 16 + (k - 8 - 8) = k from by omega]
  · have h1 : ¬(k < 8) := by omega
    have h2 : ¬(k - 8 < 8) := by omega
    have h3 : ¬(k - 8 - 8 < 8) := by omega
    have h4 : k - 8 - 8 - 8 < 8 := by omega
    simp [h1, h2, h3, h4, show 24 + (k - 8 - 8 - 8) = k from by omega]

private theorem lo16_of_bytes32 {b3 b2 b1 b0 : BitVec 8} {w : BitVec 32}
    (hw : ((b3 +++ b2) +++ b1) +++ b0 = w) :
    b1 +++ b0 = w.extractLsb' 0 16 := by
  subst hw
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 16 by omega]
  by_cases h8 : k < 8
  · simp [h8]
  · simp [h8, show k - 8 < 8 by omega]

private theorem byte0_of_bytes32 {b3 b2 b1 b0 : BitVec 8} {w : BitVec 32}
    (hw : ((b3 +++ b2) +++ b1) +++ b0 = w) :
    b0 = w.extractLsb' 0 8 := by
  subst hw
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k < 8 by omega]
  split
  · simp
  · omega

theorem relocation_spec (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    ∀ i < presetTextBytes p,
      ¬(pre2Off p + 12 ≤ i ∧ i < pre2Off p + 16) →
      ¬(loopOff p ≤ i ∧ i < loopOff p + 4) →
      ¬(relocOff p ≤ i ∧ i < relocOff p + 8) →
      ¬(loopOff p + 20 ≤ i ∧ i < loopOff p + 24) →
      ¬(loopOff p + 38 ≤ i ∧ i < loopOff p + 40) →
      linkedByte p hi20 lo12 i = BitVec.ofNat 8 ((presetBytes p)[i]!.toNat) := by
  intro i _ h1 h2 h3 h4 h5
  unfold linkedByte
  have h1a : i ≠ pre2Off p + 12 := fun he => h1 ⟨by omega, by omega⟩
  have h1b : i ≠ pre2Off p + 13 := fun he => h1 ⟨by omega, by omega⟩
  have h1c : i ≠ pre2Off p + 14 := fun he => h1 ⟨by omega, by omega⟩
  have h1d : i ≠ pre2Off p + 15 := fun he => h1 ⟨by omega, by omega⟩
  have h2a : i ≠ loopOff p := fun he => h2 ⟨by omega, by omega⟩
  have h2b : i ≠ loopOff p + 1 := fun he => h2 ⟨by omega, by omega⟩
  have h2c : i ≠ loopOff p + 2 := fun he => h2 ⟨by omega, by omega⟩
  have h2d : i ≠ loopOff p + 3 := fun he => h2 ⟨by omega, by omega⟩
  have h3a : i ≠ relocOff p := fun he => h3 ⟨by omega, by omega⟩
  have h3b : i ≠ relocOff p + 1 := fun he => h3 ⟨by omega, by omega⟩
  have h3c : i ≠ relocOff p + 2 := fun he => h3 ⟨by omega, by omega⟩
  have h3d : i ≠ relocOff p + 3 := fun he => h3 ⟨by omega, by omega⟩
  have h3e : i ≠ relocOff p + 4 := fun he => h3 ⟨by omega, by omega⟩
  have h3f : i ≠ relocOff p + 5 := fun he => h3 ⟨by omega, by omega⟩
  have h3g : i ≠ relocOff p + 6 := fun he => h3 ⟨by omega, by omega⟩
  have h3h : i ≠ relocOff p + 7 := fun he => h3 ⟨by omega, by omega⟩
  have h4a : i ≠ loopOff p + 20 := fun he => h4 ⟨by omega, by omega⟩
  have h4b : i ≠ loopOff p + 21 := fun he => h4 ⟨by omega, by omega⟩
  have h4c : i ≠ loopOff p + 22 := fun he => h4 ⟨by omega, by omega⟩
  have h4d : i ≠ loopOff p + 23 := fun he => h4 ⟨by omega, by omega⟩
  have h5a : i ≠ loopOff p + 38 := fun he => h5 ⟨by omega, by omega⟩
  have h5b : i ≠ loopOff p + 39 := fun he => h5 ⟨by omega, by omega⟩
  simp [h1a, h1b, h1c, h1d, h2a, h2b, h2c, h2d, h3a, h3b, h3c, h3d, h3e, h3f, h3g, h3h,
    h4a, h4b, h4c, h4d, h5a, h5b]

/-! ### Decoded Instructions -/

private abbrev iCaddi16spNeg : instruction := .Make_instruction_C (.C_ADDI16SP 0x39#6)
private abbrev iCaddi16spPos : instruction := .Make_instruction_C (.C_ADDI16SP 0x07#6)
private abbrev iCsdsp (u : BitVec 6) (rs2 : Reg) : instruction :=
  .Make_instruction_C (.C_SDSP (u, .Regidx rs2))
private abbrev iCldsp (u : BitVec 6) (rd : Reg) : instruction :=
  .Make_instruction_C (.C_LDSP (u, .Regidx rd))
private abbrev iCmv (rd rs2 : Reg) : instruction :=
  .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))
private abbrev iCli (imm : BitVec 6) (rd : Reg) : instruction :=
  .Make_instruction_C (.C_LI (imm, .Regidx rd))
private abbrev iCaddi (imm : BitVec 6) (rd : Reg) : instruction :=
  .Make_instruction_C (.C_ADDI (imm, .Regidx rd))
private abbrev iCadd (rd rs2 : Reg) : instruction :=
  .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs2))
private abbrev iClui1 : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iLui80 : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev iAddi (imm : BitVec 12) (rs1 rd : Reg) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
private abbrev iLd (imm : BitVec 12) (rs1 rd : Reg) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
private abbrev iSd (imm : BitVec 12) (rs2 rs1 : Reg) : instruction :=
  .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))
private abbrev iSlli3 (rs1 rd : Reg) : instruction :=
  .Make_instruction_S (.SHIFTIOP (3#6, .Regidx rs1, .Regidx rd, .SLLI))
private abbrev iSrli3 (rs1 rd : Reg) : instruction :=
  .Make_instruction_S (.SHIFTIOP (3#6, .Regidx rs1, .Regidx rd, .SRLI))
private abbrev iSub (rs2 rs1 rd : Reg) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB))
private abbrev iBltu100 : instruction :=
  .Make_instruction_B (.BTYPE (100#13, .Regidx 6#5, .Regidx 5#5, .BLTU))
private abbrev iBeqz (imm : BitVec 13) (rs1 : Reg) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx 0#5, .Regidx rs1, .BEQ))
private abbrev iCjLoop : instruction :=
  .Make_instruction_C (.C_J 0x7ed#11)
private abbrev iAuipcRa (hi20 : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (hi20, .Regidx 1#5, .AUIPC))
private abbrev iJalrCall (lo12 : BitVec 12) : instruction :=
  .Make_instruction_J (.JALR (lo12, .Regidx 1#5, .Regidx 1#5))
private abbrev iRet : instruction :=
  .Make_instruction_C (.C_JR (.Regidx 1#5))

-- Callee instructions (`lantern_is_active_validator`)
private abbrev cInst0 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst0
private abbrev cInst1 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst1
private abbrev cInst2 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst2
private abbrev cInst3 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst3
private abbrev cInst4 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst4
private abbrev cInst5 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst5
private abbrev cInst6 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst6
private abbrev cInst7 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst7
private abbrev cInst8 : instruction := Lantern.RISCV64.lantern_is_active_validator.inst8

/-! ### Decode Helpers -/

private theorem run_encdec_reg_ok (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem auipc_extract_lt12 (hi20 : BitVec 20) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 12) :
    Sail.BitVec.extractLsb (auipcWord hi20) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x97 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, auipcWord_toNat]
  have h1 : (hi20.toNat * 4096 + 0x97) >>> lo =
      hi20.toNat * 2 ^ (12 - lo) + (0x97 >>> lo) := by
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
  have : (hi20.toNat * 4096 + 0x97) / 2 ^ 12 = hi20.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem jalr_extract_lt20 (lo12 : BitVec 12) (hi lo : Nat) (hlo : lo ≤ hi) (h : hi < 20) :
    Sail.BitVec.extractLsb (jalrWord lo12) hi lo =
      BitVec.ofNat (hi - lo + 1) (0x80e7 >>> lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, jalrWord_toNat]
  have h1 : (lo12.toNat * 1048576 + 0x80e7) >>> lo =
      lo12.toNat * 2 ^ (20 - lo) + (0x80e7 >>> lo) := by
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
  have : (lo12.toNat * 1048576 + 0x80e7) / 2 ^ 20 = lo12.toNat := by omega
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
  have h2 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (14 - 0 + 1) % 4096 = 0x97 := by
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
  have h1 : (hi20.toNat * 4096 + 0x97) >>> 0 % 2 ^ (19 - 0 + 1) % 4096 = 0x97 := by
    have : 2 ^ (19 - 0 + 1) = 4096 * 256 := by decide
    rw [Nat.shiftRight_zero, this, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 4096 256)]
    omega
  rw [h0, h1] at h; omega

private theorem auipc_reg1 (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 11 7 = 1#5 := by
  rw [auipc_extract_lt12 hi20 11 7 (by omega) (by omega)]; rfl

private theorem auipc_op (hi20 : BitVec 20) :
    Sail.BitVec.extractLsb (auipcWord hi20) 6 0 = 0b0010111#7 := by
  rw [auipc_extract_lt12 hi20 6 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_pause (lo12 : BitVec 12) :
    (jalrWord lo12 == 0x0100000F#32) = false := by
  apply Bool.eq_false_iff.mpr; intro heq
  have h := congrArg (fun x => x.toNat % 1048576) (beq_iff_eq.mp heq)
  have h0 : (0x0100000F#32 : BitVec 32).toNat % 1048576 = 0xF := rfl
  rw [jalrWord_toNat, h0] at h; omega

private theorem jalr_ne_lpad (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 11 0 == 0x017#12) = false := by
  rw [jalr_extract_lt20 lo12 11 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_24595 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 14 0 == 24595#15) = false := by
  rw [jalr_extract_lt20 lo12 14 0 (by omega) (by omega)]; rfl

private theorem jalr_ne_19_0 (lo12 : BitVec 12) :
    (Sail.BitVec.extractLsb (jalrWord lo12) 19 0 == 0x00033#20) = false := by
  rw [jalr_extract_lt20 lo12 19 0 (by omega) (by omega)]; rfl

private theorem jalr_rs1 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 19 15 = 1#5 := by
  rw [jalr_extract_lt20 lo12 19 15 (by omega) (by omega)]; rfl

private theorem jalr_funct3 (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 14 12 = 0#3 := by
  rw [jalr_extract_lt20 lo12 14 12 (by omega) (by omega)]; rfl

private theorem jalr_rd (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 11 7 = 1#5 := by
  rw [jalr_extract_lt20 lo12 11 7 (by omega) (by omega)]; rfl

private theorem jalr_op (lo12 : BitVec 12) :
    Sail.BitVec.extractLsb (jalrWord lo12) 6 0 = 0x67#7 := by
  rw [jalr_extract_lt20 lo12 6 0 (by omega) (by omega)]; rfl

private theorem auipc_low_mod4 (hi20 : BitVec 20) :
    ((auipcWord hi20).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, auipcWord_toNat]
  omega

private theorem jalr_low_mod4 (lo12 : BitVec 12) :
    ((jalrWord lo12).extractLsb' 0 8).toNat % 4 = 3 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, jalrWord_toNat]
  omega

private theorem isRVC_of_low3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 = 3) :
    isRVC (b1.append b0) = false := by
  have hextr : Sail.BitVec.extractLsb (b1.append b0) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = 3
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      BitVec.toNat_append, Nat.shiftLeft_eq]
    have hlt : b0.toNat < 2 ^ 8 := b0.isLt
    rw [or_add_of_lt hlt]; omega
  unfold isRVC; rw [hextr]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_auipc (s : SailMachine) (b : BareMachine s) (hi20 : BitVec 20) :
    (ext_decode (auipcWord hi20)).run s = .ok (iAuipcRa hi20) s := by
  unfold ext_decode encdec_backwards iAuipcRa
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b, run_encdec_reg_ok,
    show ∀ st, (encdec_uop_backwards 23#7).run st = .ok .AUIPC st from fun _ => rfl,
    auipc_ne_24595, auipc_ne_ntl, auipc_ne_32, auipc_ne_11_0,
    auipc_reg1, auipc_op, auipc_extract_31_12,
    Bool.and_false, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_jalr (s : SailMachine) (b : BareMachine s) (lo12 : BitVec 12) :
    (ext_decode (jalrWord lo12)).run s = .ok (iJalrCall lo12) s := by
  unfold ext_decode encdec_backwards iJalrCall
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b, run_encdec_reg_ok,
    jalr_ne_24595, jalr_ne_19_0, jalr_ne_pause, jalr_ne_lpad,
    jalr_rs1, jalr_funct3, jalr_rd, jalr_op, jalr_extract_31_20,
    Bool.and_false, ite_false, ite_true]; rfl

private theorem dec_c_addi16sp_neg (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x7159#16).run s = .ok iCaddi16spNeg s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi16spNeg
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_c_addi16sp_pos (s : SailMachine) (b : BareMachine s) :
    (ext_decode_compressed 0x6165#16).run s = .ok iCaddi16spPos s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi16spPos
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_sdsp_2  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xe806#16).run s = .ok (iCsdsp 2#6 1#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_3  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xec26#16).run s = .ok (iCsdsp 3#6 9#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_4  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xf04a#16).run s = .ok (iCsdsp 4#6 18#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_5  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xf44e#16).run s = .ok (iCsdsp 5#6 19#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_6  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xf852#16).run s = .ok (iCsdsp 6#6 20#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_7  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xfc56#16).run s = .ok (iCsdsp 7#6 21#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_8  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xe0da#16).run s = .ok (iCsdsp 8#6 22#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_9  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xe4de#16).run s = .ok (iCsdsp 9#6 23#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_10 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xe8e2#16).run s = .ok (iCsdsp 10#6 24#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_11 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xece6#16).run s = .ok (iCsdsp 11#6 25#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_sdsp_12 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xf0ea#16).run s = .ok (iCsdsp 12#6 26#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCsdsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_ldsp_0  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x6282#16).run s = .ok (iCldsp 0#6 5#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_2  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x60c2#16).run s = .ok (iCldsp 2#6 1#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_3  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x64e2#16).run s = .ok (iCldsp 3#6 9#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_4  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x7902#16).run s = .ok (iCldsp 4#6 18#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_5  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x79a2#16).run s = .ok (iCldsp 5#6 19#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_6  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x7a42#16).run s = .ok (iCldsp 6#6 20#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_7  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x7ae2#16).run s = .ok (iCldsp 7#6 21#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_8  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x6b06#16).run s = .ok (iCldsp 8#6 22#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_9  (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x6ba6#16).run s = .ok (iCldsp 9#6 23#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_10 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x6c46#16).run s = .ok (iCldsp 10#6 24#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_11 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x6ce6#16).run s = .ok (iCldsp 11#6 25#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ldsp_12 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x7d06#16).run s = .ok (iCldsp 12#6 26#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCldsp
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_mv_s1_a0 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x84aa#16).run s = .ok (iCmv 9#5 10#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_mv_s2_a1 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x892e#16).run s = .ok (iCmv 18#5 11#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_mv_s3_a2 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x89b2#16).run s = .ok (iCmv 19#5 12#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_clui1 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x6885#16).run s = .ok iClui1 s := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp]; decide
  unfold ext_decode_compressed encdec_compressed_backwards iClui1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b, hne]
private theorem dec_cadd_a7_s1 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x98a6#16).run s = .ok (iCadd 17#5 9#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_cadd_s4_s1 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x9a26#16).run s = .ok (iCadd 20#5 9#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCadd
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_caddi_t1_24 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x0361#16).run s = .ok (iCaddi 0x18#6 6#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_cli_t0_24 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x42e1#16).run s = .ok (iCli 0x18#6 5#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_cli_s6_0 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x4b01#16).run s = .ok (iCli 0#6 22#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_mv_a0_s4 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x8552#16).run s = .ok (iCmv 10#5 20#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_mv_a1_s2 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x85ca#16).run s = .ok (iCmv 11#5 18#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_mv_a2_sp (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x860a#16).run s = .ok (iCmv 12#5 2#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCmv
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_caddi_s7_8 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x0ba1#16).run s = .ok (iCaddi 8#6 23#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_caddi_s6_1 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x0b05#16).run s = .ok (iCaddi 1#6 22#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_caddi_s5_m1 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x1afd#16).run s = .ok (iCaddi 0x3f#6 21#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCaddi
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_cj_loop (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0xbfe9#16).run s = .ok iCjLoop s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCjLoop
  simp (config := {decide := true}) [run_andM, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_cli_a0_0 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x4501#16).run s = .ok (iCli 0#6 10#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_cli_a0_1 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x4505#16).run s = .ok (iCli 1#6 10#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards iCli
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_ret (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x8082#16).run s = .ok iRet s := by
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl, show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui80 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x000808b7#32).run s = .ok iLui80 s := by
  unfold ext_decode encdec_backwards iLui80
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_130 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x13088893#32).run s = .ok (iAddi 0x130#12 17#5 17#5) s := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_128 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x12888893#32).run s = .ok (iAddi 0x128#12 17#5 17#5) s := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_s5_a7 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x0008ba83#32).run s = .ok (iLd 0#12 17#5 21#5) s := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_s4_a7 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x0008ba03#32).run s = .ok (iLd 0#12 17#5 20#5) s := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_t0_s3 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x0009b283#32).run s = .ok (iLd 0#12 19#5 5#5) s := by
  unfold ext_decode encdec_backwards iLd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_slli3 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x003a9313#32).run s = .ok (iSlli3 21#5 6#5) s := by
  unfold ext_decode encdec_backwards iSlli3
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu100 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x0662e263#32).run s = .ok iBltu100 s := by
  unfold ext_decode encdec_backwards iBltu100
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd_t0_8_s3 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x0059b423#32).run s = .ok (iSd 8#12 5#5 19#5) s := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_s7_s3_24 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x01898b93#32).run s = .ok (iAddi 0x18#12 19#5 23#5) s := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beqz_40_s5 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x020a8463#32).run s = .ok (iBeqz 40#13 21#5) s := by
  unfold ext_decode encdec_backwards iBeqz
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_beqz_10_t0 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x00028563#32).run s = .ok (iBeqz 10#13 5#5) s := by
  unfold ext_decode encdec_backwards iBeqz
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd_s6_0_s7 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x016bb023#32).run s = .ok (iSd 0#12 22#5 23#5) s := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_s4_128 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x080a0a13#32).run s = .ok (iAddi 0x80#12 20#5 20#5) s := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_t0_s3_24 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x01898293#32).run s = .ok (iAddi 0x18#12 19#5 5#5) s := by
  unfold ext_decode encdec_backwards iAddi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sub_t0_s7_t0 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x405b82b3#32).run s = .ok (iSub 5#5 23#5 5#5) s := by
  unfold ext_decode encdec_backwards iSub
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_srli3_t0 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x0032d293#32).run s = .ok (iSrli3 5#5 5#5) s := by
  unfold ext_decode encdec_backwards iSrli3
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd_t0_16_s3 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x0059b823#32).run s = .ok (iSd 16#12 5#5 19#5) s := by
  unfold ext_decode encdec_backwards iSd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off s b, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]; rfl

private theorem dec_c0 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x6194#16).run s = .ok cInst0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards cInst0 Lantern.RISCV64.lantern_is_active_validator.inst0
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_c1 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x7538#16).run s = .ok cInst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards cInst1 Lantern.RISCV64.lantern_is_active_validator.inst1
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_c2 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x793c#16).run s = .ok cInst2 s := by
  unfold ext_decode_compressed encdec_compressed_backwards cInst2 Lantern.RISCV64.lantern_is_active_validator.inst2
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]
private theorem dec_c3 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x4801#16).run s = .ok cInst3 s := by
  unfold ext_decode_compressed encdec_compressed_backwards cInst3 Lantern.RISCV64.lantern_is_active_validator.inst3
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c4 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x00e6e463#32).run s = .ok cInst4 s := by
  unfold ext_decode encdec_backwards cInst4 Lantern.RISCV64.lantern_is_active_validator.inst4
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok, run_zicfilp_off s b,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true, encdec_bop_backwards]
  have h1 : BitVec.extractLsb' 12 (14 - 12 + 1) 0x00e6e463#32 = 6#3 := by decide
  rw [h1]; simp only [↓run_pure]; congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c5 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x00f6b833#32).run s = .ok cInst5 s := by
  unfold ext_decode encdec_backwards cInst5 Lantern.RISCV64.lantern_is_active_validator.inst5
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok, run_zicfilp_off s b,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_c6 (s : SailMachine) (b : BareMachine s) : (ext_decode 0x01063023#32).run s = .ok cInst6 s := by
  unfold ext_decode encdec_backwards cInst6 Lantern.RISCV64.lantern_is_active_validator.inst6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok, run_zicfilp_off s b,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  congr

private theorem dec_c7 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x4501#16).run s = .ok cInst7 s := by
  unfold ext_decode_compressed encdec_compressed_backwards cInst7 Lantern.RISCV64.lantern_is_active_validator.inst7
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

private theorem dec_c8 (s : SailMachine) (b : BareMachine s) : (ext_decode_compressed 0x8082#16).run s = .ok cInst8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards cInst8 Lantern.RISCV64.lantern_is_active_validator.inst8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, show zreg = .Regidx 0#5 from rfl,
    show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b]

/-! ## Part 2: Operational Semantics (`cpuStep`, `SailDWalk`) & Contract Machine -/

def isCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, .Regidx 1#5, .Regidx 1#5)) => true
  | _ => false

def isReturn : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def depthAfter (i : instruction) (depth : Nat) : Nat :=
  if isCall i then depth + 1 else if isReturn i then depth - 1 else depth

def instBytes : instruction → Nat
  | .Make_instruction_C _ => 2
  | _ => 4

def store64Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) : Lantern.Reference.Memory :=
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

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SDSP (uimm, .Regidx _)) =>
      let off : BitVec 64 := (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64
      [{ write := true, address := s.reg 2#5 + off, bytes := 8 }]
  | .Make_instruction_C (.C_LDSP (uimm, .Regidx _)) =>
      let off : BitVec 64 := (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64
      [{ write := false, address := s.reg 2#5 + off, bytes := 8 }]
  | .Make_instruction_C (.C_LD (uimm, .Cregidx rs1, _)) =>
      let r1 := match creg2reg_idx (.Cregidx rs1) with | .Regidx r => r
      let off : BitVec 64 := (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64
      [{ write := false, address := s.reg r1 + off, bytes := 8 }]
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, _, false, 8)) =>
      [{ write := false, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | .Make_instruction_S (.STORE (imm12, _, .Regidx rs1, 8)) =>
      [{ write := true, address := s.reg rs1 + imm12.signExtend 64, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) (i : instruction) : CPU :=
  let fall := cpuAdvance s (instBytes i)
  match i with
  | .Make_instruction_C (.C_ADDI16SP nzimm) =>
      cpuPut fall 2#5 (s.reg 2#5 + ((nzimm +++ 0#4).signExtend 12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SDSP (uimm, .Regidx rs2)) =>
      let off : BitVec 64 := (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64
      { fall with mem := store64Mem s.mem (s.reg 2#5 + off) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (uimm, .Regidx rd)) =>
      let off : BitVec 64 := (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64
      cpuPut fall rd (read64Mem s.mem (s.reg 2#5 + off))
  | .Make_instruction_C (.C_LD (uimm, .Cregidx rs1, .Cregidx rd)) =>
      let r1 := match creg2reg_idx (.Cregidx rs1) with | .Regidx r => r
      let r2 := match creg2reg_idx (.Cregidx rd) with | .Regidx r => r
      let off : BitVec 64 := (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64
      cpuPut fall r2 (read64Mem s.mem (s.reg r1 + off))
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut fall rd (s.reg rs2)
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut fall rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rd)) =>
      cpuPut fall rd (s.reg rd + imm.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs2)) =>
      cpuPut fall rd (s.reg rd + s.reg rs2)
  | .Make_instruction_C (.C_LUI (imm, .Regidx rd)) =>
      cpuPut fall rd (imm.signExtend 64 <<< 12)
  | .Make_instruction_U (.UTYPE (imm20, .Regidx rd, .LUI)) =>
      cpuPut fall rd ((imm20 +++ 0#12).signExtend 64)
  | .Make_instruction_U (.UTYPE (imm20, .Regidx rd, .AUIPC)) =>
      cpuPut fall rd (s.pc + (imm20 +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut fall rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut fall rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_S (.STORE (imm12, .Regidx rs2, .Regidx rs1, 8)) =>
      { fall with mem := store64Mem s.mem (s.reg rs1 + imm12.signExtend 64) (s.reg rs2) }
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SLLI)) =>
      cpuPut fall rd (s.reg rs1 <<< sh.toNat)
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut fall rd (s.reg rs1 >>> sh.toNat)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut fall rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLTU)) =>
      cpuPut fall rd (if (s.reg rs1).toNat < (s.reg rs2).toNat then 1#64 else 0#64)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm13.signExtend 64 } else fall
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BEQ)) =>
      if s.reg rs1 = s.reg rs2 then { s with pc := s.pc + imm13.signExtend 64 } else fall
  | .Make_instruction_C (.C_J imm11) =>
      { s with pc := s.pc + (imm11 +++ 0#1).signExtend 64 }
  | .Make_instruction_J (.JALR (imm12, .Regidx rs1, .Regidx rd)) =>
      cpuPut { s with pc := (s.reg rs1 + imm12.signExtend 64) &&& ~~~(1 : Addr) } rd fall.pc
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 &&& ~~~(1 : Addr) }
  | _ => fall

def mkEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, dataAccessesAt s i,
    if isCall i then
      match i with
      | .Make_instruction_J (.JALR (imm12, .Regidx rs1, _)) =>
          some ((s.reg rs1 + imm12.signExtend 64) &&& ~~~(1 : Addr))
      | _ => none
    else none⟩

inductive SailDWalk (canRead : Addr → Nat → Bool) :
    Nat → SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      isReturn i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      SailDWalk canRead 0 m s m' s' [mkEvent s i]
  | step {depth : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      (depth = 0 → isReturn i = false) →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      SailDWalk canRead (depthAfter i depth) m1 s1 m' s' evs →
      SailDWalk canRead depth m s m' s' (mkEvent s i :: evs)

private theorem SailDWalk.unique {canRead : Addr → Nat → Bool}
    {depth : Nat} {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailDWalk canRead depth m s m₁' s₁' evs₁)
    (w₂ : SailDWalk canRead depth m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hRet₁ hRun₁ hCpu₁ _ =>
    cases w₂ with
    | last _ hRun₂ hCpu₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      exact ⟨rfl, rfl, rfl⟩
    | step hNe₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd hRet₁ (Bool.eq_false_iff.mp (hNe₂ rfl))
  | step hNe₁ hRun₁ hCpu₁ _ rest₁ ih =>
    cases w₂ with
    | last hRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      exact absurd hRet₂ (Bool.eq_false_iff.mp (hNe₁ rfl))
    | step _ hRun₂ hCpu₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨rfl⟩ := Option.some.inj (EStateM.Result.ok.inj hRun₂).1
      obtain rfl := (EStateM.Result.ok.inj hRun₂).2
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, by rw [hevs]⟩

def CodePlaced (len : Nat) (fetchLen : Nat) (byteAt : Nat → BitVec 8) (base : Addr)
    (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base fetchLen ∧ base.toNat % 4 = 0 ∧
  ∀ i < len, mem (base + BitVec.ofNat 64 i) = byteAt i

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textBytes = fetchTextBytes p ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.imageRead = (∀ q, Within e.base.toNat (fetchTextBytes p) q → e.canRead q 1 = true) ∧
  (∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.execRun = SailDWalk e.canRead 0 ∧
  ∃ calleeBase : Addr, ∃ hi20 : BitVec 20, ∃ lo12 : BitVec 12,
    e.placed = CodePlaced (presetTextBytes p) (fetchTextBytes p) (linkedByte p hi20 lo12) e.base e.cpu.mem ∧
    e.calleeName calleeBase = "lantern_is_active_validator" ∧
    ((e.base + BitVec.ofNat 64 (relocOff p)) + (hi20 +++ 0#12).signExtend 64) + lo12.signExtend 64 = calleeBase ∧
    RAMWindow calleeBase calleeTextBytes ∧
    calleeBase.toNat % 4 = 0 ∧
    (∀ j < calleeTextBytes, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true) ∧
    (∀ q, Within calleeBase.toNat calleeTextBytes q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true) ∧
    (∀ i < calleeTextBytes, e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = calleeByte i)

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList (fun _ => False)
  { base with
    admissible := fun e m a =>
      Admissible (argsList a) (spec.stackBound .riscv64 m a)
        (spec.readable m a) (spec.writable m a) e m ∧
      HasCalleePreset e a.preset ∧ StackApartState (stack e) m a }

/-! ## Part 3: Generic `CodePlaced` Fetch Helpers & Per-Instruction Step Lemmas -/

private theorem addr_toNat_eq_of_fits {a n : Nat} (_hn : 0 < n) (h : Fits a n) : (addr a).toNat = a := by
  unfold Fits at h
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]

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

private theorem code_readValue_2 {len flen : Nat} {byteAt : Nat → BitVec 8} {base : Addr}
    {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced len flen byteAt base mem) {off : Nat} (hoff : off + 2 ≤ len) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = byteAt (off + 1) +++ byteAt off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]; rfl

private theorem code_readValue_4 {len flen : Nat} {byteAt : Nat → BitVec 8} {base : Addr}
    {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced len flen byteAt base mem) {off : Nat} (hoff : off + 4 ≤ len) :
    readValue mem (base + BitVec.ofNat 64 off) 4 =
      ((byteAt (off + 3) +++ byteAt (off + 2)) +++ byteAt (off + 1)) +++ byteAt off := by
  rw [readValue_four, read32Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have h2 := hpl.2.2 (off + 2) (by omega)
  have h3 := hpl.2.2 (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]; rfl

private theorem code_canReadSpan {canRead : Addr → Nat → Bool} {len : Nat}
    {base : Addr} {off d : Nat}
    (him : ∀ q, Within base.toNat len q → canRead q 1 = true)
    (hwin : RAMWindow base len) (hle : off + d ≤ len) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) d = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply him
  have hno := hwin.noWrap
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  have h64 : off + j < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_mod2_zero {base : Addr} {off len : Nat}
    (hb4 : base.toNat % 4 = 0) (hoff : off % 2 = 0)
    (hwin : RAMWindow base len) (hlt : off < len) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem rvc_pre {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    {s : CPU} {base : Addr} {offPC : Nat}
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (_hoff2 : offPC + 2 ≤ len) (hfetch4 : offPC + 4 ≤ flen) (hmod : offPC % 2 = 0) (_hle : len ≤ flen) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) :=
  ⟨hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega),
   hpc ▸ hpl.1.offset (by omega),
   fun _ => hpc ▸ hpl.1.offset hfetch4,
   fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
   fun _ => hpc ▸ code_canReadSpan him hpl.1 hfetch4⟩

private theorem base_pre {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    {s : CPU} {base : Addr} {offPC : Nat}
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hoff4 : offPC + 4 ≤ len) (hmod : offPC % 2 = 0) (hle : len ≤ flen) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) :=
  ⟨hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega),
   hpc ▸ hpl.1.offset (by omega),
   fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
   fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
   fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact code_canReadSpan him hpl.1 (by omega)⟩

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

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

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]; omega

private theorem access0_of_mod2_local {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hpc0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hpc0

private theorem signExtend_idem_le {w1 w2 w3 : Nat} (h12 : w1 ≤ w2) (hpos : 0 < w1) (x : BitVec w1) :
    (x.signExtend w2).signExtend w3 = x.signExtend w3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hi2 : i < w2
  · simp only [hi2, ↓reduceIte]
    by_cases hi1 : i < w1 <;> simp [hi1]
  · simp only [hi2, ↓reduceIte]
    have hnot1 : ¬(i < w1) := by omega
    simp only [hnot1, ↓reduceIte]
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have hsub : w2 - 1 < w2 := by omega
    by_cases hlt : w2 - 1 < w1
    · have hw : w2 - 1 = w1 - 1 := by omega
      rw [hw]
      simp [show w1 - 1 < w2 by omega, show w1 - 1 < w1 by omega, BitVec.msb_eq_getLsbD_last]
    · simp [hsub, hlt]

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src baseReg : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg baseReg + imm.signExtend 64) 8)
    (aligned : (s.reg baseReg + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx baseReg, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg baseReg + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store64Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src baseReg imm boardNext regsNext ramNext win aligned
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

private theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (imm : BitVec 12) (x d : Reg)
    (hx2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let link := (cpuAdvance s bytes).pc
    let target := s.reg x + imm.signExtend 64
    ∃ m', (retireScalar bytes (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuPut s d link with pc := target } := by
  intro link target
  let next := setNextPC m link
  have hboardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have hregsNext := agree.regs.next link
  have hlink : next.regs.get? .nextPC = some link := lookup_setNextPC m link
  have hexec := run_JALR_any next s hregsNext hboardNext imm x d link hlink hx2
  let written := writeGpr (setNextPC next target) d link
  have hnextT : written.regs.get? .nextPC = some target := by
    rw [lookup_writeGpr_nextPC (setNextPC next target) d link]
    exact lookup_setNextPC next target
  have hboardW : ScalarBoard written :=
    (hboardNext.of_system (SystemRegistersAgree.setNextPC next target)).of_system
      (SystemRegistersAgree.writeGpr _ d link)
  have hregsNT : RegistersAgree (setNextPC next target) s := hregsNext.next target
  have hregsW : RegistersAgree written (cpuPut s d link) :=
    Lantern.Proofs.RISCV64.Helpers.RegistersAgree.writeGpr hregsNT d link
  have hregsFinal : RegistersAgree (setPC written target) { cpuPut s d link with pc := target } :=
    ⟨(hregsW.setPC target).pc, (hregsW.setPC target).gprs⟩
  refine ⟨setPC written target, ?_, ?_, ⟨hregsFinal, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [next, link] at hexec ⊢
    simp only [hexec]
    change (do tick_pc (); pure true).run written = .ok true (setPC written target)
    rw [run_bind, run_tick_pc written target hnextT]
    rfl
  · exact hboardW.of_system (SystemRegistersAgree.setPC written target)
  · rw [cpuPut_mem]
    have hmem : (setPC written target).mem = m.mem := by
      dsimp only [written, next, setPC, setNextPC, writeGpr]; split <;> rfl
    exact agree.ram.of_mem_eq hmem

private theorem step_c_addi16sp {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half) (hrvc : isRVC half = true)
    (nzimm : BitVec 6)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADDI16SP nzimm)) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    let inst := instruction.Make_instruction_C (.C_ADDI16SP nzimm)
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  intro inst
  have hread2 : readValue s.mem s.pc 2 = half := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let imm12 : BitVec 12 := (nzimm +++ 0#4).signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, inst, exp, imm12]; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 2#5 (s.reg 2#5 + imm12.signExtend 64)) := by
    simpa [exp] using exec_ITYPE next s (hagree.regs.next pc') imm12 2#5 2#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp 2#5 (s.reg 2#5 + imm12.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4 half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_sdsp {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half) (hrvc : isRVC half = true)
    (uimm : BitVec 6) (rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_SDSP (uimm, .Regidx rs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin : RAMWindow (s.reg 2#5 + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64) 8)
    (hal : (s.reg 2#5 + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_C (.C_SDSP (uimm, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  intro inst
  have hread2 : readValue s.mem s.pc 2 = half := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let imm12 : BitVec 12 := zero_extend (m := 12) (uimm +++ 0b000#3)
  let exp : instruction := .Make_instruction_S (.STORE (imm12, .Regidx rs2, .Regidx 2#5, 8))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, inst, exp, imm12]; rfl
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_store_8_expanded m s hagree hboard 2 inst rs2 2#5 imm12 hwin hal hexpand
  have hag'' : StateAgrees canRead m' (cpuStep s inst) := by
    refine ⟨⟨hag'.regs.pc, hag'.regs.gprs⟩, fun p hp => ?_⟩
    rw [hag'.ram p hp]; rfl
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4 half hread2 hrvc inst hdec hret, hb', hag''⟩

private theorem step_c_ldsp {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half) (hrvc : isRVC half = true)
    (uimm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LDSP (uimm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin : RAMWindow (s.reg 2#5 + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64) 8)
    (hal : (s.reg 2#5 + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 2#5 + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64) 8 = true) :
    let inst := instruction.Make_instruction_C (.C_LDSP (uimm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  intro inst
  have hread2 : readValue s.mem s.pc 2 = half := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let imm12 : BitVec 12 := zero_extend (m := 12) (uimm +++ 0b000#3)
  let exp : instruction := .Make_instruction_L (.LOAD (imm12, .Regidx 2#5, .Regidx rd, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, inst, exp, imm12]; rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg 2#5 + imm12.signExtend 64))) := by
    exact execute_LOAD8_RAM next s 2#5 rd imm12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin hal hspan
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp rd (read64Mem s.mem (s.reg 2#5 + imm12.signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4 half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_ld {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half) (hrvc : isRVC half = true)
    (uimm : BitVec 5) (srcC dstC : cregidx) (srcReg dstReg : Reg)
    (hsrc_eq : creg2reg_idx srcC = .Regidx srcReg)
    (hdst_eq : creg2reg_idx dstC = .Regidx dstReg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LD (uimm, srcC, dstC))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin_t : RAMWindow (s.reg srcReg + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64) 8)
    (hal_t : (s.reg srcReg + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64).toNat % 8 = 0)
    (hspan_t : canReadSpan canRead (s.reg srcReg + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64) 8 = true) :
    let inst := instruction.Make_instruction_C (.C_LD (uimm, srcC, dstC))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s 2) dstReg
        (read64Mem s.mem (s.reg srcReg + (zero_extend (m := 12) (uimm +++ 0b000#3)).signExtend 64))) := by
  intro inst
  have hread2 : readValue s.mem s.pc 2 = half := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let imm12 : BitVec 12 := zero_extend (m := 12) (uimm +++ 0b000#3)
  let exp : instruction := .Make_instruction_L (.LOAD (imm12, .Regidx srcReg, .Regidx dstReg, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported inst).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, inst]; simp [hsrc_eq, hdst_eq, exp, imm12]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next dstReg (read64Mem s.mem (s.reg srcReg + imm12.signExtend 64))) := by
    exact execute_LOAD8_RAM next s srcReg dstReg imm12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin_t hal_t hspan_t
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 inst exp dstReg (read64Mem s.mem (s.reg srcReg + imm12.signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4 half hread2 hrvc inst hdec hret, hb', hag'⟩

private theorem step_c_mv {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half) (hrvc : isRVC half = true)
    (rd rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (iCmv rd rs2) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iCmv rd rs2)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCmv rd rs2)) := by
  have hread2 : readValue s.mem s.pc 2 = half := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx 0#5, .Regidx rd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCmv rd rs2)).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs2)) := by
    have he := exec_RTYPE next s (hagree.regs.next pc') rs2 0#5 rd .ADD
    have hs0 : s.reg 0#5 = 0#64 := rfl
    simpa [exp, hs0, BitVec.zero_add] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 (iCmv rd rs2) exp rd (s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4 half hread2 hrvc (iCmv rd rs2) hdec hret, hb', hag'⟩

private theorem step_c_li {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half) (hrvc : isRVC half = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (iCli imm rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iCli imm rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCli imm rd)) := by
  have hread2 : readValue s.mem s.pc 2 = half := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, .Regidx 0#5, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCli imm rd)).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next rd (imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) 0#5 rd .ADDI
    have hs0 : s.reg 0#5 = 0#64 := rfl
    have hse : (imm.signExtend 12 : BitVec 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, hs0, hse, BitVec.zero_add] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 (iCli imm rd) exp rd (imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4 half hread2 hrvc (iCli imm rd) hdec hret, hb', hag'⟩

private theorem step_c_addi {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half) (hrvc : isRVC half = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (iCaddi imm rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iCaddi imm rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCaddi imm rd)) := by
  have hread2 : readValue s.mem s.pc 2 = half := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, .Regidx rd, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCaddi imm rd)).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) rd rd .ADDI
    have hse : (imm.signExtend 12 : BitVec 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, hse] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 (iCaddi imm rd) exp rd (s.reg rd + imm.signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4 half hread2 hrvc (iCaddi imm rd) hdec hret, hb', hag'⟩

private theorem step_c_add {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : byteAt (offPC + 1) +++ byteAt offPC = half) (hrvc : isRVC half = true)
    (rd rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (iCadd rd rs2) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iCadd rd rs2)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iCadd rd rs2)) := by
  have hread2 : readValue s.mem s.pc 2 = half := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rd, .Regidx rd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (iCadd rd rs2)).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rd rd .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 (iCadd rd rs2) exp rd (s.reg rd + s.reg rs2) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4 half hread2 hrvc (iCadd rd rs2) hdec hret, hb', hag'⟩

private theorem step_c_lui1 {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (hh : byteAt (offPC + 1) +++ byteAt offPC = 0x6885#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some iClui1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iClui1) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let exp : instruction := .Make_instruction_U (.UTYPE ((1#6).signExtend 20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iClui1).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, show (((1#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x1000#64 from rfl] using
      exec_UTYPE_LUI next ((1#6).signExtend 20) 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 iClui1 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    0x6885#16 hread2 (by decide) iClui1 (dec_clui1 m hboard.bare) hret, hb', hag'⟩

private theorem step_lui80 {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = 0x000808b7#32)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some iLui80) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLui80) := by
  have hread4 : readValue s.mem s.pc 4 = 0x000808b7#32 := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; decide
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported iLui80).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x80000#64) := by
    simpa [iLui80, show ((0x00080#20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 = 0x80000#64 from rfl] using
      exec_UTYPE_LUI next 0x00080#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iLui80 17#5 0x80000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x000808b7#32 hread4 hnrvc iLui80 (dec_lui80 m hboard.bare) hret, hb', hag'⟩

private theorem step_addi {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (iAddi imm rs1 rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iAddi imm rs1 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAddi imm rs1 rd)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iAddi imm rs1 rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm.signExtend 64)) := by
    simpa [iAddi] using exec_ITYPE next s (hagree.regs.next pc') imm rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iAddi imm rs1 rd) rd (s.reg rs1 + imm.signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iAddi imm rs1 rd) hdec hret, hb', hag'⟩

private theorem step_load_base {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (baseReg dst : Reg) (targetNat : Nat)
    (hdec : (ext_decode word).run m = .ok (iLd 0#12 baseReg dst) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (htarg : s.reg baseReg = addr targetNat)
    (hfit_t : Fits targetNat 8) (hal_t : targetNat % 8 = 0)
    (hwin_t : RAMWindow (addr targetNat) 8)
    (hspan_t : canReadSpan canRead (addr targetNat) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (iLd 0#12 baseReg dst)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg baseReg))) := by
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hadd : s.reg baseReg + (0#12 : BitVec 12).signExtend 64 = s.reg baseReg := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg baseReg + (0#12 : BitVec 12).signExtend 64 = addr targetNat := by rw [hadd, htarg]
  have hal_a : (s.reg baseReg + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_t; omega : targetNat < 2 ^ 64), hal_t]
  have hexec : (executeSupported (iLd 0#12 baseReg dst)).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (read64Mem s.mem (s.reg baseReg))) := by
    rw [← hadd]
    exact execute_LOAD8_RAM next s baseReg dst 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (by rw [hea]; exact hwin_t) hal_a (by rw [hea]; exact hspan_t)
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iLd 0#12 baseReg dst) dst (read64Mem s.mem (s.reg baseReg)) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iLd 0#12 baseReg dst) hdec hret, hb', hag'⟩

private theorem step_store_base {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 12) (src baseReg : Reg)
    (hdec : (ext_decode word).run m = .ok (iSd imm src baseReg) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hwin_t : RAMWindow (s.reg baseReg + imm.signExtend 64) 8)
    (hal_t : (s.reg baseReg + imm.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iSd imm src baseReg)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iSd imm src baseReg)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard src baseReg imm hwin_t hal_t
  have hag'' : StateAgrees canRead m' (cpuStep s (iSd imm src baseReg)) := by
    refine ⟨⟨hag'.regs.pc, hag'.regs.gprs⟩, fun p hp => ?_⟩
    rw [hag'.ram p hp]; rfl
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iSd imm src baseReg) hdec hret, hb', hag''⟩

private theorem step_slli3 {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (iSlli3 rs1 rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iSlli3 rs1 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iSlli3 rs1 rd)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iSlli3 rs1 rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 <<< 3)) := by
    simpa [iSlli3] using exec_SHIFTIOP next s (hagree.regs.next pc') 3#6 rs1 rd .SLLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iSlli3 rs1 rd) rd (s.reg rs1 <<< 3) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iSlli3 rs1 rd) hdec hret, hb', hag'⟩

private theorem step_srli3 {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (iSrli3 rs1 rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iSrli3 rs1 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iSrli3 rs1 rd)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iSrli3 rs1 rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 >>> 3)) := by
    simpa [iSrli3] using exec_SHIFTIOP next s (hagree.regs.next pc') 3#6 rs1 rd .SRLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iSrli3 rs1 rd) rd (s.reg rs1 >>> 3) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iSrli3 rs1 rd) hdec hret, hb', hag'⟩

private theorem step_sub {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (rs2 rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (iSub rs2 rs1 rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iSub rs2 rs1 rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iSub rs2 rs1 rd)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (iSub rs2 rs1 rd)).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 - s.reg rs2)) := by
    simpa [iSub] using exec_RTYPE next s (hagree.regs.next pc') rs2 rs1 rd .SUB
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 (iSub rs2 rs1 rd) rd (s.reg rs1 - s.reg rs2) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iSub rs2 rs1 rd) hdec hret, hb', hag'⟩

private theorem step_sltu {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (rs2 rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLTU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    let inst := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLTU))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  intro inst
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (if (s.reg rs1).toNat < (s.reg rs2).toNat then 1#64 else 0#64)) := by
    simpa [inst] using exec_RTYPE next s (hagree.regs.next pc') rs2 rs1 rd .SLTU
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 inst rd (if (s.reg rs1).toNat < (s.reg rs2).toNat then 1#64 else 0#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc inst hdec hret, hb', hag'⟩

private theorem step_bltu {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    let inst := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  intro inst
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  let cond : Bool := decide ((s.reg rs1).toNat < (s.reg rs2).toNat)
  have halign : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1 :=
    access0_of_mod2_local (mod2_add_even hmod2 himm2)
  have hexec0 := exec_BLTU next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)).bare imm rs2 rs1 halign
  have hexec : (executeSupported inst).run next =
      .ok (.Retire_Success ()) (if cond then setNextPC next (s.pc + imm.signExtend 64) else next) := by
    simpa [inst, cond, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s hagree hboard 4 inst cond (s.pc + imm.signExtend 64) hexec
  have hstep_eq : { s with pc := if cond then s.pc + imm.signExtend 64 else fall } = cpuStep s inst := by
    simp only [inst, cpuStep, instBytes, cond, decide_eq_true_eq, fall, cpuAdvance]; split <;> rfl
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc inst hdec hret, hb', hstep_eq ▸ hag'⟩

private theorem step_beqz {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (word : BitVec 32)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = word)
    (hnrvc_w : isRVC (word.extractLsb' 0 16) = false)
    (imm : BitVec 13) (rs1 : Reg) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode word).run m = .ok (iBeqz imm rs1) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iBeqz imm rs1)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iBeqz imm rs1)) := by
  have hread4 : readValue s.mem s.pc 4 = word := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega), lo16_of_bytes32 hw]; exact hnrvc_w
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hexec0 := run_BTYPE_BEQ next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) rs1 0#5 imm himm2 hmod2
  have hz : s.reg 0#5 = 0#64 := rfl
  have hexec : (executeSupported (iBeqz imm rs1)).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg rs1 = s.reg 0#5) then setNextPC next (s.pc + imm.signExtend 64) else next) := by
    simpa [iBeqz, hz, decide_eq_true_eq] using hexec0
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 (iBeqz imm rs1) (decide (s.reg rs1 = s.reg 0#5)) (s.pc + imm.signExtend 64) hexec
  have hstep_eq : { s with pc := if decide (s.reg rs1 = s.reg 0#5) then s.pc + imm.signExtend 64 else fall } =
      cpuStep s (iBeqz imm rs1) := by
    simp only [cpuStep, instBytes, decide_eq_true_eq, fall, cpuAdvance]; split <;> rfl
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc (iBeqz imm rs1) hdec hret, hb', hstep_eq ▸ hag'⟩

private theorem step_c_j_loop {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (hh : byteAt (offPC + 1) +++ byteAt offPC = 0xbfe9#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some iCjLoop) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCjLoop) := by
  have hread2 : readValue s.mem s.pc 2 = 0xbfe9#16 := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let imm21 : BitVec 21 := (0x7ed#11 +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCjLoop).run next = .ok (.ExecuteAs exp) next := rfl
  have himm : imm21.signExtend 64 = (0x7ed#11 +++ 0#1 : BitVec 12).signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) (0x7ed#11 +++ 0#1)
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by rw [himm]; decide
  have hexec0 := run_JAL next s (hagree.regs.next pc')
    (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 0#5 imm21 pc'
    (lookup_setNextPC m pc') himm2 hmod2
  rw [himm] at hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iCjLoop exp _ hexp hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    0xbfe9#16 hread2 (by decide) iCjLoop (dec_cj_loop m hboard.bare) hret, hb', hag'⟩

private theorem step_auipc_ra {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (hi20 : BitVec 20)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = auipcWord hi20)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC) :
    ∃ m', stepScalar.run m = .ok (some (iAuipcRa hi20)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAuipcRa hi20)) := by
  have hread4 : readValue s.mem s.pc 4 = auipcWord hi20 := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    exact isRVC_of_low3 _ _ (by rw [byte0_of_bytes32 hw]; exact auipc_low_mod4 hi20)
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec := run_UTYPE_AUIPC next s (hagree.regs.next pc') 1#5 hi20
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 (iAuipcRa hi20) 1#5 (s.pc + (hi20 +++ 0#12).signExtend 64) hexec
  have hag'' : StateAgrees canRead m' (cpuStep s (iAuipcRa hi20)) := by simpa only [cpuStep, instBytes] using hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    (auipcWord hi20) hread4 hnrvc (iAuipcRa hi20) (dec_auipc m hboard.bare hi20) hret, hb', hag''⟩

private theorem step_jalr_call {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff4 : offPC + 4 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (lo12 : BitVec 12)
    (hw : ((byteAt (offPC + 3) +++ byteAt (offPC + 2)) +++ byteAt (offPC + 1)) +++ byteAt offPC = jalrWord lo12)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hTargetMod : (s.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalrCall lo12)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iJalrCall lo12)) := by
  have hread4 : readValue s.mem s.pc 4 = jalrWord lo12 := by rw [hpc]; exact (code_readValue_4 hpl hoff4).trans hw
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]
    exact isRVC_of_low3 _ _ (by rw [byte0_of_bytes32 hw]; exact jalr_low_mod4 lo12)
  obtain ⟨hmod2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff4 hmod hle
  obtain ⟨m', hret, hb', hag'⟩ := retire_jalr m s hagree hboard 4 lo12 1#5 1#5 hTargetMod
  have hMask : Sail.BitVec.update (s.reg 1#5 + lo12.signExtend 64) 0 0#1 = s.reg 1#5 + lo12.signExtend 64 :=
    sail_update_even _ hTargetMod
  have hMask2 : (s.reg 1#5 + lo12.signExtend 64) &&& ~~~(1 : Addr) = s.reg 1#5 + lo12.signExtend 64 :=
    mask1_eq_of_even _ hTargetMod
  have hcpu_eq : { cpuPut s 1#5 (cpuAdvance s 4).pc with pc := s.reg 1#5 + lo12.signExtend 64 } =
      cpuStep s (iJalrCall lo12) := by
    simp only [cpuStep, instBytes, cpuPut, writeRegCpu, hMask2]; rfl
  have hag'' : StateAgrees canRead m' (cpuStep s (iJalrCall lo12)) := hcpu_eq ▸ hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    (jalrWord lo12) hread4 hnrvc (iJalrCall lo12) (dec_jalr m hboard.bare lo12) hret, hb', hag''⟩

private theorem step_c_jr_ra {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hf4 : offPC + 4 ≤ flen) (hle : len ≤ flen) (hmod : offPC % 2 = 0)
    (hh : byteAt (offPC + 1) +++ byteAt offPC = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff2 hf4 hmod hle
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported iRet).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iRet
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard.bare) hret, hb', hag'⟩

private theorem rvc_pre_off2 {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    {s : CPU} {base : Addr} {offPC : Nat}
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (_hoff2 : offPC + 2 ≤ len) (_hle : len ≤ flen) (hmod : offPC % 2 = 0) (hodd4 : offPC % 4 = 2) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hno := hpl.1.noWrap
  have hpcNat : s.pc.toNat = base.toNat + offPC := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : offPC < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + offPC < 2 ^ 64)]
  have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hpcNat]
    rw [Int.ofNat_eq_natCast, ← Int.ofNat_tmod]
    have hm4 : (base.toNat + offPC) % 4 = 2 := by have := hpl.2.1; omega
    rw [hm4]; decide
  exact ⟨hpc ▸ pc_mod2_zero hpl.2.1 hmod hpl.1 (by omega),
    hpc ▸ hpl.1.offset (by omega),
    fun h => absurd h (by rw [hna]; decide),
    fun _ => hpc ▸ code_canReadSpan him hpl.1 (by omega),
    fun h => absurd h (by rw [hna]; decide)⟩

private theorem step_c_jr_ra_off2 {canRead : Addr → Nat → Bool} {len flen : Nat} {byteAt : Nat → BitVec 8}
    (m : SailMachine) (s : CPU) (base : Addr)
    (offPC : Nat) (hoff2 : offPC + 2 ≤ len) (hle : len ≤ flen) (hmod : offPC % 2 = 0) (hodd4 : offPC % 4 = 2)
    (hh : byteAt (offPC + 1) +++ byteAt offPC = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced len flen byteAt base s.mem)
    (him : ∀ q, Within base.toNat flen q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 offPC)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iRet) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iRet) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by rw [hpc]; exact (code_readValue_2 hpl hoff2).trans hh
  obtain ⟨hmod2, hwin2, hwin4', hmap2, hmap4⟩ := rvc_pre_off2 hpl him hpc hoff2 hle hmod hodd4
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported iRet).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 iRet
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4' hmap2 hmap4
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard.bare) hret, hb', hag'⟩

/-! ## Part 4: Concrete Byte Helpers, Prologue, Preset, Tail-Head & Epilogue -/

private theorem cpuPut_reg_ne {s : CPU} {d r : Reg} {v : Addr} (h : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; rfl
  · simp [hr0, h]

private theorem cpuPut_reg_eq {s : CPU} {d : Reg} {v : Addr} (h : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [h]

private def prolBytesList : List UInt8 :=
  [0x59, 0x71, 0x06, 0xe8, 0x26, 0xec, 0x4a, 0xf0, 0x4e, 0xf4, 0x52, 0xf8, 0x56, 0xfc, 0xda, 0xe0,
   0xde, 0xe4, 0xe2, 0xe8, 0xe6, 0xec, 0xea, 0xf0, 0xaa, 0x84, 0x2e, 0x89, 0xb2, 0x89]

private def mainPreList : List UInt8 :=
  [0xb7, 0x08, 0x08, 0x00, 0x93, 0x88, 0x08, 0x13, 0xa6, 0x98, 0x83, 0xba, 0x08, 0x00,
   0xb7, 0x08, 0x08, 0x00, 0x93, 0x88, 0x88, 0x12, 0xa6, 0x98, 0x03, 0xba, 0x08, 0x00]

private def minPreList : List UInt8 :=
  [0x85, 0x68, 0x93, 0x88, 0x08, 0x13, 0xa6, 0x98, 0x83, 0xba, 0x08, 0x00,
   0x85, 0x68, 0x93, 0x88, 0x88, 0x12, 0xa6, 0x98, 0x03, 0xba, 0x08, 0x00]

private def tailListA : List UInt8 :=
  [0x26, 0x9a, 0x83, 0xb2, 0x09, 0x00, 0x13, 0x93, 0x3a, 0x00, 0x61, 0x03, 0x63, 0xe0, 0x62, 0x00,
   0xe1, 0x42, 0x23, 0xb4, 0x59, 0x00, 0x93, 0x8b, 0x89, 0x01, 0x01, 0x4b, 0x63, 0x80, 0x0a, 0x00,
   0x52, 0x85, 0xca, 0x85, 0x0a, 0x86, 0x97, 0x00, 0x00, 0x00, 0xe7, 0x80, 0x00, 0x00, 0x82, 0x62,
   0x63, 0x80, 0x02, 0x00, 0x23, 0xb0, 0x6b, 0x01, 0xa1, 0x0b, 0x13, 0x0a, 0x0a, 0x08, 0x05, 0x0b,
   0xfd, 0x1a, 0x01, 0xa0]

private def tailListB : List UInt8 :=
  [0x93, 0x82, 0x89, 0x01, 0xb3, 0x82, 0x5b, 0x40, 0x93, 0xd2, 0x32, 0x00, 0x23, 0xb8, 0x59, 0x00,
   0x01, 0x45, 0xc2, 0x60, 0xe2, 0x64, 0x02, 0x79, 0xa2, 0x79, 0x42, 0x7a, 0xe2, 0x7a, 0x06, 0x6b,
   0xa6, 0x6b, 0x46, 0x6c, 0xe6, 0x6c, 0x06, 0x7d, 0x65, 0x61, 0x82, 0x80, 0x05, 0x45, 0xc2, 0x60,
   0xe2, 0x64, 0x02, 0x79, 0xa2, 0x79, 0x42, 0x7a, 0xe2, 0x7a, 0x06, 0x6b, 0xa6, 0x6b, 0x46, 0x6c,
   0xe6, 0x6c, 0x06, 0x7d, 0x65, 0x61, 0x82, 0x80]

private theorem prefix_lists_eq : bytes1.data.toList.take 30 = bytes0.data.toList.take 30 := rfl
private theorem tail_lists_eq : bytes1.data.toList.drop 54 = bytes0.data.toList.drop 58 := rfl
private theorem bytes0_take30_eq : bytes0.data.toList.take 30 = prolBytesList := rfl
private theorem bytes0_mainPre_eq : (bytes0.data.toList.drop 30).take 28 = mainPreList := rfl
private theorem bytes1_minPre_eq : (bytes1.data.toList.drop 30).take 24 = minPreList := rfl
private theorem bytes0_tailA_eq : (bytes0.data.toList.drop 58).take 68 = tailListA := rfl
private theorem bytes0_tailB_eq : bytes0.data.toList.drop 126 = tailListB := rfl

private theorem ba_get!_eq_list_get?_getD (b : ByteArray) (i : Nat) :
    b[i]! = (b.data.toList[i]?).getD default := by
  rw [getElem!_def]
  by_cases h : i < b.size
  · have h' : i < b.data.toList.length := by simpa using h
    simp only [getElem?_pos, h, h', Option.getD_some]
    exact (Array.getElem_toList h').symm
  · simp [getElem?_neg, h]

private theorem bytes_prefix_eq (i : Nat) (hi : i < 30) : bytes1[i]! = bytes0[i]! := by
  have h := congrArg (·[i]?) prefix_lists_eq
  simp only [List.getElem?_take, hi, ↓reduceIte] at h
  rw [ba_get!_eq_list_get?_getD, ba_get!_eq_list_get?_getD, h]

private theorem bytes_tail_eq (k : Nat) : bytes1[54 + k]! = bytes0[58 + k]! := by
  have h := congrArg (·[k]?) tail_lists_eq
  simp only [List.getElem?_drop] at h
  rw [ba_get!_eq_list_get?_getD, ba_get!_eq_list_get?_getD, h]

private theorem bytes0_prol_eq (i : Nat) (hi : i < 30) :
    bytes0[i]! = (prolBytesList[i]?).getD default := by
  have h := congrArg (·[i]?) bytes0_take30_eq
  simp only [List.getElem?_take, hi, ↓reduceIte] at h
  rw [ba_get!_eq_list_get?_getD, h]

private theorem bytes0_mainPre_eq_at (i : Nat) (hlo : 30 ≤ i) (hhi : i < 58) :
    bytes0[i]! = (mainPreList[i - 30]?).getD default := by
  have h := congrArg (·[i - 30]?) bytes0_mainPre_eq
  simp only [List.getElem?_take, show i - 30 < 28 by omega, ↓reduceIte,
    List.getElem?_drop, show 30 + (i - 30) = i by omega] at h
  rw [ba_get!_eq_list_get?_getD, h]

private theorem bytes1_minPre_eq_at (i : Nat) (hlo : 30 ≤ i) (hhi : i < 54) :
    bytes1[i]! = (minPreList[i - 30]?).getD default := by
  have h := congrArg (·[i - 30]?) bytes1_minPre_eq
  simp only [List.getElem?_take, show i - 30 < 24 by omega, ↓reduceIte,
    List.getElem?_drop, show 30 + (i - 30) = i by omega] at h
  rw [ba_get!_eq_list_get?_getD, h]

private theorem bytes0_tailA_eq_at (k : Nat) (hk : k < 68) :
    bytes0[58 + k]! = (tailListA[k]?).getD default := by
  have h := congrArg (·[k]?) bytes0_tailA_eq
  simp only [List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop] at h
  rw [ba_get!_eq_list_get?_getD, h]

private theorem bytes0_tailB_eq_at (k : Nat) (hk : 68 ≤ k) :
    bytes0[58 + k]! = (tailListB[k - 68]?).getD default := by
  have h := congrArg (·[k - 68]?) bytes0_tailB_eq
  simp only [List.getElem?_drop, show 126 + (k - 68) = 58 + k by omega] at h
  rw [ba_get!_eq_list_get?_getD, h]

private theorem within_base_add {base : Addr} {len : Nat} (hno : base.toNat + len ≤ 2 ^ 64)
    {i : Nat} (hi : i < len) : Within base.toNat len (base + BitVec.ofNat 64 i) := by
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + i < 2 ^ 64)]
  omega

private theorem linkedByte_prefix (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (i : Nat) (hi : i < 30) :
    linkedByte p hi20 lo12 i = BitVec.ofNat 8 (bytes0[i]!.toNat) := by
  cases p
  · have hno :
        ¬(pre2Off .mainnet + 12 ≤ i ∧ i < pre2Off .mainnet + 16) ∧
        ¬(loopOff .mainnet ≤ i ∧ i < loopOff .mainnet + 4) ∧
        ¬(relocOff .mainnet ≤ i ∧ i < relocOff .mainnet + 8) ∧
        ¬(loopOff .mainnet + 20 ≤ i ∧ i < loopOff .mainnet + 24) ∧
        ¬(loopOff .mainnet + 38 ≤ i ∧ i < loopOff .mainnet + 40) := by
      dsimp only [pre2Off, loopOff, relocOff]; omega
    rw [relocation_spec .mainnet hi20 lo12 i (by dsimp only [presetTextBytes]; omega)
      hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2]
    dsimp only [presetBytes]
  · have hno :
        ¬(pre2Off .minimal + 12 ≤ i ∧ i < pre2Off .minimal + 16) ∧
        ¬(loopOff .minimal ≤ i ∧ i < loopOff .minimal + 4) ∧
        ¬(relocOff .minimal ≤ i ∧ i < relocOff .minimal + 8) ∧
        ¬(loopOff .minimal + 20 ≤ i ∧ i < loopOff .minimal + 24) ∧
        ¬(loopOff .minimal + 38 ≤ i ∧ i < loopOff .minimal + 40) := by
      dsimp only [pre2Off, loopOff, relocOff]; omega
    rw [relocation_spec .minimal hi20 lo12 i (by dsimp only [presetTextBytes]; omega)
      hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2]
    dsimp only [presetBytes]; rw [bytes_prefix_eq i hi]

private theorem linkedByte_mainnet_part (hi20 : BitVec 20) (lo12 : BitVec 12)
    (i : Nat) (_hlo : 30 ≤ i) (hhi : i < 58) :
    linkedByte .mainnet hi20 lo12 i = BitVec.ofNat 8 (bytes0[i]!.toNat) := by
  have hno :
      ¬(pre2Off .mainnet + 12 ≤ i ∧ i < pre2Off .mainnet + 16) ∧
      ¬(loopOff .mainnet ≤ i ∧ i < loopOff .mainnet + 4) ∧
      ¬(relocOff .mainnet ≤ i ∧ i < relocOff .mainnet + 8) ∧
      ¬(loopOff .mainnet + 20 ≤ i ∧ i < loopOff .mainnet + 24) ∧
      ¬(loopOff .mainnet + 38 ≤ i ∧ i < loopOff .mainnet + 40) := by
    dsimp only [pre2Off, loopOff, relocOff]; omega
  rw [relocation_spec .mainnet hi20 lo12 i (by dsimp only [presetTextBytes]; omega)
    hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2]
  dsimp only [presetBytes]

private theorem linkedByte_minimal_part (hi20 : BitVec 20) (lo12 : BitVec 12)
    (i : Nat) (_hlo : 30 ≤ i) (hhi : i < 54) :
    linkedByte .minimal hi20 lo12 i = BitVec.ofNat 8 (bytes1[i]!.toNat) := by
  have hno :
      ¬(pre2Off .minimal + 12 ≤ i ∧ i < pre2Off .minimal + 16) ∧
      ¬(loopOff .minimal ≤ i ∧ i < loopOff .minimal + 4) ∧
      ¬(relocOff .minimal ≤ i ∧ i < relocOff .minimal + 8) ∧
      ¬(loopOff .minimal + 20 ≤ i ∧ i < loopOff .minimal + 24) ∧
      ¬(loopOff .minimal + 38 ≤ i ∧ i < loopOff .minimal + 40) := by
    dsimp only [pre2Off, loopOff, relocOff]; omega
  rw [relocation_spec .minimal hi20 lo12 i (by dsimp only [presetTextBytes]; omega)
    hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2]
  dsimp only [presetBytes]

private theorem linkedByte_tail_unreloc (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12)
    (k : Nat) (hk : k < 140)
    (h1 : ¬(12 ≤ k ∧ k < 16))
    (h2 : ¬(28 ≤ k ∧ k < 32))
    (h3 : ¬(38 ≤ k ∧ k < 46))
    (h4 : ¬(48 ≤ k ∧ k < 52))
    (h5 : ¬(66 ≤ k ∧ k < 68)) :
    linkedByte p hi20 lo12 (pre2Off p + k) = BitVec.ofNat 8 (bytes0[58 + k]!.toNat) := by
  cases p
  · have hno :
        ¬(pre2Off .mainnet + 12 ≤ pre2Off .mainnet + k ∧ pre2Off .mainnet + k < pre2Off .mainnet + 16) ∧
        ¬(loopOff .mainnet ≤ pre2Off .mainnet + k ∧ pre2Off .mainnet + k < loopOff .mainnet + 4) ∧
        ¬(relocOff .mainnet ≤ pre2Off .mainnet + k ∧ pre2Off .mainnet + k < relocOff .mainnet + 8) ∧
        ¬(loopOff .mainnet + 20 ≤ pre2Off .mainnet + k ∧ pre2Off .mainnet + k < loopOff .mainnet + 24) ∧
        ¬(loopOff .mainnet + 38 ≤ pre2Off .mainnet + k ∧ pre2Off .mainnet + k < loopOff .mainnet + 40) := by
      dsimp only [pre2Off, loopOff, relocOff]; omega
    rw [relocation_spec .mainnet hi20 lo12 (pre2Off .mainnet + k)
      (by dsimp only [pre2Off, presetTextBytes]; omega)
      hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2]
    dsimp only [pre2Off, presetBytes]
  · have hno :
        ¬(pre2Off .minimal + 12 ≤ pre2Off .minimal + k ∧ pre2Off .minimal + k < pre2Off .minimal + 16) ∧
        ¬(loopOff .minimal ≤ pre2Off .minimal + k ∧ pre2Off .minimal + k < loopOff .minimal + 4) ∧
        ¬(relocOff .minimal ≤ pre2Off .minimal + k ∧ pre2Off .minimal + k < relocOff .minimal + 8) ∧
        ¬(loopOff .minimal + 20 ≤ pre2Off .minimal + k ∧ pre2Off .minimal + k < loopOff .minimal + 24) ∧
        ¬(loopOff .minimal + 38 ≤ pre2Off .minimal + k ∧ pre2Off .minimal + k < loopOff .minimal + 40) := by
      dsimp only [pre2Off, loopOff, relocOff]; omega
    rw [relocation_spec .minimal hi20 lo12 (pre2Off .minimal + k)
      (by dsimp only [pre2Off, presetTextBytes]; omega)
      hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2]
    dsimp only [pre2Off, presetBytes]; rw [bytes_tail_eq k]

private theorem linkedByte_bltu100 (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    ((linkedByte p hi20 lo12 (pre2Off p + 15) +++ linkedByte p hi20 lo12 (pre2Off p + 14)) +++
     linkedByte p hi20 lo12 (pre2Off p + 13)) +++ linkedByte p hi20 lo12 (pre2Off p + 12) =
      0x0662e263#32 := by
  cases p <;>
    simp (config := {decide := true}) only [linkedByte, pre2Off, ite_false, ite_true]

private theorem linkedByte_beqz_exit (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    ((linkedByte p hi20 lo12 (loopOff p + 3) +++ linkedByte p hi20 lo12 (loopOff p + 2)) +++
     linkedByte p hi20 lo12 (loopOff p + 1)) +++ linkedByte p hi20 lo12 (loopOff p) =
      0x020a8463#32 := by
  cases p <;>
    simp (config := {decide := true}) only [linkedByte, pre2Off, loopOff, ite_false, ite_true]

private theorem linkedByte_beqz_inact (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    ((linkedByte p hi20 lo12 (loopOff p + 23) +++ linkedByte p hi20 lo12 (loopOff p + 22)) +++
     linkedByte p hi20 lo12 (loopOff p + 21)) +++ linkedByte p hi20 lo12 (loopOff p + 20) =
      0x00028563#32 := by
  cases p <;>
    simp (config := {decide := true}) only [linkedByte, pre2Off, loopOff, ite_false, ite_true]

private theorem linkedByte_cj_loop (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    linkedByte p hi20 lo12 (loopOff p + 39) +++ linkedByte p hi20 lo12 (loopOff p + 38) =
      0xbfe9#16 := by
  cases p <;>
    simp (config := {decide := true}) only [linkedByte, pre2Off, loopOff, ite_false, ite_true]

private theorem linkedByte_auipc (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    ((linkedByte p hi20 lo12 (relocOff p + 3) +++ linkedByte p hi20 lo12 (relocOff p + 2)) +++
     linkedByte p hi20 lo12 (relocOff p + 1)) +++ linkedByte p hi20 lo12 (relocOff p) =
      auipcWord hi20 := by
  cases p <;>
  · simp (config := {decide := true}) only [linkedByte, pre2Off, loopOff, relocOff, ite_false, ite_true]
    exact word32_bytes_roundtrip (auipcWord hi20)

private theorem linkedByte_jalr (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    ((linkedByte p hi20 lo12 (relocOff p + 7) +++ linkedByte p hi20 lo12 (relocOff p + 6)) +++
     linkedByte p hi20 lo12 (relocOff p + 5)) +++ linkedByte p hi20 lo12 (relocOff p + 4) =
      jalrWord lo12 := by
  cases p <;>
  · simp (config := {decide := true}) only [linkedByte, pre2Off, loopOff, relocOff, ite_false, ite_true]
    exact word32_bytes_roundtrip (jalrWord lo12)

/-! ### Common Arithmetic, Memory & Address Helpers -/

private def pubFilter (e : Env) (p : Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private def addr8 (n : Nat) : List Address :=
  (List.range 8).map fun j => addr n + BitVec.ofNat 64 j

private theorem stack_within {e : Env} (hb : e.bound = 112) {sp0 : Addr} (hsp : e.cpu.reg 2 = sp0)
    {off : Nat} (hoff : off < 112) (hlo : 112 ≤ sp0.toNat) (_hhi : sp0.toNat ≤ 2 ^ 64) :
    stack e (sp0 - 112#64 + BitVec.ofNat 64 off) := by
  show (e.cpu.reg 2).toNat - e.bound ≤ (sp0 - 112#64 + BitVec.ofNat 64 off).toNat ∧
    (sp0 - 112#64 + BitVec.ofNat 64 off).toNat < (e.cpu.reg 2).toNat
  rw [hb, hsp]
  have h1 : (sp0 - 112#64).toNat = sp0.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp [BitVec.toNat_ofNat]
  have h2 : (sp0 - 112#64 + BitVec.ofNat 64 off).toNat = sp0.toNat - 112 + off := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem within_sp1_iff_stack {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) (p : Address) :
    Within (e.cpu.reg 2#5 - 112#64).toNat 112 p ↔ stack e p := by
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hram := hAdm.stackRAM
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have h1 : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega),
      show (112#64 : Addr).toNat = 112 from rfl]
  unfold Within stack
  rw [h1, hb112, hsp2, show (e.cpu.reg 2#5).toNat - 112 + 112 = (e.cpu.reg 2#5).toNat from by omega]

private theorem store64Mem_outside_nat (mem : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (p : Address) (hnw : ¬Within a 8 p) :
    store64Mem mem (addr a) v p = mem p := by
  have hne : ∀ j < 8, p ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq; apply hnw; rw [heq]; unfold Fits at hfit; unfold Within
    rw [BitVec.toNat_add, addr_toNat_eq_of_fits (by decide) hfit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega), hne 4 (by omega),
    hne 3 (by omega), hne 2 (by omega), hne 1 (by omega),
    show p ≠ addr a from by simpa using hne 0 (by omega), ite_false]

private theorem store64Mem_outside_addr (mem : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
    (hfit : Fits base.toNat 8) (p : Address) (hnw : ¬Within base.toNat 8 p) :
    store64Mem mem base v p = mem p := by
  have hb : addr base.toNat = base := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simpa [hb] using store64Mem_outside_nat mem base.toNat v hfit p hnw

private theorem read64Mem_store64Mem_self (mem : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64)
    (hfit : Fits a.toNat 8) :
    read64Mem (store64Mem mem a v) a = v := by
  have ha : addr a.toNat = a := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hst : store64Mem mem (addr a.toNat) v = Mem.store64Mem mem (addr a.toNat) v := rfl
  rw [← ha, hst, Mem.read64Mem_eq_ofNat_u64At _ a.toNat hfit,
    Mem.u64At_store64Mem mem a.toNat v hfit,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem read64Mem_store64Mem_other (mem : Lantern.Reference.Memory) (a b : Addr) (v : BitVec 64)
    (ha : Fits a.toNat 8) (hb : Fits b.toNat 8) (hdisj : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    read64Mem (store64Mem mem a v) b = read64Mem mem b := by
  have hbyte (j : Nat) (hj : j < 8) : store64Mem mem a v (b + BitVec.ofNat 64 j) = mem (b + BitVec.ofNat 64 j) := by
    apply store64Mem_outside_addr mem a v ha
    unfold Fits at ha hb; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [read64Mem, read64Mem,
    show store64Mem mem a v b = mem b from by simpa using hbyte 0 (by omega),
    hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private theorem read64Mem_store_sp1_self {sp1 : Addr} (hsp1 : sp1.toNat + 112 ≤ 2 ^ 64)
    (mem : Lantern.Reference.Memory) (off : Nat) (hoff : off + 8 ≤ 112) (v : BitVec 64) :
    read64Mem (store64Mem mem (sp1 + BitVec.ofNat 64 off) v) (sp1 + BitVec.ofNat 64 off) = v := by
  apply read64Mem_store64Mem_self
  unfold Fits
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem read64Mem_store_sp1_ne {sp1 : Addr} (hsp1 : sp1.toNat + 112 ≤ 2 ^ 64)
    (mem : Lantern.Reference.Memory) (a b : Nat) (ha : a + 8 ≤ 112) (hb : b + 8 ≤ 112)
    (hne : a + 8 ≤ b ∨ b + 8 ≤ a) (v : BitVec 64) :
    read64Mem (store64Mem mem (sp1 + BitVec.ofNat 64 a) v) (sp1 + BitVec.ofNat 64 b) =
      read64Mem mem (sp1 + BitVec.ofNat 64 b) := by
  apply read64Mem_store64Mem_other
  · unfold Fits; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · unfold Fits; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem read64Mem_eq_ofNat_u64At (mem : Lantern.Reference.Memory) {a : Nat} (hfit : Fits a 8) :
    read64Mem mem (addr a) = BitVec.ofNat 64 (u64At mem a) :=
  Mem.read64Mem_eq_ofNat_u64At mem a hfit

private theorem holdsU64_of_store64Mem (mem : Lantern.Reference.Memory) {a : Nat} (hfit : Fits a 8)
    (v : Nat) (hv : v < 2 ^ 64) :
    HoldsU64 (store64Mem mem (addr a) (BitVec.ofNat 64 v)) a v := by
  have hst : store64Mem mem (addr a) (BitVec.ofNat 64 v) = Mem.store64Mem mem (addr a) (BitVec.ofNat 64 v) := rfl
  have h := Mem.u64At_store64Mem mem a (BitVec.ofNat 64 v) hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  rw [hst]
  exact ⟨hv, h⟩

private theorem u64At_eq_of_mem_agree (m m' : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8)
    (h : ∀ p, Within a 8 p → m' p = m p) :
    u64At m' a = u64At m a := by
  have hba (j : Nat) (hj : j < 8) : byteAt m' (a + j) = byteAt m (a + j) := by
    unfold byteAt
    rw [h]
    unfold Fits at hfit; unfold Within
    rw [show (addr (a + j)).toNat = a + j by
      simp [addr, Lantern.Reference.addr, Nat.mod_eq_of_lt (by omega : a + j < 2 ^ 64)]]
    omega
  have h0 : byteAt m' a = byteAt m a := by simpa using hba 0 (by omega)
  have h1 : byteAt m' (a + 1) = byteAt m (a + 1) := hba 1 (by omega)
  have h2 : byteAt m' (a + 1 + 1) = byteAt m (a + 1 + 1) := by
    rw [show a + 1 + 1 = a + 2 from rfl]; exact hba 2 (by omega)
  have h3 : byteAt m' (a + 1 + 1 + 1) = byteAt m (a + 1 + 1 + 1) := by
    rw [show a + 1 + 1 + 1 = a + 3 from rfl]; exact hba 3 (by omega)
  have h4 : byteAt m' (a + 1 + 1 + 1 + 1) = byteAt m (a + 1 + 1 + 1 + 1) := by
    rw [show a + 1 + 1 + 1 + 1 = a + 4 from rfl]; exact hba 4 (by omega)
  have h5 : byteAt m' (a + 1 + 1 + 1 + 1 + 1) = byteAt m (a + 1 + 1 + 1 + 1 + 1) := by
    rw [show a + 1 + 1 + 1 + 1 + 1 = a + 5 from rfl]; exact hba 5 (by omega)
  have h6 : byteAt m' (a + 1 + 1 + 1 + 1 + 1 + 1) = byteAt m (a + 1 + 1 + 1 + 1 + 1 + 1) := by
    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 = a + 6 from rfl]; exact hba 6 (by omega)
  have h7 : byteAt m' (a + 1 + 1 + 1 + 1 + 1 + 1 + 1) = byteAt m (a + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by
    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 = a + 7 from rfl]; exact hba 7 (by omega)
  simp only [u64At, readLE]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem u64At_store64Mem_outside (mem : Lantern.Reference.Memory) (a b : Nat) (v : BitVec 64)
    (ha : Fits a 8) (hb : Fits b 8) (hdisj : a + 8 ≤ b ∨ b + 8 ≤ a) :
    u64At (store64Mem mem (addr a) v) b = u64At mem b := by
  apply u64At_eq_of_mem_agree _ _ b hb
  intro p hp
  apply store64Mem_outside_nat mem a v ha
  unfold Within at hp ⊢; omega

private theorem stack_win_of_perm (e : Env) (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hSP : ∀ p, stack e p → e.canRead p 1 = true ∧ e.canWrite p 1 = true)
    (hb : e.bound = 112) {sp0 : Addr} (hsp : e.cpu.reg 2 = sp0)
    (hlo : 112 ≤ sp0.toNat) (hhi : sp0.toNat ≤ 2 ^ 64)
    (off : Nat) (hoff : off + 8 ≤ 112) :
    RAMWindow (sp0 - 112#64 + BitVec.ofNat 64 off) 8 := by
  have h1 : (sp0 - 112#64).toNat = sp0.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp [BitVec.toNat_ofNat]
  have hw0 := hCR _ (hSP _ (stack_within hb hsp (by omega : off < 112) hlo hhi)).1
  have hw7 := hCR _ (hSP _ (stack_within hb hsp (by omega : off + 7 < 112) hlo hhi)).1
  have h7 : (sp0 - 112#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 7).toNat =
      (sp0 - 112#64 + BitVec.ofNat 64 (off + 7)).toNat := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h7' : (sp0 - 112#64 + BitVec.ofNat 64 (off + 7)).toNat = sp0.toNat - 112 + (off + 7) := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ha0 : (sp0 - 112#64 + BitVec.ofNat 64 off).toNat = sp0.toNat - 112 + off := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at hw0 hw7 ⊢
  rw [h7'] at hw7
  exact ⟨hw0.1, by rw [ha0]; omega⟩

private theorem ramWindow_of_perm8 (e : Env) (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    {a : Nat} (hfit : Fits a 8) (hperm : ∀ j < 8, e.canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have hw0 := hCR _ (by simpa using hperm 0 (by omega))
  have hw7 := hCR _ (hperm 7 (by omega))
  have ha0 : (addr a).toNat = a := addr_toNat_eq_of_fits (by decide) hfit
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = a + 7 := by
    unfold Fits at hfit
    rw [BitVec.toNat_add, ha0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at hw0 hw7 ⊢
  rw [ha7] at hw7
  exact ⟨hw0.1, by rw [ha0]; omega⟩

private theorem stack_canReadSpan8 (e : Env)
    (hSP : ∀ p, stack e p → e.canRead p 1 = true ∧ e.canWrite p 1 = true)
    (hb : e.bound = 112) {sp0 : Addr} (hsp : e.cpu.reg 2 = sp0)
    (hlo : 112 ≤ sp0.toNat) (hhi : sp0.toNat ≤ 2 ^ 64)
    (off : Nat) (hoff : off + 8 ≤ 112) :
    canReadSpan e.canRead (sp0 - 112#64 + BitVec.ofNat 64 off) 8 = true := by
  apply canReadSpan_of 8
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hSP _ (stack_within hb hsp (by omega) hlo hhi)).1

private theorem stack_slot_mod8 {sp0 : Addr} (hsp8 : sp0.toNat % 8 = 0)
    (hlo : 112 ≤ sp0.toNat) (_hhi : sp0.toNat ≤ 2 ^ 64)
    (off : Nat) (hoff : off + 8 ≤ 112) (hoff8 : off % 8 = 0) :
    (sp0 - 112#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hle : (112#64 : Addr) ≤ sp0 := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega
  have h1 : (sp0 - 112#64).toNat = sp0.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le hle, show (112#64 : Addr).toNat = 112 from rfl]
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : sp0.toNat - 112 + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem dataBytes_append (e : Env) (w : Bool) (l₁ l₂ : List Event) :
    dataBytes e w (l₁ ++ l₂) = dataBytes e w l₁ ++ dataBytes e w l₂ := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem dataBytes_cons_empty {e : Env} {w : Bool} {ev : Event} {evs : List Event}
    (hacc : ev.accesses = []) :
    dataBytes e w (ev :: evs) = dataBytes e w evs := by
  simp [dataBytes, hacc]

private theorem dataBytes_single_empty {e : Env} {w : Bool} {s : CPU} {i : instruction}
    (hacc : dataAccessesAt s i = []) :
    dataBytes e w [mkEvent s i] = [] := by
  simp [dataBytes, mkEvent, hacc]

private theorem dataBytes_single_stack {e : Env} {w b : Bool} {s : CPU} {i : instruction} {p : Addr}
    (hacc : dataAccessesAt s i = [{ write := b, address := p, bytes := 8 }])
    (hst : ∀ j < 8, stack e (p + BitVec.ofNat 64 j)) :
    dataBytes e w [mkEvent s i] = [] := by
  by_cases hbw : b = w
  · subst hbw
    simp only [dataBytes, mkEvent, hacc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil, List.filter_eq_nil_iff]
    intro q hq
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨j, hj, rfl⟩
    simp [hst j hj]
  · simp [dataBytes, mkEvent, hacc, hbw]

private theorem dataBytes_single_addr8 {e : Env} {w b : Bool} {s : CPU} {i : instruction} {n : Nat}
    (hacc : dataAccessesAt s i = [{ write := b, address := addr n, bytes := 8 }]) :
    dataBytes e w [mkEvent s i] = if b == w then (addr8 n).filter (pubFilter e) else [] := by
  have hmk : (mkEvent s i).accesses = dataAccessesAt s i := rfl
  simp only [dataBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, hacc]
  cases b <;> cases w <;> rfl

private theorem dataBytes_cons_nil {e : Env} {w : Bool} {ev : Event} {evs : List Event}
    (h1 : dataBytes e w [ev] = []) (h2 : dataBytes e w evs = []) :
    dataBytes e w (ev :: evs) = [] := by
  change dataBytes e w ([ev] ++ evs) = []
  rw [dataBytes_append, h1, h2]
  rfl

private theorem dataBytes_cons_keep {e : Env} {w : Bool} {ev : Event} {evs : List Event} {res : List Addr}
    (h1 : dataBytes e w [ev] = res) (h2 : dataBytes e w evs = []) :
    dataBytes e w (ev :: evs) = res := by
  change dataBytes e w ([ev] ++ evs) = res
  rw [dataBytes_append, h1, h2, List.append_nil]

private theorem dataBytes_cons_drop {e : Env} {w : Bool} {ev : Event} {evs : List Event} {res : List Addr}
    (h1 : dataBytes e w [ev] = []) (h2 : dataBytes e w evs = res) :
    dataBytes e w (ev :: evs) = res := by
  change dataBytes e w ([ev] ++ evs) = res
  rw [dataBytes_append, h1, h2, List.nil_append]

private theorem dataBytes_cons_append {e : Env} {w : Bool} {ev : Event} {evs : List Event} {r1 r2 : List Addr}
    (h1 : dataBytes e w [ev] = r1) (h2 : dataBytes e w evs = r2) :
    dataBytes e w (ev :: evs) = r1 ++ r2 := by
  change dataBytes e w ([ev] ++ evs) = r1 ++ r2
  rw [dataBytes_append, h1, h2]

private theorem cpuStep_opaque (s : CPU) (i : instruction) : ∃ s', s' = cpuStep s i := ⟨_, rfl⟩

/-! ### Saved Stack Frame (`SavedRegs`) & `CodePlaced` Preservation -/

private def SavedRegs (mem : Lantern.Reference.Memory) (sp1 : Addr) (cpu0 : CPU) : Prop :=
  read64Mem mem (sp1 + 16#64) = cpu0.reg 1#5 ∧
  read64Mem mem (sp1 + 24#64) = cpu0.reg 9#5 ∧
  read64Mem mem (sp1 + 32#64) = cpu0.reg 18#5 ∧
  read64Mem mem (sp1 + 40#64) = cpu0.reg 19#5 ∧
  read64Mem mem (sp1 + 48#64) = cpu0.reg 20#5 ∧
  read64Mem mem (sp1 + 56#64) = cpu0.reg 21#5 ∧
  read64Mem mem (sp1 + 64#64) = cpu0.reg 22#5 ∧
  read64Mem mem (sp1 + 72#64) = cpu0.reg 23#5 ∧
  read64Mem mem (sp1 + 80#64) = cpu0.reg 24#5 ∧
  read64Mem mem (sp1 + 88#64) = cpu0.reg 25#5 ∧
  read64Mem mem (sp1 + 96#64) = cpu0.reg 26#5

private theorem savedRegs_pres_write_nat {mem : Lantern.Reference.Memory}
    {sp1 : Addr} {cpu0 : CPU} (hs : SavedRegs mem sp1 cpu0)
    (hsp1 : sp1.toNat + 112 ≤ 2 ^ 64)
    {a : Nat} (hfit : Fits a 8) (v : BitVec 64)
    (hdisj : a + 8 ≤ sp1.toNat ∨ sp1.toNat + 112 ≤ a) :
    SavedRegs (store64Mem mem (addr a) v) sp1 cpu0 := by
  have hs_slot (off : Nat) (hoff : 16 ≤ off ∧ off + 8 ≤ 104) :
      read64Mem (store64Mem mem (addr a) v) (sp1 + BitVec.ofNat 64 off) =
        read64Mem mem (sp1 + BitVec.ofNat 64 off) := by
    apply read64Mem_store64Mem_other mem (addr a) (sp1 + BitVec.ofNat 64 off) v
      (by rw [addr_toNat_eq_of_fits (by decide) hfit]; exact hfit)
    · unfold Fits
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [addr_toNat_eq_of_fits (by decide) hfit, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hs_slot 16 (by omega)] using hs.1
  · simpa [hs_slot 24 (by omega)] using hs.2.1
  · simpa [hs_slot 32 (by omega)] using hs.2.2.1
  · simpa [hs_slot 40 (by omega)] using hs.2.2.2.1
  · simpa [hs_slot 48 (by omega)] using hs.2.2.2.2.1
  · simpa [hs_slot 56 (by omega)] using hs.2.2.2.2.2.1
  · simpa [hs_slot 64 (by omega)] using hs.2.2.2.2.2.2.1
  · simpa [hs_slot 72 (by omega)] using hs.2.2.2.2.2.2.2.1
  · simpa [hs_slot 80 (by omega)] using hs.2.2.2.2.2.2.2.2.1
  · simpa [hs_slot 88 (by omega)] using hs.2.2.2.2.2.2.2.2.2.1
  · simpa [hs_slot 96 (by omega)] using hs.2.2.2.2.2.2.2.2.2.2

private theorem savedRegs_pres_write_sp1 {mem : Lantern.Reference.Memory}
    {sp1 : Addr} {cpu0 : CPU} (hs : SavedRegs mem sp1 cpu0)
    (hsp1 : sp1.toNat + 112 ≤ 2 ^ 64) (v : BitVec 64) :
    SavedRegs (store64Mem mem sp1 v) sp1 cpu0 := by
  have hs_slot (off : Nat) (hoff : 16 ≤ off ∧ off + 8 ≤ 104) :
      read64Mem (store64Mem mem sp1 v) (sp1 + BitVec.ofNat 64 off) =
        read64Mem mem (sp1 + BitVec.ofNat 64 off) := by
    apply read64Mem_store64Mem_other mem sp1 (sp1 + BitVec.ofNat 64 off) v
      (by unfold Fits; omega)
    · unfold Fits
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hs_slot 16 (by omega)] using hs.1
  · simpa [hs_slot 24 (by omega)] using hs.2.1
  · simpa [hs_slot 32 (by omega)] using hs.2.2.1
  · simpa [hs_slot 40 (by omega)] using hs.2.2.2.1
  · simpa [hs_slot 48 (by omega)] using hs.2.2.2.2.1
  · simpa [hs_slot 56 (by omega)] using hs.2.2.2.2.2.1
  · simpa [hs_slot 64 (by omega)] using hs.2.2.2.2.2.2.1
  · simpa [hs_slot 72 (by omega)] using hs.2.2.2.2.2.2.2.1
  · simpa [hs_slot 80 (by omega)] using hs.2.2.2.2.2.2.2.2.1
  · simpa [hs_slot 88 (by omega)] using hs.2.2.2.2.2.2.2.2.2.1
  · simpa [hs_slot 96 (by omega)] using hs.2.2.2.2.2.2.2.2.2.2

private theorem codePlaced_store64Mem_nonstack (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12) (mem : Lantern.Reference.Memory)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textBytes = fetchTextBytes a.preset)
    (hpl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base mem)
    (sp1 : Addr) (hsp1 : sp1 = e.cpu.reg 2#5 - 112#64) (hb : e.bound = 112)
    (hlo : 112 ≤ (e.cpu.reg 2#5).toNat) (_hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64)
    (off : Nat) (hoff : off + 8 ≤ 112) (v : BitVec 64) :
    CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base
      (store64Mem mem (sp1 + BitVec.ofNat 64 off) v) := by
  refine ⟨hpl.1, hpl.2.1, fun i hi => ?_⟩
  have hsp1_nat : sp1.toNat = (e.cpu.reg 2#5).toNat - 112 := by
    rw [hsp1, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp [BitVec.toNat_ofNat]
  have hsfit : Fits (sp1 + BitVec.ofNat 64 off).toNat 8 := by
    unfold Fits
    rw [BitVec.toNat_add, hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [store64Mem_outside_addr mem _ v hsfit]
  · exact hpl.2.2 i hi
  · intro hw
    have him : image e (e.base + BitVec.ofNat 64 i) := by
      change Within e.base.toNat e.textBytes _
      rw [htext]
      exact within_base_add (base := e.base) hpl.1.noWrap (Nat.lt_of_lt_of_le hi (presetText_le_fetchText a.preset))
    have hstk : stack e (e.base + BitVec.ofNat 64 i) := by
      show (e.cpu.reg 2).toNat - e.bound ≤ _ ∧ _ < (e.cpu.reg 2).toNat
      rw [hb, show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl]
      unfold Within at hw
      rw [BitVec.toNat_add, hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hw
      omega
    exact (hAdm.stackApart _ hstk).1 him

private theorem codePlaced_store64Mem_writable (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12) (mem : Lantern.Reference.Memory)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textBytes = fetchTextBytes a.preset)
    (hpl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base mem)
    {n : Nat} (hfit : Fits n 8) (hw : ∀ q, Within n 8 q → spec.writable m a q) (v : BitVec 64) :
    CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base
      (store64Mem mem (addr n) v) := by
  refine ⟨hpl.1, hpl.2.1, fun i hi => ?_⟩
  rw [store64Mem_outside_nat mem n v hfit]
  · exact hpl.2.2 i hi
  · intro hwn
    have him : image e (e.base + BitVec.ofNat 64 i) := by
      change Within e.base.toNat e.textBytes _
      rw [htext]
      exact within_base_add (base := e.base) hpl.1.noWrap (Nat.lt_of_lt_of_le hi (presetText_le_fetchText a.preset))
    exact hAdm.dataApart _ (hw _ hwn) him

private theorem step_c_sdsp_stack {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {hi20 : BitVec 20} {lo12 : BitVec 12}
    (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m0 : SailMachine) (s0 : CPU) (offPC : Nat) (hoff2 : offPC + 2 ≤ presetTextBytes a.preset)
    (hf4 : offPC + 4 ≤ fetchTextBytes a.preset) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : linkedByte a.preset hi20 lo12 (offPC + 1) +++ linkedByte a.preset hi20 lo12 offPC = half)
    (hrvc : isRVC half = true) (u : BitVec 6) (rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m0 = .ok (iCsdsp u rs2) m0)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base s0.mem)
    (hpc : s0.pc = e.base + BitVec.ofNat 64 offPC)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (uNat : Nat) (huNat : (zero_extend (m := 12) (u +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 uNat)
    (huBd : uNat + 8 ≤ 112) (hu8 : uNat % 8 = 0) :
    let inst := iCsdsp u rs2
    ∃ m1, stepScalar.run m0 = .ok (some inst) m1 ∧
      ScalarBoard m1 ∧ StateAgrees e.canRead m1 (cpuStep s0 inst) := by
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hAdm.stackRAM; change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by
    have hram := hAdm.stackRAM; rw [hsp2] at hram; omega
  have hsp' : s0.reg 2#5 + (zero_extend (m := 12) (u +++ 0b000#3)).signExtend 64 =
      e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 uNat := by rw [hsp, huNat]
  have hwin := stack_win_of_perm e hCR hAdm.stackPerm hb112 rfl hlo hhi uNat huBd
  have hal := stack_slot_mod8 (by have := hAdm.spAligned; rw [hsp2] at this; omega) hlo hhi uNat huBd hu8
  exact step_c_sdsp m0 s0 e.base offPC hoff2 hf4 (presetText_le_fetchText a.preset) hmod
    half hh hrvc u rs2 hdec hb0 hv0 hpl hImg hpc (hsp' ▸ hwin) (hsp' ▸ hal)

private theorem step_c_ldsp_stack {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {hi20 : BitVec 20} {lo12 : BitVec 12}
    (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m0 : SailMachine) (s0 : CPU) (offPC : Nat) (hoff2 : offPC + 2 ≤ presetTextBytes a.preset)
    (hf4 : offPC + 4 ≤ fetchTextBytes a.preset) (hmod : offPC % 2 = 0)
    (half : BitVec 16) (hh : linkedByte a.preset hi20 lo12 (offPC + 1) +++ linkedByte a.preset hi20 lo12 offPC = half)
    (hrvc : isRVC half = true) (u : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m0 = .ok (iCldsp u rd) m0)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base s0.mem)
    (hpc : s0.pc = e.base + BitVec.ofNat 64 offPC)
    (hsp : s0.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (uNat : Nat) (huNat : (zero_extend (m := 12) (u +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 uNat)
    (huBd : uNat + 8 ≤ 112) (hu8 : uNat % 8 = 0) :
    let inst := iCldsp u rd
    ∃ m1, stepScalar.run m0 = .ok (some inst) m1 ∧
      ScalarBoard m1 ∧ StateAgrees e.canRead m1 (cpuStep s0 inst) := by
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hAdm.stackRAM; change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by
    have hram := hAdm.stackRAM; rw [hsp2] at hram; omega
  have hsp' : s0.reg 2#5 + (zero_extend (m := 12) (u +++ 0b000#3)).signExtend 64 =
      e.cpu.reg 2#5 - 112#64 + BitVec.ofNat 64 uNat := by rw [hsp, huNat]
  have hwin := stack_win_of_perm e hCR hAdm.stackPerm hb112 rfl hlo hhi uNat huBd
  have hal := stack_slot_mod8 (by have := hAdm.spAligned; rw [hsp2] at this; omega) hlo hhi uNat huBd hu8
  have hspan := stack_canReadSpan8 e hAdm.stackPerm hb112 rfl hlo hhi uNat huBd
  exact step_c_ldsp m0 s0 e.base offPC hoff2 hf4 (presetText_le_fetchText a.preset) hmod
    half hh hrvc u rd hdec hb0 hv0 hpl hImg hpc (hsp' ▸ hwin) (hsp' ▸ hal) (hsp' ▸ hspan)

private theorem dataBytes_cons_split {e : Env} {w : Bool} {ev : Event} {evs : List Event} :
    dataBytes e w (ev :: evs) = dataBytes e w [ev] ++ dataBytes e w evs :=
  dataBytes_append e w [ev] evs

private def SavedRegs6 (mem : Lantern.Reference.Memory) (sp1 : Addr) (cpu0 : CPU) : Prop :=
  read64Mem mem (sp1 + 16#64) = cpu0.reg 1#5 ∧
  read64Mem mem (sp1 + 24#64) = cpu0.reg 9#5 ∧
  read64Mem mem (sp1 + 32#64) = cpu0.reg 18#5 ∧
  read64Mem mem (sp1 + 40#64) = cpu0.reg 19#5 ∧
  read64Mem mem (sp1 + 48#64) = cpu0.reg 20#5 ∧
  read64Mem mem (sp1 + 56#64) = cpu0.reg 21#5

private theorem savedRegs6_pres_write {mem : Lantern.Reference.Memory}
    {sp1 : Addr} {cpu0 : CPU} (hs : SavedRegs6 mem sp1 cpu0)
    (hsp1 : sp1.toNat + 112 ≤ 2 ^ 64)
    {off : Nat} (hoff : 64 ≤ off ∧ off + 8 ≤ 112) (v : BitVec 64) :
    SavedRegs6 (store64Mem mem (sp1 + BitVec.ofNat 64 off) v) sp1 cpu0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read64Mem_store_sp1_ne hsp1 _ off 16 (by omega) (by omega) (by omega)]; exact hs.1
  · rw [read64Mem_store_sp1_ne hsp1 _ off 24 (by omega) (by omega) (by omega)]; exact hs.2.1
  · rw [read64Mem_store_sp1_ne hsp1 _ off 32 (by omega) (by omega) (by omega)]; exact hs.2.2.1
  · rw [read64Mem_store_sp1_ne hsp1 _ off 40 (by omega) (by omega) (by omega)]; exact hs.2.2.2.1
  · rw [read64Mem_store_sp1_ne hsp1 _ off 48 (by omega) (by omega) (by omega)]; exact hs.2.2.2.2.1
  · rw [read64Mem_store_sp1_ne hsp1 _ off 56 (by omega) (by omega) (by omega)]; exact hs.2.2.2.2.2

private theorem eval_prol_1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (_hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hpl0 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base e.cpu.mem) :
    let sp1 := e.cpu.reg 2#5 - 112#64
    ∃ m7 s7 evs,
      ScalarBoard m7 ∧ StateAgrees e.canRead m7 s7 ∧
      s7.pc = e.base + 14#64 ∧
      s7.reg 2#5 = sp1 ∧
      (∀ r, r ≠ 2#5 → s7.reg r = e.cpu.reg r) ∧
      SavedRegs6 s7.mem sp1 e.cpu ∧
      (∀ p, ¬stack e p → s7.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base s7.mem ∧
      evs.length = 7 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m7 s7 mEnd sEnd evTail →
        SailDWalk e.canRead 0 e.sail e.cpu mEnd sEnd (evs ++ evTail)) := by
  intro sp1
  have hText := hFix.1
  have hOff := hFix.2.1
  let sp1 := e.cpu.reg 2#5 - 112#64
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hPreLen : ∀ k, k ≤ 30 → k ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp only [presetTextBytes] <;> intro k hk <;> omega
  have hPreFetch : ∀ k, k ≤ 30 → k + 4 ≤ fetchTextBytes a.preset := by
    cases a.preset <;> dsimp only [fetchTextBytes, presetTextBytes] <;> intro k hk <;> omega
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hAdm.stackRAM; change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by
    have hram := hAdm.stackRAM; rw [hsp2] at hram; omega
  have hsp1_nat : sp1.toNat = (e.cpu.reg 2#5).toNat - 112 := by
    dsimp only [sp1]; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hsp1_hi : sp1.toNat + 112 ≤ 2 ^ 64 := by omega
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hByte2 (off : Nat) (hoff : off + 2 ≤ 30) :
      linkedByte a.preset hi20 lo12 (off + 1) +++ linkedByte a.preset hi20 lo12 off =
        BitVec.ofNat 8 (((prolBytesList[off + 1]?).getD default).toNat) +++
          BitVec.ofNat 8 (((prolBytesList[off]?).getD default).toNat) := by
    rw [linkedByte_prefix _ _ _ (off + 1) (by omega), linkedByte_prefix _ _ _ off (by omega),
      bytes0_prol_eq (off + 1) (by omega), bytes0_prol_eq off (by omega)]
  have hb0 : ScalarBoard e.sail := hFix.2.2.1 ▸ hAdm.board
  have hv0 : StateAgrees e.canRead e.sail e.cpu := hFix.2.2.2.1 ▸ hAdm.view
  -- 0x00: c.addi16sp sp, -112
  obtain ⟨m1, hs0, hb1, hv1'⟩ := step_c_addi16sp e.sail e.cpu e.base 0 (hPreLen 2 (by omega))
    (hPreFetch 0 (by omega)) (presetText_le_fetchText a.preset) (by decide)
    0x7159#16 (by rw [hByte2 0 (by omega)]; decide) (by decide) 0x39#6
    (dec_c_addi16sp_neg e.sail hb0.bare) hb0 hv0 hpl0 hImg hPc0
  obtain ⟨s1, hs1_eq⟩ := cpuStep_opaque e.cpu iCaddi16spNeg
  have hv1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hv1'
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hPc0]
  have hs1_sp : s1.reg 2#5 = sp1 := by
    have himm : ((0x39#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64 = -112#64 := by decide
    rw [hs1_eq]
    change (cpuPut (cpuAdvance e.cpu (instBytes iCaddi16spNeg)) 2#5
      (e.cpu.reg 2#5 + ((0x39#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64)).reg 2#5 = sp1
    rw [cpuPut_reg_eq (by decide), himm]
    dsimp only [sp1]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]; simp [cpuStep, cpuAdvance_mem, cpuPut_mem]
  -- 0x02..0x16: 11 c.sdsp
  obtain ⟨m2, hs1, hb2, hv2'⟩ := step_c_sdsp_stack hFix hAdm m1 s1 2 (hPreLen 4 (by omega))
    (hPreFetch 2 (by omega)) (by decide) 0xe806#16 (by rw [hByte2 2 (by omega)]; decide) (by decide)
    2#6 1#5 (dec_sdsp_2 m1 hb1.bare) hb1 hv1 (hs1_mem ▸ hpl0) hs1_pc hs1_sp 16 (by decide) (by omega) (by decide)
  obtain ⟨s2, hs2_eq⟩ := cpuStep_opaque s1 (iCsdsp 2#6 1#5)
  have hv2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hv2'
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs1_pc, BitVec.add_assoc]
  have hs2_sp : s2.reg 2#5 = sp1 := by rw [hs2_eq]; exact hs1_sp
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_eq]; change (cpuPut _ 2#5 _).reg 1#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
  have hM2 : s2.mem = store64Mem e.cpu.mem (sp1 + BitVec.ofNat 64 16) (e.cpu.reg 1#5) := by
    rw [hs2_eq]
    change store64Mem s1.mem (s1.reg 2#5 + (zero_extend (m := 12) (2#6 +++ 0b000#3)).signExtend 64) (s1.reg 1#5) = _
    rw [hs1_sp, hs1_mem, hs1_1, show (zero_extend (m := 12) (2#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 16 by decide]
  have hs2_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s2.mem :=
    hM2 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 e.cpu.mem hAdm hText
      hpl0 sp1 rfl hb112 hlo hhi 16 (by omega) (e.cpu.reg 1#5)
  obtain ⟨m3, hs2, hb3, hv3'⟩ := step_c_sdsp_stack hFix hAdm m2 s2 4 (hPreLen 6 (by omega))
    (hPreFetch 4 (by omega)) (by decide) 0xec26#16 (by rw [hByte2 4 (by omega)]; decide) (by decide)
    3#6 9#5 (dec_sdsp_3 m2 hb2.bare) hb2 hv2 hs2_pl hs2_pc hs2_sp 24 (by decide) (by omega) (by decide)
  obtain ⟨s3, hs3_eq⟩ := cpuStep_opaque s2 (iCsdsp 3#6 9#5)
  have hv3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hv3'
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs2_pc, BitVec.add_assoc]
  have hs3_sp : s3.reg 2#5 = sp1 := by rw [hs3_eq]; exact hs2_sp
  have hs2_9 : s2.reg 9#5 = e.cpu.reg 9#5 := by
    rw [hs2_eq, show (cpuStep s1 (iCsdsp 2#6 1#5)).reg 9#5 = s1.reg 9#5 from rfl, hs1_eq,
      show cpuStep e.cpu iCaddi16spNeg = cpuPut (cpuAdvance e.cpu 2) 2#5
        (e.cpu.reg 2#5 + ((57#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
      cpuPut_reg_ne (by decide), cpuAdvance_reg]
  have hM3 : s3.mem = store64Mem s2.mem (sp1 + BitVec.ofNat 64 24) (e.cpu.reg 9#5) := by
    rw [hs3_eq]
    change store64Mem s2.mem (s2.reg 2#5 + (zero_extend (m := 12) (3#6 +++ 0b000#3)).signExtend 64) (s2.reg 9#5) = _
    rw [hs2_sp, hs2_9, show (zero_extend (m := 12) (3#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 24 by decide]
  have hs3_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s3.mem :=
    hM3 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s2.mem hAdm hText hs2_pl sp1 rfl
      hb112 hlo hhi 24 (by omega) (e.cpu.reg 9#5)
  obtain ⟨m4, hs3, hb4, hv4'⟩ := step_c_sdsp_stack hFix hAdm m3 s3 6 (hPreLen 8 (by omega))
    (hPreFetch 6 (by omega)) (by decide) 0xf04a#16 (by rw [hByte2 6 (by omega)]; decide) (by decide)
    4#6 18#5 (dec_sdsp_4 m3 hb3.bare) hb3 hv3 hs3_pl hs3_pc hs3_sp 32 (by decide) (by omega) (by decide)
  obtain ⟨s4, hs4_eq⟩ := cpuStep_opaque s3 (iCsdsp 4#6 18#5)
  have hv4 : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hv4'
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs3_pc, BitVec.add_assoc]
  have hs4_sp : s4.reg 2#5 = sp1 := by rw [hs4_eq]; exact hs3_sp
  have hs3_18 : s3.reg 18#5 = e.cpu.reg 18#5 := by
    rw [hs3_eq, show (cpuStep s2 (iCsdsp 3#6 9#5)).reg 18#5 = s2.reg 18#5 from rfl,
      hs2_eq, show (cpuStep s1 (iCsdsp 2#6 1#5)).reg 18#5 = s1.reg 18#5 from rfl, hs1_eq,
      show cpuStep e.cpu iCaddi16spNeg = cpuPut (cpuAdvance e.cpu 2) 2#5
        (e.cpu.reg 2#5 + ((57#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
      cpuPut_reg_ne (by decide), cpuAdvance_reg]
  have hM4 : s4.mem = store64Mem s3.mem (sp1 + BitVec.ofNat 64 32) (e.cpu.reg 18#5) := by
    rw [hs4_eq]
    change store64Mem s3.mem (s3.reg 2#5 + (zero_extend (m := 12) (4#6 +++ 0b000#3)).signExtend 64) (s3.reg 18#5) = _
    rw [hs3_sp, hs3_18, show (zero_extend (m := 12) (4#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 32 by decide]
  have hs4_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s4.mem :=
    hM4 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s3.mem hAdm hText hs3_pl sp1 rfl
      hb112 hlo hhi 32 (by omega) (e.cpu.reg 18#5)
  obtain ⟨m5, hs4, hb5, hv5'⟩ := step_c_sdsp_stack hFix hAdm m4 s4 8 (hPreLen 10 (by omega))
    (hPreFetch 8 (by omega)) (by decide) 0xf44e#16 (by rw [hByte2 8 (by omega)]; decide) (by decide)
    5#6 19#5 (dec_sdsp_5 m4 hb4.bare) hb4 hv4 hs4_pl hs4_pc hs4_sp 40 (by decide) (by omega) (by decide)
  obtain ⟨s5, hs5_eq⟩ := cpuStep_opaque s4 (iCsdsp 5#6 19#5)
  have hv5 : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hv5'
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 10 := by
    rw [hs5_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs4_pc, BitVec.add_assoc]
  have hs5_sp : s5.reg 2#5 = sp1 := by rw [hs5_eq]; exact hs4_sp
  have hs4_19 : s4.reg 19#5 = e.cpu.reg 19#5 := by
    rw [hs4_eq, show (cpuStep s3 (iCsdsp 4#6 18#5)).reg 19#5 = s3.reg 19#5 from rfl,
      hs3_eq, show (cpuStep s2 (iCsdsp 3#6 9#5)).reg 19#5 = s2.reg 19#5 from rfl,
      hs2_eq, show (cpuStep s1 (iCsdsp 2#6 1#5)).reg 19#5 = s1.reg 19#5 from rfl, hs1_eq,
      show cpuStep e.cpu iCaddi16spNeg = cpuPut (cpuAdvance e.cpu 2) 2#5
        (e.cpu.reg 2#5 + ((57#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
      cpuPut_reg_ne (by decide), cpuAdvance_reg]
  have hM5 : s5.mem = store64Mem s4.mem (sp1 + BitVec.ofNat 64 40) (e.cpu.reg 19#5) := by
    rw [hs5_eq]
    change store64Mem s4.mem (s4.reg 2#5 + (zero_extend (m := 12) (5#6 +++ 0b000#3)).signExtend 64) (s4.reg 19#5) = _
    rw [hs4_sp, hs4_19, show (zero_extend (m := 12) (5#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 40 by decide]
  have hs5_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s5.mem :=
    hM5 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s4.mem hAdm hText hs4_pl sp1 rfl
      hb112 hlo hhi 40 (by omega) (e.cpu.reg 19#5)
  obtain ⟨m6, hs5, hb6, hv6'⟩ := step_c_sdsp_stack hFix hAdm m5 s5 10 (hPreLen 12 (by omega))
    (hPreFetch 10 (by omega)) (by decide) 0xf852#16 (by rw [hByte2 10 (by omega)]; decide) (by decide)
    6#6 20#5 (dec_sdsp_6 m5 hb5.bare) hb5 hv5 hs5_pl hs5_pc hs5_sp 48 (by decide) (by omega) (by decide)
  obtain ⟨s6, hs6_eq⟩ := cpuStep_opaque s5 (iCsdsp 6#6 20#5)
  have hv6 : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hv6'
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs6_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs5_pc, BitVec.add_assoc]
  have hs6_sp : s6.reg 2#5 = sp1 := by rw [hs6_eq]; exact hs5_sp
  have hs5_20 : s5.reg 20#5 = e.cpu.reg 20#5 := by
    rw [hs5_eq, show (cpuStep s4 (iCsdsp 5#6 19#5)).reg 20#5 = s4.reg 20#5 from rfl,
      hs4_eq, show (cpuStep s3 (iCsdsp 4#6 18#5)).reg 20#5 = s3.reg 20#5 from rfl,
      hs3_eq, show (cpuStep s2 (iCsdsp 3#6 9#5)).reg 20#5 = s2.reg 20#5 from rfl,
      hs2_eq, show (cpuStep s1 (iCsdsp 2#6 1#5)).reg 20#5 = s1.reg 20#5 from rfl, hs1_eq,
      show cpuStep e.cpu iCaddi16spNeg = cpuPut (cpuAdvance e.cpu 2) 2#5
        (e.cpu.reg 2#5 + ((57#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
      cpuPut_reg_ne (by decide), cpuAdvance_reg]
  have hM6 : s6.mem = store64Mem s5.mem (sp1 + BitVec.ofNat 64 48) (e.cpu.reg 20#5) := by
    rw [hs6_eq]
    change store64Mem s5.mem (s5.reg 2#5 + (zero_extend (m := 12) (6#6 +++ 0b000#3)).signExtend 64) (s5.reg 20#5) = _
    rw [hs5_sp, hs5_20, show (zero_extend (m := 12) (6#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 48 by decide]
  have hs6_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s6.mem :=
    hM6 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s5.mem hAdm hText hs5_pl sp1 rfl
      hb112 hlo hhi 48 (by omega) (e.cpu.reg 20#5)
  obtain ⟨m7, hs6, hb7, hv7'⟩ := step_c_sdsp_stack hFix hAdm m6 s6 12 (hPreLen 14 (by omega))
    (hPreFetch 12 (by omega)) (by decide) 0xfc56#16 (by rw [hByte2 12 (by omega)]; decide) (by decide)
    7#6 21#5 (dec_sdsp_7 m6 hb6.bare) hb6 hv6 hs6_pl hs6_pc hs6_sp 56 (by decide) (by omega) (by decide)
  obtain ⟨s7, hs7_eq⟩ := cpuStep_opaque s6 (iCsdsp 7#6 21#5)
  have hv7 : StateAgrees e.canRead m7 s7 := hs7_eq ▸ hv7'
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs7_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs6_pc, BitVec.add_assoc]
  have hs7_sp : s7.reg 2#5 = sp1 := by rw [hs7_eq]; exact hs6_sp
  have hs6_21 : s6.reg 21#5 = e.cpu.reg 21#5 := by
    rw [hs6_eq, show (cpuStep s5 (iCsdsp 6#6 20#5)).reg 21#5 = s5.reg 21#5 from rfl,
      hs5_eq, show (cpuStep s4 (iCsdsp 5#6 19#5)).reg 21#5 = s4.reg 21#5 from rfl,
      hs4_eq, show (cpuStep s3 (iCsdsp 4#6 18#5)).reg 21#5 = s3.reg 21#5 from rfl,
      hs3_eq, show (cpuStep s2 (iCsdsp 3#6 9#5)).reg 21#5 = s2.reg 21#5 from rfl,
      hs2_eq, show (cpuStep s1 (iCsdsp 2#6 1#5)).reg 21#5 = s1.reg 21#5 from rfl, hs1_eq,
      show cpuStep e.cpu iCaddi16spNeg = cpuPut (cpuAdvance e.cpu 2) 2#5
        (e.cpu.reg 2#5 + ((57#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
      cpuPut_reg_ne (by decide), cpuAdvance_reg]
  have hM7 : s7.mem = store64Mem s6.mem (sp1 + BitVec.ofNat 64 56) (e.cpu.reg 21#5) := by
    rw [hs7_eq]
    change store64Mem s6.mem (s6.reg 2#5 + (zero_extend (m := 12) (7#6 +++ 0b000#3)).signExtend 64) (s6.reg 21#5) = _
    rw [hs6_sp, hs6_21, show (zero_extend (m := 12) (7#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 56 by decide]
  have hs7_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s7.mem :=
    hM7 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s6.mem hAdm hText hs6_pl sp1 rfl
      hb112 hlo hhi 56 (by omega) (e.cpu.reg 21#5)
  have hs7_reg : ∀ r, r ≠ 2#5 → s7.reg r = e.cpu.reg r := fun r hr => by
    rw [hs7_eq, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    change (cpuPut (cpuAdvance e.cpu (instBytes iCaddi16spNeg)) 2#5 _).reg r = e.cpu.reg r
    rw [cpuPut_reg_ne hr, cpuAdvance_reg]
  have hs7_saved6 : SavedRegs6 s7.mem sp1 e.cpu := by
    rw [hM7, hM6, hM5, hM4, hM3, hM2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 56 16 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 48 16 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 40 16 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 32 16 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 24 16 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 16 (by omega) _
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 56 24 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 48 24 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 40 24 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 32 24 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 24 (by omega) _
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 56 32 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 48 32 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 40 32 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 32 (by omega) _
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 56 40 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 48 40 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 40 (by omega) _
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 56 48 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 48 (by omega) _
    · exact read64Mem_store_sp1_self hsp1_hi _ 56 (by omega) _
  have hSlotFit (off : Nat) (hoff : off + 8 ≤ 112) : Fits (sp1 + BitVec.ofNat 64 off).toNat 8 := by
    unfold Fits; rw [BitVec.toNat_add, hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hs7_out : ∀ p, ¬stack e p → s7.mem p = e.cpu.mem p := by
    intro p hns
    have hp := mt (within_sp1_iff_stack hAdm p).mp hns
    rw [show (e.cpu.reg 2#5 - 112#64).toNat = sp1.toNat from rfl, hsp1_nat] at hp
    have hout (off : Nat) (hoff : off + 8 ≤ 112) : ¬Within (sp1 + BitVec.ofNat 64 off).toNat 8 p := by
      unfold Within at hp ⊢
      rw [BitVec.toNat_add, hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hM7, hM6, hM5, hM4, hM3, hM2,
      store64Mem_outside_addr _ _ _ (hSlotFit 56 (by omega)) p (hout 56 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 48 (by omega)) p (hout 48 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 40 (by omega)) p (hout 40 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 32 (by omega)) p (hout 32 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 24 (by omega)) p (hout 24 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 16 (by omega)) p (hout 16 (by omega))]
  let evs : List Event :=
    [mkEvent e.cpu iCaddi16spNeg,
     mkEvent s1 (iCsdsp 2#6 1#5), mkEvent s2 (iCsdsp 3#6 9#5), mkEvent s3 (iCsdsp 4#6 18#5),
     mkEvent s4 (iCsdsp 5#6 19#5), mkEvent s5 (iCsdsp 6#6 20#5), mkEvent s6 (iCsdsp 7#6 21#5)]
  have hsd_acc (sk : CPU) (u : BitVec 6) (rs2 : Reg) (uNat : Nat)
      (hsk_sp : sk.reg 2#5 = sp1)
      (huNat : (zero_extend (m := 12) (u +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 uNat)
      (huBd : uNat + 8 ≤ 112) (w : Bool) :
      dataBytes e w [mkEvent sk (iCsdsp u rs2)] = [] := by
    apply dataBytes_single_stack (b := true) (p := sp1 + BitVec.ofNat 64 uNat)
    · simp [dataAccessesAt, hsk_sp, huNat]
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stack_within hb112 rfl (by omega) hlo hhi
  have hdb (w : Bool) : dataBytes e w evs = [] := by
    dsimp only [evs]
    exact dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt e.cpu iCaddi16spNeg = [] by rfl))
      (dataBytes_cons_nil (hsd_acc s1 2#6 1#5 16 hs1_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hsd_acc s2 3#6 9#5 24 hs2_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hsd_acc s3 4#6 18#5 32 hs3_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hsd_acc s4 5#6 19#5 40 hs4_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hsd_acc s5 6#6 20#5 48 hs5_sp (by decide) (by omega) w)
      (hsd_acc s6 7#6 21#5 56 hs6_sp (by decide) (by omega) w))))))
  have hsp_sub112 : (e.cpu.reg 2 - sp1).toNat ≤ 112 := by
    have heq : e.cpu.reg 2 - sp1 = 112#64 := by
      dsimp only [sp1]; rw [hsp2]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega), hsp1_nat]
      simp [BitVec.toNat_ofNat]; omega
    rw [heq]; decide
  refine ⟨m7, s7, evs, hb7, hv7, hs7_pc, hs7_sp, hs7_reg, hs7_saved6, hs7_out, hs7_pl, rfl, ?_, ?_, hdb false, hdb true, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (e.cpu.reg 2 - e.cpu.reg 2#5).toNat ≤ 112
      rw [show e.cpu.reg 2 = e.cpu.reg 2#5 from rfl, BitVec.sub_self]; decide
    · change (e.cpu.reg 2 - s1.reg 2#5).toNat ≤ 112; rw [hs1_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s2.reg 2#5).toNat ≤ 112; rw [hs2_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s3.reg 2#5).toNat ≤ 112; rw [hs3_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s4.reg 2#5).toNat ≤ 112; rw [hs4_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s5.reg 2#5).toNat ≤ 112; rw [hs5_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s6.reg 2#5).toNat ≤ 112; rw [hs6_sp]; exact hsp_sub112
  · intro mEnd sEnd evTail hTail
    exact .step (fun _ => rfl) hs0 hs1_eq hv1
      (.step (fun _ => rfl) hs1 hs2_eq hv2
      (.step (fun _ => rfl) hs2 hs3_eq hv3
      (.step (fun _ => rfl) hs3 hs4_eq hv4
      (.step (fun _ => rfl) hs4 hs5_eq hv5
      (.step (fun _ => rfl) hs5 hs6_eq hv6
      (.step (fun _ => rfl) hs6 hs7_eq hv7 hTail))))))

private theorem eval_prol_2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (_hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m7 : SailMachine) (s7 : CPU)
    (hb7 : ScalarBoard m7) (hv7 : StateAgrees e.canRead m7 s7)
    (hs7_pc : s7.pc = e.base + 14#64) (hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hs7_reg : ∀ r, r ≠ 2#5 → s7.reg r = e.cpu.reg r)
    (hs7_saved6 : SavedRegs6 s7.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hs7_out : ∀ p, ¬stack e p → s7.mem p = e.cpu.mem p)
    (hs7_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s7.mem) :
    let sp1 := e.cpu.reg 2#5 - 112#64
    ∃ m15 s15 evs,
      ScalarBoard m15 ∧ StateAgrees e.canRead m15 s15 ∧
      s15.pc = e.base + 30#64 ∧
      s15.reg 2#5 = sp1 ∧
      s15.reg 9#5 = addr a.state ∧
      s15.reg 18#5 = addr a.epoch ∧
      s15.reg 19#5 = addr a.out ∧
      s15.reg 8#5 = e.cpu.reg 8#5 ∧
      s15.reg 27#5 = e.cpu.reg 27#5 ∧
      (s15.reg 3#5 = e.cpu.reg 3#5 ∧ s15.reg 4#5 = e.cpu.reg 4#5) ∧
      SavedRegs s15.mem sp1 e.cpu ∧
      (∀ p, ¬stack e p → s15.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base s15.mem ∧
      evs.length = 8 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m15 s15 mEnd sEnd evTail →
        SailDWalk e.canRead 0 m7 s7 mEnd sEnd (evs ++ evTail)) := by
  intro sp1
  have hText := hFix.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hPreLen : ∀ k, k ≤ 30 → k ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp only [presetTextBytes] <;> intro k hk <;> omega
  have hPreFetch : ∀ k, k ≤ 30 → k + 4 ≤ fetchTextBytes a.preset := by
    cases a.preset <;> dsimp only [fetchTextBytes, presetTextBytes] <;> intro k hk <;> omega
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hAdm.stackRAM; change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by
    have hram := hAdm.stackRAM; rw [hsp2] at hram; omega
  have hsp1_nat : sp1.toNat = (e.cpu.reg 2#5).toNat - 112 := by
    dsimp only [sp1]; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hsp1_hi : sp1.toNat + 112 ≤ 2 ^ 64 := by omega
  have hByte2 (off : Nat) (hoff : off + 2 ≤ 30) :
      linkedByte a.preset hi20 lo12 (off + 1) +++ linkedByte a.preset hi20 lo12 off =
        BitVec.ofNat 8 (((prolBytesList[off + 1]?).getD default).toNat) +++
          BitVec.ofNat 8 (((prolBytesList[off]?).getD default).toNat) := by
    rw [linkedByte_prefix _ _ _ (off + 1) (by omega), linkedByte_prefix _ _ _ off (by omega),
      bytes0_prol_eq (off + 1) (by omega), bytes0_prol_eq off (by omega)]
  obtain ⟨m8, hs7, hb8, hv8'⟩ := step_c_sdsp_stack hFix hAdm m7 s7 14 (hPreLen 16 (by omega))
    (hPreFetch 14 (by omega)) (by decide) 0xe0da#16 (by rw [hByte2 14 (by omega)]; decide) (by decide)
    8#6 22#5 (dec_sdsp_8 m7 hb7.bare) hb7 hv7 hs7_pl hs7_pc hs7_sp 64 (by decide) (by omega) (by decide)
  obtain ⟨s8, hs8_eq⟩ := cpuStep_opaque s7 (iCsdsp 8#6 22#5)
  have hv8 : StateAgrees e.canRead m8 s8 := hs8_eq ▸ hv8'
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs8_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs7_pc, BitVec.add_assoc]
  have hs8_sp : s8.reg 2#5 = sp1 := by rw [hs8_eq]; exact hs7_sp
  have hM8 : s8.mem = store64Mem s7.mem (sp1 + BitVec.ofNat 64 64) (e.cpu.reg 22#5) := by
    rw [hs8_eq]
    change store64Mem s7.mem (s7.reg 2#5 + (zero_extend (m := 12) (8#6 +++ 0b000#3)).signExtend 64) (s7.reg 22#5) = _
    rw [hs7_sp, hs7_reg 22#5 (by decide), show (zero_extend (m := 12) (8#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 64 by decide]
  have hs8_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s8.mem :=
    hM8 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s7.mem hAdm hText hs7_pl sp1 rfl
      hb112 hlo hhi 64 (by omega) (e.cpu.reg 22#5)
  obtain ⟨m9, hs8, hb9, hv9'⟩ := step_c_sdsp_stack hFix hAdm m8 s8 16 (hPreLen 18 (by omega))
    (hPreFetch 16 (by omega)) (by decide) 0xe4de#16 (by rw [hByte2 16 (by omega)]; decide) (by decide)
    9#6 23#5 (dec_sdsp_9 m8 hb8.bare) hb8 hv8 hs8_pl hs8_pc hs8_sp 72 (by decide) (by omega) (by decide)
  obtain ⟨s9, hs9_eq⟩ := cpuStep_opaque s8 (iCsdsp 9#6 23#5)
  have hv9 : StateAgrees e.canRead m9 s9 := hs9_eq ▸ hv9'
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs9_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs8_pc, BitVec.add_assoc]
  have hs9_sp : s9.reg 2#5 = sp1 := by rw [hs9_eq]; exact hs8_sp
  have hM9 : s9.mem = store64Mem s8.mem (sp1 + BitVec.ofNat 64 72) (e.cpu.reg 23#5) := by
    rw [hs9_eq]
    change store64Mem s8.mem (s8.reg 2#5 + (zero_extend (m := 12) (9#6 +++ 0b000#3)).signExtend 64) (s8.reg 23#5) = _
    have hs8_23 : s8.reg 23#5 = e.cpu.reg 23#5 := by rw [hs8_eq]; exact hs7_reg 23#5 (by decide)
    rw [hs8_sp, hs8_23, show (zero_extend (m := 12) (9#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 72 by decide]
  have hs9_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s9.mem :=
    hM9 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s8.mem hAdm hText hs8_pl sp1 rfl
      hb112 hlo hhi 72 (by omega) (e.cpu.reg 23#5)
  obtain ⟨m10, hs9, hb10, hv10'⟩ := step_c_sdsp_stack hFix hAdm m9 s9 18 (hPreLen 20 (by omega))
    (hPreFetch 18 (by omega)) (by decide) 0xe8e2#16 (by rw [hByte2 18 (by omega)]; decide) (by decide)
    10#6 24#5 (dec_sdsp_10 m9 hb9.bare) hb9 hv9 hs9_pl hs9_pc hs9_sp 80 (by decide) (by omega) (by decide)
  obtain ⟨s10, hs10_eq⟩ := cpuStep_opaque s9 (iCsdsp 10#6 24#5)
  have hv10 : StateAgrees e.canRead m10 s10 := hs10_eq ▸ hv10'
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs10_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs9_pc, BitVec.add_assoc]
  have hs10_sp : s10.reg 2#5 = sp1 := by rw [hs10_eq]; exact hs9_sp
  have hM10 : s10.mem = store64Mem s9.mem (sp1 + BitVec.ofNat 64 80) (e.cpu.reg 24#5) := by
    rw [hs10_eq]
    change store64Mem s9.mem (s9.reg 2#5 + (zero_extend (m := 12) (10#6 +++ 0b000#3)).signExtend 64) (s9.reg 24#5) = _
    have hs9_24 : s9.reg 24#5 = e.cpu.reg 24#5 := by rw [hs9_eq, hs8_eq]; exact hs7_reg 24#5 (by decide)
    rw [hs9_sp, hs9_24, show (zero_extend (m := 12) (10#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 80 by decide]
  have hs10_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s10.mem :=
    hM10 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s9.mem hAdm hText hs9_pl sp1 rfl
      hb112 hlo hhi 80 (by omega) (e.cpu.reg 24#5)
  obtain ⟨m11, hs10, hb11, hv11'⟩ := step_c_sdsp_stack hFix hAdm m10 s10 20 (hPreLen 22 (by omega))
    (hPreFetch 20 (by omega)) (by decide) 0xece6#16 (by rw [hByte2 20 (by omega)]; decide) (by decide)
    11#6 25#5 (dec_sdsp_11 m10 hb10.bare) hb10 hv10 hs10_pl hs10_pc hs10_sp 88 (by decide) (by omega) (by decide)
  obtain ⟨s11, hs11_eq⟩ := cpuStep_opaque s10 (iCsdsp 11#6 25#5)
  have hv11 : StateAgrees e.canRead m11 s11 := hs11_eq ▸ hv11'
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 22 := by
    rw [hs11_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs10_pc, BitVec.add_assoc]
  have hs11_sp : s11.reg 2#5 = sp1 := by rw [hs11_eq]; exact hs10_sp
  have hM11 : s11.mem = store64Mem s10.mem (sp1 + BitVec.ofNat 64 88) (e.cpu.reg 25#5) := by
    rw [hs11_eq]
    change store64Mem s10.mem (s10.reg 2#5 + (zero_extend (m := 12) (11#6 +++ 0b000#3)).signExtend 64) (s10.reg 25#5) = _
    have hs10_25 : s10.reg 25#5 = e.cpu.reg 25#5 := by rw [hs10_eq, hs9_eq, hs8_eq]; exact hs7_reg 25#5 (by decide)
    rw [hs10_sp, hs10_25, show (zero_extend (m := 12) (11#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 88 by decide]
  have hs11_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s11.mem :=
    hM11 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s10.mem hAdm hText hs10_pl sp1 rfl
      hb112 hlo hhi 88 (by omega) (e.cpu.reg 25#5)
  obtain ⟨m12, hs11, hb12, hv12'⟩ := step_c_sdsp_stack hFix hAdm m11 s11 22 (hPreLen 24 (by omega))
    (hPreFetch 22 (by omega)) (by decide) 0xf0ea#16 (by rw [hByte2 22 (by omega)]; decide) (by decide)
    12#6 26#5 (dec_sdsp_12 m11 hb11.bare) hb11 hv11 hs11_pl hs11_pc hs11_sp 96 (by decide) (by omega) (by decide)
  obtain ⟨s12, hs12_eq⟩ := cpuStep_opaque s11 (iCsdsp 12#6 26#5)
  have hv12 : StateAgrees e.canRead m12 s12 := hs12_eq ▸ hv12'
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 24 := by
    rw [hs12_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs11_pc, BitVec.add_assoc]
  have hs12_sp : s12.reg 2#5 = sp1 := by rw [hs12_eq]; exact hs11_sp
  have hM12 : s12.mem = store64Mem s11.mem (sp1 + BitVec.ofNat 64 96) (e.cpu.reg 26#5) := by
    rw [hs12_eq]
    change store64Mem s11.mem (s11.reg 2#5 + (zero_extend (m := 12) (12#6 +++ 0b000#3)).signExtend 64) (s11.reg 26#5) = _
    have hs11_26 : s11.reg 26#5 = e.cpu.reg 26#5 := by rw [hs11_eq, hs10_eq, hs9_eq, hs8_eq]; exact hs7_reg 26#5 (by decide)
    rw [hs11_sp, hs11_26, show (zero_extend (m := 12) (12#6 +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 96 by decide]
  have hs12_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s12.mem :=
    hM12 ▸ codePlaced_store64Mem_nonstack e m a hi20 lo12 s11.mem hAdm hText hs11_pl sp1 rfl
      hb112 hlo hhi 96 (by omega) (e.cpu.reg 26#5)
  -- 0x18..0x1c: 3 c.mv
  obtain ⟨m13, hs12, hb13, hv13'⟩ := step_c_mv m12 s12 e.base 24 (hPreLen 26 (by omega))
    (hPreFetch 24 (by omega)) (presetText_le_fetchText a.preset) (by decide) 0x84aa#16
    (by rw [hByte2 24 (by omega)]; decide) (by decide) 9#5 10#5
    (dec_mv_s1_a0 m12 hb12.bare) hb12 hv12 hs12_pl hImg hs12_pc
  obtain ⟨s13, hs13_eq⟩ := cpuStep_opaque s12 (iCmv 9#5 10#5)
  have hv13 : StateAgrees e.canRead m13 s13 := hs13_eq ▸ hv13'
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 26 := by
    rw [hs13_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs12_pc, BitVec.add_assoc]
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_eq]; simp [cpuStep, cpuAdvance_mem, cpuPut_mem]
  have hs13_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s13.mem := hs13_mem ▸ hs12_pl
  obtain ⟨m14, hs13, hb14, hv14'⟩ := step_c_mv m13 s13 e.base 26 (hPreLen 28 (by omega))
    (hPreFetch 26 (by omega)) (presetText_le_fetchText a.preset) (by decide) 0x892e#16
    (by rw [hByte2 26 (by omega)]; decide) (by decide) 18#5 11#5
    (dec_mv_s2_a1 m13 hb13.bare) hb13 hv13 hs13_pl hImg hs13_pc
  obtain ⟨s14, hs14_eq⟩ := cpuStep_opaque s13 (iCmv 18#5 11#5)
  have hv14 : StateAgrees e.canRead m14 s14 := hs14_eq ▸ hv14'
  have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 28 := by
    rw [hs14_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs13_pc, BitVec.add_assoc]
  have hs14_mem : s14.mem = s13.mem := by rw [hs14_eq]; simp [cpuStep, cpuAdvance_mem, cpuPut_mem]
  have hs14_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s14.mem := hs14_mem ▸ hs13_pl
  obtain ⟨m15, hs14, hb15, hv15'⟩ := step_c_mv m14 s14 e.base 28 (hPreLen 30 (by omega))
    (hPreFetch 28 (by omega)) (presetText_le_fetchText a.preset) (by decide) 0x89b2#16
    (by rw [hByte2 28 (by omega)]; decide) (by decide) 19#5 12#5
    (dec_mv_s3_a2 m14 hb14.bare) hb14 hv14 hs14_pl hImg hs14_pc
  obtain ⟨s15, hs15_eq⟩ := cpuStep_opaque s14 (iCmv 19#5 12#5)
  have hv15 : StateAgrees e.canRead m15 s15 := hs15_eq ▸ hv15'
  have hArg0 := hAdm.argRegs 0 (by rw [show argsList a = [a.state, a.epoch, a.out] from rfl]; simp)
  have hArg1 := hAdm.argRegs 1 (by rw [show argsList a = [a.state, a.epoch, a.out] from rfl]; simp)
  have hArg2 := hAdm.argRegs 2 (by rw [show argsList a = [a.state, a.epoch, a.out] from rfl]; simp)
  simp only [argsList] at hArg0 hArg1 hArg2
  have hs15_pc : s15.pc = e.base + 30#64 := by
    rw [hs15_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs14_pc, BitVec.add_assoc]
  have hs13_sp : s13.reg 2#5 = sp1 := by
    rw [hs13_eq]; change (cpuPut (cpuAdvance s12 2) 9#5 _).reg 2#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs12_sp]
  have hs14_sp : s14.reg 2#5 = sp1 := by
    rw [hs14_eq]; change (cpuPut (cpuAdvance s13 2) 18#5 _).reg 2#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs13_sp]
  have hs15_sp : s15.reg 2#5 = sp1 := by
    rw [hs15_eq]; change (cpuPut (cpuAdvance s14 2) 19#5 _).reg 2#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs14_sp]
  have hs12_r (r : Reg) : s12.reg r = s7.reg r := by rw [hs12_eq, hs11_eq, hs10_eq, hs9_eq, hs8_eq]; rfl
  have hs15_s1 : s15.reg 9#5 = addr a.state := by
    rw [hs15_eq]; change (cpuPut (cpuAdvance s14 2) 19#5 (s14.reg 12#5)).reg 9#5 = addr a.state
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs14_eq]
    change (cpuPut (cpuAdvance s13 2) 18#5 (s13.reg 11#5)).reg 9#5 = addr a.state
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs13_eq]
    change (cpuPut (cpuAdvance s12 2) 9#5 (s12.reg 10#5)).reg 9#5 = addr a.state
    rw [cpuPut_reg_eq (by decide), hs12_r 10#5]
    exact (hs7_reg 10#5 (by decide)).trans hArg0
  have hs15_s2 : s15.reg 18#5 = addr a.epoch := by
    rw [hs15_eq]; change (cpuPut (cpuAdvance s14 2) 19#5 (s14.reg 12#5)).reg 18#5 = addr a.epoch
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs14_eq]
    change (cpuPut (cpuAdvance s13 2) 18#5 (s13.reg 11#5)).reg 18#5 = addr a.epoch
    rw [cpuPut_reg_eq (by decide), hs13_eq]
    change (cpuPut (cpuAdvance s12 2) 9#5 _).reg 11#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs12_r 11#5]
    exact (hs7_reg 11#5 (by decide)).trans hArg1
  have hs15_s3 : s15.reg 19#5 = addr a.out := by
    rw [hs15_eq]; change (cpuPut (cpuAdvance s14 2) 19#5 (s14.reg 12#5)).reg 19#5 = addr a.out
    rw [cpuPut_reg_eq (by decide), hs14_eq]
    change (cpuPut (cpuAdvance s13 2) 18#5 _).reg 12#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs13_eq]
    change (cpuPut (cpuAdvance s12 2) 9#5 _).reg 12#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs12_r 12#5]
    exact (hs7_reg 12#5 (by decide)).trans hArg2
  have hs15_8 : s15.reg 8#5 = e.cpu.reg 8#5 := by
    rw [hs15_eq]; change (cpuPut _ 19#5 _).reg 8#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs14_eq]
    change (cpuPut _ 18#5 _).reg 8#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs13_eq]
    change (cpuPut _ 9#5 _).reg 8#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs12_r 8#5]
    exact hs7_reg 8#5 (by decide)
  have hs15_27 : s15.reg 27#5 = e.cpu.reg 27#5 := by
    rw [hs15_eq]; change (cpuPut _ 19#5 _).reg 27#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs14_eq]
    change (cpuPut _ 18#5 _).reg 27#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs13_eq]
    change (cpuPut _ 9#5 _).reg 27#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs12_r 27#5]
    exact hs7_reg 27#5 (by decide)
  have hs15_gp_tp : s15.reg 3#5 = e.cpu.reg 3#5 ∧ s15.reg 4#5 = e.cpu.reg 4#5 := by
    refine ⟨?_, ?_⟩
    · rw [hs15_eq]; change (cpuPut _ 19#5 _).reg 3#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs14_eq]
      change (cpuPut _ 18#5 _).reg 3#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs13_eq]
      change (cpuPut _ 9#5 _).reg 3#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs12_r 3#5]
      exact hs7_reg 3#5 (by decide)
    · rw [hs15_eq]; change (cpuPut _ 19#5 _).reg 4#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs14_eq]
      change (cpuPut _ 18#5 _).reg 4#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs13_eq]
      change (cpuPut _ 9#5 _).reg 4#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs12_r 4#5]
      exact hs7_reg 4#5 (by decide)
  have hs15_mem : s15.mem = s12.mem := by rw [hs15_eq]; exact hs14_mem.trans hs13_mem
  have hs15_saved : SavedRegs s15.mem sp1 e.cpu := by
    rw [hs15_mem, hM12, hM11, hM10, hM9, hM8]
    have hs6' : SavedRegs6 (store64Mem (store64Mem (store64Mem (store64Mem (store64Mem s7.mem
        (sp1 + BitVec.ofNat 64 64) (e.cpu.reg 22#5))
        (sp1 + BitVec.ofNat 64 72) (e.cpu.reg 23#5))
        (sp1 + BitVec.ofNat 64 80) (e.cpu.reg 24#5))
        (sp1 + BitVec.ofNat 64 88) (e.cpu.reg 25#5))
        (sp1 + BitVec.ofNat 64 96) (e.cpu.reg 26#5)) sp1 e.cpu :=
      savedRegs6_pres_write (savedRegs6_pres_write (savedRegs6_pres_write
        (savedRegs6_pres_write (savedRegs6_pres_write hs7_saved6 hsp1_hi (by omega) _)
          hsp1_hi (by omega) _) hsp1_hi (by omega) _) hsp1_hi (by omega) _) hsp1_hi (by omega) _
    refine ⟨hs6'.1, hs6'.2.1, hs6'.2.2.1, hs6'.2.2.2.1, hs6'.2.2.2.2.1, hs6'.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 96 64 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 88 64 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 80 64 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 72 64 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 64 (by omega) _
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 96 72 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 88 72 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 80 72 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 72 (by omega) _
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 96 80 (by omega) (by omega) (by omega),
        read64Mem_store_sp1_ne hsp1_hi _ 88 80 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 80 (by omega) _
    · rw [read64Mem_store_sp1_ne hsp1_hi _ 96 88 (by omega) (by omega) (by omega)]
      exact read64Mem_store_sp1_self hsp1_hi _ 88 (by omega) _
    · exact read64Mem_store_sp1_self hsp1_hi _ 96 (by omega) _
  have hSlotFit (off : Nat) (hoff : off + 8 ≤ 112) : Fits (sp1 + BitVec.ofNat 64 off).toNat 8 := by
    unfold Fits; rw [BitVec.toNat_add, hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hs15_out : ∀ p, ¬stack e p → s15.mem p = e.cpu.mem p := by
    intro p hns
    have hp := mt (within_sp1_iff_stack hAdm p).mp hns
    rw [show (e.cpu.reg 2#5 - 112#64).toNat = sp1.toNat from rfl, hsp1_nat] at hp
    have hout (off : Nat) (hoff : off + 8 ≤ 112) : ¬Within (sp1 + BitVec.ofNat 64 off).toNat 8 p := by
      unfold Within at hp ⊢
      rw [BitVec.toNat_add, hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hs15_mem, hM12, hM11, hM10, hM9, hM8,
      store64Mem_outside_addr _ _ _ (hSlotFit 96 (by omega)) p (hout 96 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 88 (by omega)) p (hout 88 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 80 (by omega)) p (hout 80 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 72 (by omega)) p (hout 72 (by omega)),
      store64Mem_outside_addr _ _ _ (hSlotFit 64 (by omega)) p (hout 64 (by omega))]
    exact hs7_out p hns
  let evs : List Event :=
    [mkEvent s7 (iCsdsp 8#6 22#5), mkEvent s8 (iCsdsp 9#6 23#5), mkEvent s9 (iCsdsp 10#6 24#5),
     mkEvent s10 (iCsdsp 11#6 25#5), mkEvent s11 (iCsdsp 12#6 26#5),
     mkEvent s12 (iCmv 9#5 10#5), mkEvent s13 (iCmv 18#5 11#5), mkEvent s14 (iCmv 19#5 12#5)]
  have hsd_acc (sk : CPU) (u : BitVec 6) (rs2 : Reg) (uNat : Nat)
      (hsk_sp : sk.reg 2#5 = sp1)
      (huNat : (zero_extend (m := 12) (u +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 uNat)
      (huBd : uNat + 8 ≤ 112) (w : Bool) :
      dataBytes e w [mkEvent sk (iCsdsp u rs2)] = [] := by
    apply dataBytes_single_stack (b := true) (p := sp1 + BitVec.ofNat 64 uNat)
    · simp [dataAccessesAt, hsk_sp, huNat]
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stack_within hb112 rfl (by omega) hlo hhi
  have hdb (w : Bool) : dataBytes e w evs = [] := by
    dsimp only [evs]
    exact dataBytes_cons_nil (hsd_acc s7 8#6 22#5 64 hs7_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hsd_acc s8 9#6 23#5 72 hs8_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hsd_acc s9 10#6 24#5 80 hs9_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hsd_acc s10 11#6 25#5 88 hs10_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hsd_acc s11 12#6 26#5 96 hs11_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s12 (iCmv 9#5 10#5) = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s13 (iCmv 18#5 11#5) = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s14 (iCmv 19#5 12#5) = [] by rfl))))))))
  have hsp_sub112 : (e.cpu.reg 2 - sp1).toNat ≤ 112 := by
    have heq : e.cpu.reg 2 - sp1 = 112#64 := by
      dsimp only [sp1]; rw [hsp2]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega), hsp1_nat]
      simp [BitVec.toNat_ofNat]; omega
    rw [heq]; decide
  have hs15_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s15.mem := by
    rw [hs15_mem]; exact hs12_pl
  refine ⟨m15, s15, evs, hb15, hv15, hs15_pc, hs15_sp, hs15_s1, hs15_s2, hs15_s3, hs15_8, hs15_27,
    hs15_gp_tp, hs15_saved, hs15_out, hs15_pl, rfl, ?_, ?_, hdb false, hdb true, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (e.cpu.reg 2 - s7.reg 2#5).toNat ≤ 112; rw [hs7_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s8.reg 2#5).toNat ≤ 112; rw [hs8_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s9.reg 2#5).toNat ≤ 112; rw [hs9_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s10.reg 2#5).toNat ≤ 112; rw [hs10_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s11.reg 2#5).toNat ≤ 112; rw [hs11_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s12.reg 2#5).toNat ≤ 112; rw [hs12_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s13.reg 2#5).toNat ≤ 112; rw [hs13_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s14.reg 2#5).toNat ≤ 112; rw [hs14_sp]; exact hsp_sub112
  · intro mEnd sEnd evTail hTail
    exact .step (fun _ => rfl) hs7 hs8_eq hv8
      (.step (fun _ => rfl) hs8 hs9_eq hv9
      (.step (fun _ => rfl) hs9 hs10_eq hv10
      (.step (fun _ => rfl) hs10 hs11_eq hv11
      (.step (fun _ => rfl) hs11 hs12_eq hv12
      (.step (fun _ => rfl) hs12 hs13_eq hv13
      (.step (fun _ => rfl) hs13 hs14_eq hv14
      (.step (fun _ => rfl) hs14 hs15_eq hv15 hTail)))))))

private theorem eval_prol (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hpl0 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base e.cpu.mem) :
    let sp1 := e.cpu.reg 2#5 - 112#64
    ∃ m15 s15 evs,
      ScalarBoard m15 ∧ StateAgrees e.canRead m15 s15 ∧
      s15.pc = e.base + 30#64 ∧
      s15.reg 2#5 = sp1 ∧
      s15.reg 9#5 = addr a.state ∧
      s15.reg 18#5 = addr a.epoch ∧
      s15.reg 19#5 = addr a.out ∧
      s15.reg 8#5 = e.cpu.reg 8#5 ∧
      s15.reg 27#5 = e.cpu.reg 27#5 ∧
      (s15.reg 3#5 = e.cpu.reg 3#5 ∧ s15.reg 4#5 = e.cpu.reg 4#5) ∧
      SavedRegs s15.mem sp1 e.cpu ∧
      (∀ p, ¬stack e p → s15.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset) (linkedByte a.preset hi20 lo12) e.base s15.mem ∧
      evs.length = 15 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m15 s15 mEnd sEnd evTail →
        SailDWalk e.canRead 0 e.sail e.cpu mEnd sEnd (evs ++ evTail)) := by
  obtain ⟨m7, s7, ev1, hb7, hv7, hPc7, hSp7, hReg7, hSav7, hOut7, hPl7, hLen1, hTgt1, hStk1, hF1, hT1, hWalk1⟩ :=
    eval_prol_1 e m a hi20 lo12 hEnt hFix hAdm hpl0
  obtain ⟨m15, s15, ev2, hb15, hv15, hPc15, hSp15, hS1, hS2, hS3, h8, h27, hGpTp, hSav, hOut, hPl,
      hLen2, hTgt2, hStk2, hF2, hT2, hWalk2⟩ :=
    eval_prol_2 e m a hi20 lo12 hEnt hFix hAdm m7 s7 hb7 hv7 hPc7 hSp7 hReg7 hSav7 hOut7 hPl7
  refine ⟨m15, s15, ev1 ++ ev2, hb15, hv15, hPc15, hSp15, hS1, hS2, hS3, h8, h27, hGpTp, hSav, hOut, hPl,
    by simp [hLen1, hLen2],
    fun ev hev => (List.mem_append.mp hev).elim (hTgt1 ev) (hTgt2 ev),
    fun ev hev => (List.mem_append.mp hev).elim (hStk1 ev) (hStk2 ev),
    by rw [dataBytes_append, hF1, hF2]; rfl,
    by rw [dataBytes_append, hT1, hT2]; rfl,
    fun hTail => by rw [List.append_assoc]; exact hWalk1 (hWalk2 hTail)⟩

private theorem eval_preset_mainnet (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12) (hPre : a.preset = .mainnet)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m15 : SailMachine) (s15 : CPU)
    (hb15 : ScalarBoard m15) (hv15 : StateAgrees e.canRead m15 s15)
    (hPc15 : s15.pc = e.base + 30#64) (hSp15 : s15.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS1_15 : s15.reg 9#5 = addr a.state) (hS2_15 : s15.reg 18#5 = addr a.epoch)
    (hS3_15 : s15.reg 19#5 = addr a.out) (hS8_15 : s15.reg 8#5 = e.cpu.reg 8#5)
    (hS27_15 : s15.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_15 : s15.reg 3#5 = e.cpu.reg 3#5 ∧ s15.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs s15.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hOutMem : ∀ p, ¬stack e p → s15.mem p = e.cpu.mem p)
    (hPl15 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s15.mem) :
    ∃ m23 s23 evs,
      ScalarBoard m23 ∧ StateAgrees e.canRead m23 s23 ∧
      s23.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset) ∧
      s23.reg 2#5 = e.cpu.reg 2#5 - 112#64 ∧ s23.reg 9#5 = addr a.state ∧
      s23.reg 18#5 = addr a.epoch ∧ s23.reg 19#5 = addr a.out ∧
      s23.reg 20#5 = BitVec.ofNat 64 (validatorsPartOffset m a) ∧
      s23.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
      s23.reg 8#5 = e.cpu.reg 8#5 ∧ s23.reg 27#5 = e.cpu.reg 27#5 ∧
      (s23.reg 3#5 = e.cpu.reg 3#5 ∧ s23.reg 4#5 = e.cpu.reg 4#5) ∧
      SavedRegs s23.mem (e.cpu.reg 2#5 - 112#64) e.cpu ∧
      (∀ p, ¬stack e p → s23.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
        (linkedByte a.preset hi20 lo12) e.base s23.mem ∧
      evs.length = 8 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 - 112#64) ∧
      dataBytes e false evs =
        (addr8 (a.state + validatorsCountOffset a.preset) ++
          addr8 (a.state + validatorsOffset a.preset)).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m23 s23 mEnd sEnd evTail →
        SailDWalk e.canRead 0 m15 s15 mEnd sEnd (evs ++ evTail)) := by
  let sp1 := e.cpu.reg 2#5 - 112#64
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hByte4 (off : Nat) (hlo : 30 ≤ off) (hhi : off + 4 ≤ 58) :
      ((linkedByte a.preset hi20 lo12 (off + 3) +++ linkedByte a.preset hi20 lo12 (off + 2)) +++
       linkedByte a.preset hi20 lo12 (off + 1)) +++ linkedByte a.preset hi20 lo12 off =
      ((BitVec.ofNat 8 (((mainPreList[off + 3 - 30]?).getD default).toNat) +++
        BitVec.ofNat 8 (((mainPreList[off + 2 - 30]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((mainPreList[off + 1 - 30]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((mainPreList[off - 30]?).getD default).toNat) := by
    rw [hPre]
    rw [linkedByte_mainnet_part hi20 lo12 (off + 3) (by omega) (by omega),
      linkedByte_mainnet_part hi20 lo12 (off + 2) (by omega) (by omega),
      linkedByte_mainnet_part hi20 lo12 (off + 1) (by omega) (by omega),
      linkedByte_mainnet_part hi20 lo12 off (by omega) (by omega),
      bytes0_mainPre_eq_at (off + 3) (by omega) (by omega),
      bytes0_mainPre_eq_at (off + 2) (by omega) (by omega),
      bytes0_mainPre_eq_at (off + 1) (by omega) (by omega),
      bytes0_mainPre_eq_at off (by omega) (by omega)]
  have hByte2 (off : Nat) (hlo : 30 ≤ off) (hhi : off + 2 ≤ 58) :
      linkedByte a.preset hi20 lo12 (off + 1) +++ linkedByte a.preset hi20 lo12 off =
      BitVec.ofNat 8 (((mainPreList[off + 1 - 30]?).getD default).toNat) +++
        BitVec.ofNat 8 (((mainPreList[off - 30]?).getD default).toNat) := by
    rw [hPre]
    rw [linkedByte_mainnet_part hi20 lo12 (off + 1) (by omega) (by omega),
      linkedByte_mainnet_part hi20 lo12 off (by omega) (by omega),
      bytes0_mainPre_eq_at (off + 1) (by omega) (by omega),
      bytes0_mainPre_eq_at off (by omega) (by omega)]
  have hPreLen : ∀ k, k ≤ 58 → k ≤ presetTextBytes a.preset := by rw [hPre]; intro k hk; dsimp [presetTextBytes]; omega
  have hFetchLen : ∀ k, k ≤ 58 → k ≤ fetchTextBytes a.preset := by rw [hPre]; intro k hk; dsimp [fetchTextBytes, presetTextBytes]; omega
  have hStAl : a.state % 8 = 0 := hEnt.1
  have hStFit : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hMinB : beaconStateMinBytes a.preset = 0x2901e8 := by rw [hPre]; rfl
  have hOffC : validatorsCountOffset a.preset = 0x80130 := by rw [hPre]; rfl
  have hOffV : validatorsOffset a.preset = 0x80128 := by rw [hPre]; rfl
  have hFitC : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hStFit ⊢; omega
  have hFitV : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hStFit ⊢; omega
  have hAlC_nat : (a.state + validatorsCountOffset a.preset) % 8 = 0 := by rw [hOffC]; omega
  have hAlV_nat : (a.state + validatorsOffset a.preset) % 8 = 0 := by rw [hOffV]; omega
  have hPermC : ∀ j < 8, e.canRead (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hAdm.readPerm; left; unfold Fits at hStFit; unfold Within
    rw [BitVec.toNat_add, addr_toNat_eq_of_fits (by decide) hFitC, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hPermV : ∀ j < 8, e.canRead (addr (a.state + validatorsOffset a.preset) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hAdm.readPerm; left; unfold Fits at hStFit; unfold Within
    rw [BitVec.toNat_add, addr_toNat_eq_of_fits (by decide) hFitV, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hWinC := ramWindow_of_perm8 e hCR hFitC hPermC
  have hWinV := ramWindow_of_perm8 e hCR hFitV hPermV
  have hSpanC := canReadSpan_of 8 hPermC
  have hSpanV := canReadSpan_of 8 hPermV
  have hU64Eq (n : Nat) (hfn : Fits n 8) (hn : a.state ≤ n ∧ n + 8 ≤ a.state + beaconStateMinBytes a.preset) :
      read64Mem s15.mem (addr n) = BitVec.ofNat 64 (u64At m n) := by
    rw [read64Mem_eq_ofNat_u64At s15.mem hfn]
    refine congrArg (BitVec.ofNat 64) (u64At_eq_of_mem_agree m s15.mem n hfn fun p hp => ?_)
    have hrd : spec.readable m a p := Or.inl (by unfold Within at hp ⊢; omega)
    rw [hOutMem p (fun hs => (hAdm.stackApart p hs).2.1 hrd)]
    exact hAdm.memory p
  -- 30: lui a7, 0x80
  obtain ⟨m16, hs15, hb16, hv16'⟩ := step_lui80 m15 s15 e.base 30 (hPreLen 34 (by omega))
    (presetText_le_fetchText a.preset) (by decide)
    (by rw [hByte4 30 (by omega) (by omega)]; decide)
    hb15 hv15 hPl15 hImg hPc15
  obtain ⟨s16, hs16_eq⟩ := cpuStep_opaque s15 iLui80
  have hv16 : StateAgrees e.canRead m16 s16 := hs16_eq ▸ hv16'
  have hs16_pc : s16.pc = e.base + 34#64 := by
    rw [hs16_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hPc15, BitVec.add_assoc]
  have hs16_mem : s16.mem = s15.mem := by rw [hs16_eq]; rfl
  -- 34: addi a7, a7, 0x130
  obtain ⟨m17, hs16, hb17, hv17'⟩ := step_addi m16 s16 e.base 34 (hPreLen 38 (by omega))
    (presetText_le_fetchText a.preset) (by decide) 0x13088893#32
    (by rw [hByte4 34 (by omega) (by omega)]; decide) (by decide) 0x130#12 17#5 17#5
    (dec_addi_130 m16 hb16.bare) hb16 hv16 (hs16_mem ▸ hPl15) hImg hs16_pc
  obtain ⟨s17, hs17_eq⟩ := cpuStep_opaque s16 (iAddi 0x130#12 17#5 17#5)
  have hv17 : StateAgrees e.canRead m17 s17 := hs17_eq ▸ hv17'
  have hs17_pc : s17.pc = e.base + 38#64 := by
    rw [hs17_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs16_pc, BitVec.add_assoc]
  have hs17_mem : s17.mem = s15.mem := by rw [hs17_eq, hs16_eq]; rfl
  have hs17_a7 : s17.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset a.preset) := by
    rw [hs17_eq]
    change (cpuPut (cpuAdvance s16 4) 17#5 (s16.reg 17#5 + (0x130#12).signExtend 64)).reg 17#5 = _
    rw [cpuPut_reg_eq (by decide)]
    have h16_a7 : s16.reg 17#5 = (0x00080#20 +++ 0#12).signExtend 64 := by
      rw [hs16_eq]; change (cpuPut (cpuAdvance s15 4) 17#5 _).reg 17#5 = _; rw [cpuPut_reg_eq (by decide)]
    rw [h16_a7, hOffC]; decide
  -- 38: c.add a7, s1
  obtain ⟨m18, hs17, hb18, hv18'⟩ := step_c_add m17 s17 e.base 38 (hPreLen 40 (by omega))
    (hFetchLen 42 (by omega)) (presetText_le_fetchText a.preset) (by decide) 0x98a6#16
    (by rw [hByte2 38 (by omega) (by omega)]; decide) (by decide) 17#5 9#5
    (dec_cadd_a7_s1 m17 hb17.bare) hb17 hv17 (hs17_mem ▸ hPl15) hImg hs17_pc
  obtain ⟨s18, hs18_eq⟩ := cpuStep_opaque s17 (iCadd 17#5 9#5)
  have hv18 : StateAgrees e.canRead m18 s18 := hs18_eq ▸ hv18'
  have hs18_pc : s18.pc = e.base + 40#64 := by
    rw [hs18_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs17_pc, BitVec.add_assoc]
  have hs18_a7 : s18.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
    rw [hs18_eq]
    change (cpuPut (cpuAdvance s17 2) 17#5 (s17.reg 17#5 + s17.reg 9#5)).reg 17#5 = _
    rw [cpuPut_reg_eq (by decide), hs17_a7, show s17.reg 9#5 = addr a.state by
      rw [hs17_eq]; change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs16_eq]
      change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hS1_15]]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hs18_mem : s18.mem = s15.mem := by rw [hs18_eq, hs17_eq, hs16_eq]; rfl
  -- 40: ld s5, 0(a7)
  obtain ⟨m19, hs18, hb19, hv19'⟩ := step_load_base m18 s18 e.base 40 (hPreLen 44 (by omega))
    (presetText_le_fetchText a.preset) (by decide) 0x0008ba83#32
    (by rw [hByte4 40 (by omega) (by omega)]; decide) (by decide) 17#5 21#5 (a.state + validatorsCountOffset a.preset)
    (dec_ld_s5_a7 m18 hb18.bare) hb18 hv18 (hs18_mem ▸ hPl15) hImg hs18_pc
    hs18_a7 hFitC hAlC_nat hWinC hSpanC
  obtain ⟨s19, hs19_eq⟩ := cpuStep_opaque s18 (iLd 0#12 17#5 21#5)
  have hv19 : StateAgrees e.canRead m19 s19 := by rw [hs19_eq]; simpa [cpuStep, instBytes] using hv19'
  have hs19_pc : s19.pc = e.base + 44#64 := by
    rw [hs19_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs18_pc, BitVec.add_assoc]
  have hs19_mem : s19.mem = s15.mem := by rw [hs19_eq, hs18_eq, hs17_eq, hs16_eq]; rfl
  have hs19_s5 : s19.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs19_eq]
    change (cpuPut (cpuAdvance s18 4) 21#5 (read64Mem s18.mem (s18.reg 17#5 + (0#12).signExtend 64))).reg 21#5 = _
    rw [cpuPut_reg_eq (by decide), show (0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs18_a7, hs18_mem]
    exact hU64Eq (a.state + validatorsCountOffset a.preset) hFitC (by omega)
  have hs19_s1 : s19.reg 9#5 = addr a.state := by
    rw [hs19_eq]; change (cpuPut _ 21#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs18_eq]
    change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs17_eq]
    change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs16_eq]
    change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hS1_15]
  -- 44: lui a7, 0x80
  obtain ⟨m20, hs19, hb20, hv20'⟩ := step_lui80 m19 s19 e.base 44 (hPreLen 48 (by omega))
    (presetText_le_fetchText a.preset) (by decide)
    (by rw [hByte4 44 (by omega) (by omega)]; decide)
    hb19 hv19 (hs19_mem ▸ hPl15) hImg hs19_pc
  obtain ⟨s20, hs20_eq⟩ := cpuStep_opaque s19 iLui80
  have hv20 : StateAgrees e.canRead m20 s20 := hs20_eq ▸ hv20'
  have hs20_pc : s20.pc = e.base + 48#64 := by
    rw [hs20_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs19_pc, BitVec.add_assoc]
  have hs20_mem : s20.mem = s15.mem := by rw [hs20_eq]; exact hs19_mem
  -- 48: addi a7, a7, 0x128
  obtain ⟨m21, hs20, hb21, hv21'⟩ := step_addi m20 s20 e.base 48 (hPreLen 52 (by omega))
    (presetText_le_fetchText a.preset) (by decide) 0x12888893#32
    (by rw [hByte4 48 (by omega) (by omega)]; decide) (by decide) 0x128#12 17#5 17#5
    (dec_addi_128 m20 hb20.bare) hb20 hv20 (hs20_mem ▸ hPl15) hImg hs20_pc
  obtain ⟨s21, hs21_eq⟩ := cpuStep_opaque s20 (iAddi 0x128#12 17#5 17#5)
  have hv21 : StateAgrees e.canRead m21 s21 := hs21_eq ▸ hv21'
  have hs21_pc : s21.pc = e.base + 52#64 := by
    rw [hs21_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs20_pc, BitVec.add_assoc]
  have hs21_mem : s21.mem = s15.mem := by rw [hs21_eq, hs20_eq]; exact hs19_mem
  have hs21_a7 : s21.reg 17#5 = BitVec.ofNat 64 (validatorsOffset a.preset) := by
    rw [hs21_eq]
    change (cpuPut (cpuAdvance s20 4) 17#5 (s20.reg 17#5 + (0x128#12).signExtend 64)).reg 17#5 = _
    rw [cpuPut_reg_eq (by decide)]
    have h20_a7 : s20.reg 17#5 = (0x00080#20 +++ 0#12).signExtend 64 := by
      rw [hs20_eq]; change (cpuPut (cpuAdvance s19 4) 17#5 _).reg 17#5 = _; rw [cpuPut_reg_eq (by decide)]
    rw [h20_a7, hOffV]; decide
  -- 52: c.add a7, s1
  obtain ⟨m22, hs21, hb22, hv22'⟩ := step_c_add m21 s21 e.base 52 (hPreLen 54 (by omega))
    (hFetchLen 56 (by omega)) (presetText_le_fetchText a.preset) (by decide) 0x98a6#16
    (by rw [hByte2 52 (by omega) (by omega)]; decide) (by decide) 17#5 9#5
    (dec_cadd_a7_s1 m21 hb21.bare) hb21 hv21 (hs21_mem ▸ hPl15) hImg hs21_pc
  obtain ⟨s22, hs22_eq⟩ := cpuStep_opaque s21 (iCadd 17#5 9#5)
  have hv22 : StateAgrees e.canRead m22 s22 := hs22_eq ▸ hv22'
  have hs22_pc : s22.pc = e.base + 54#64 := by
    rw [hs22_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs21_pc, BitVec.add_assoc]
  have hs22_a7 : s22.reg 17#5 = addr (a.state + validatorsOffset a.preset) := by
    rw [hs22_eq]
    change (cpuPut (cpuAdvance s21 2) 17#5 (s21.reg 17#5 + s21.reg 9#5)).reg 17#5 = _
    rw [cpuPut_reg_eq (by decide), hs21_a7, show s21.reg 9#5 = addr a.state by
      rw [hs21_eq]; change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs20_eq]
      change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs19_s1]]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hs22_mem : s22.mem = s15.mem := by rw [hs22_eq, hs21_eq, hs20_eq]; exact hs19_mem
  -- 54: ld s4, 0(a7)
  obtain ⟨m23, hs22, hb23, hv23'⟩ := step_load_base m22 s22 e.base 54 (hPreLen 58 (by omega))
    (presetText_le_fetchText a.preset) (by decide) 0x0008ba03#32
    (by rw [hByte4 54 (by omega) (by omega)]; decide) (by decide) 17#5 20#5 (a.state + validatorsOffset a.preset)
    (dec_ld_s4_a7 m22 hb22.bare) hb22 hv22 (hs22_mem ▸ hPl15) hImg hs22_pc
    hs22_a7 hFitV hAlV_nat hWinV hSpanV
  obtain ⟨s23, hs23_eq⟩ := cpuStep_opaque s22 (iLd 0#12 17#5 20#5)
  have hv23 : StateAgrees e.canRead m23 s23 := by rw [hs23_eq]; simpa [cpuStep, instBytes] using hv23'
  have hs23_pc : s23.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset) := by
    rw [hPre, hs23_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs22_pc, BitVec.add_assoc, pre2Off]
  have hs23_mem : s23.mem = s15.mem := by rw [hs23_eq]; exact hs22_mem
  have hs23_s4 : s23.reg 20#5 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [hs23_eq]
    change (cpuPut (cpuAdvance s22 4) 20#5 (read64Mem s22.mem (s22.reg 17#5 + (0#12).signExtend 64))).reg 20#5 = _
    rw [cpuPut_reg_eq (by decide), show (0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs22_a7, hs22_mem]
    exact hU64Eq (a.state + validatorsOffset a.preset) hFitV (by omega)
  have hs23_s5 : s23.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs23_eq]; change (cpuPut _ 20#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs22_eq]
    change (cpuPut _ 17#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs21_eq]
    change (cpuPut _ 17#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs20_eq]
    change (cpuPut _ 17#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs19_s5]
  have hs23_reg_ne (r : Reg) (hr17 : r ≠ 17#5) (hr20 : r ≠ 20#5) (hr21 : r ≠ 21#5) : s23.reg r = s15.reg r := by
    rw [hs23_eq]; change (cpuPut _ 20#5 _).reg r = _; rw [cpuPut_reg_ne hr20, cpuAdvance_reg, hs22_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs21_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs20_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs19_eq]
    change (cpuPut _ 21#5 _).reg r = _; rw [cpuPut_reg_ne hr21, cpuAdvance_reg, hs18_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs17_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs16_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg]
  have hs23_sp : s23.reg 2#5 = e.cpu.reg 2#5 - 112#64 :=
    (hs23_reg_ne 2#5 (by decide) (by decide) (by decide)).trans hSp15
  have hs23_s1 : s23.reg 9#5 = addr a.state :=
    (hs23_reg_ne 9#5 (by decide) (by decide) (by decide)).trans hS1_15
  have hs23_s2 : s23.reg 18#5 = addr a.epoch :=
    (hs23_reg_ne 18#5 (by decide) (by decide) (by decide)).trans hS2_15
  have hs23_s3 : s23.reg 19#5 = addr a.out :=
    (hs23_reg_ne 19#5 (by decide) (by decide) (by decide)).trans hS3_15
  have hs23_8 : s23.reg 8#5 = e.cpu.reg 8#5 :=
    (hs23_reg_ne 8#5 (by decide) (by decide) (by decide)).trans hS8_15
  have hs23_27 : s23.reg 27#5 = e.cpu.reg 27#5 :=
    (hs23_reg_ne 27#5 (by decide) (by decide) (by decide)).trans hS27_15
  have hs23_gp_tp : s23.reg 3#5 = e.cpu.reg 3#5 ∧ s23.reg 4#5 = e.cpu.reg 4#5 :=
    ⟨(hs23_reg_ne 3#5 (by decide) (by decide) (by decide)).trans hGpTp_15.1,
     (hs23_reg_ne 4#5 (by decide) (by decide) (by decide)).trans hGpTp_15.2⟩
  let evs : List Event :=
    [mkEvent s15 iLui80, mkEvent s16 (iAddi 0x130#12 17#5 17#5), mkEvent s17 (iCadd 17#5 9#5),
     mkEvent s18 (iLd 0#12 17#5 21#5),
     mkEvent s19 iLui80, mkEvent s20 (iAddi 0x128#12 17#5 17#5), mkEvent s21 (iCadd 17#5 9#5),
     mkEvent s22 (iLd 0#12 17#5 20#5)]
  have hLdC : dataAccessesAt s18 (iLd 0#12 17#5 21#5) =
      [{ write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 }] := by
    simp [dataAccessesAt, hs18_a7]
  have hLdV : dataAccessesAt s22 (iLd 0#12 17#5 20#5) =
      [{ write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }] := by
    simp [dataAccessesAt, hs22_a7]
  have hdbF : dataBytes e false evs =
      (addr8 (a.state + validatorsCountOffset a.preset) ++
        addr8 (a.state + validatorsOffset a.preset)).filter (pubFilter e) := by
    dsimp only [evs]
    rw [List.filter_append]
    exact dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s15 iLui80 = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s16 (iAddi 0x130#12 17#5 17#5) = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s17 (iCadd 17#5 9#5) = [] by rfl))
      (dataBytes_cons_append (by rw [dataBytes_single_addr8 hLdC]; rfl)
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s19 iLui80 = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s20 (iAddi 0x128#12 17#5 17#5) = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s21 (iCadd 17#5 9#5) = [] by rfl))
      (by rw [dataBytes_single_addr8 hLdV]; rfl)))))))
  have hdbT : dataBytes e true evs = [] := by
    dsimp only [evs]
    exact dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s15 iLui80 = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s16 (iAddi 0x130#12 17#5 17#5) = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s17 (iCadd 17#5 9#5) = [] by rfl))
      (dataBytes_cons_nil (by rw [dataBytes_single_addr8 hLdC]; rfl)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s19 iLui80 = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s20 (iAddi 0x128#12 17#5 17#5) = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s21 (iCadd 17#5 9#5) = [] by rfl))
      (by rw [dataBytes_single_addr8 hLdV]; rfl)))))))
  refine ⟨m23, s23, evs, hb23, hv23, hs23_pc, hs23_sp, hs23_s1, hs23_s2, hs23_s3, hs23_s4, hs23_s5,
    hs23_8, hs23_27, hs23_gp_tp, hs23_mem ▸ hSaved, fun p hp => hs23_mem ▸ hOutMem p hp, hs23_mem ▸ hPl15,
    rfl, ?_, ?_, hdbF, hdbT, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    have hs16_sp : s16.reg 2#5 = sp1 := by rw [hs16_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hSp15]
    have hs17_sp : s17.reg 2#5 = sp1 := by rw [hs17_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs16_sp]
    have hs18_sp : s18.reg 2#5 = sp1 := by rw [hs18_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs17_sp]
    have hs19_sp : s19.reg 2#5 = sp1 := by rw [hs19_eq]; change (cpuPut _ 21#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs18_sp]
    have hs20_sp : s20.reg 2#5 = sp1 := by rw [hs20_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs19_sp]
    have hs21_sp : s21.reg 2#5 = sp1 := by rw [hs21_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs20_sp]
    have hs22_sp : s22.reg 2#5 = sp1 := by rw [hs22_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs21_sp]
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hSp15
    · exact hs16_sp
    · exact hs17_sp
    · exact hs18_sp
    · exact hs19_sp
    · exact hs20_sp
    · exact hs21_sp
    · exact hs22_sp
  · intro mEnd sEnd evTail hTail
    exact .step (fun _ => rfl) hs15 hs16_eq hv16
      (.step (fun _ => rfl) hs16 hs17_eq hv17
      (.step (fun _ => rfl) hs17 hs18_eq hv18
      (.step (fun _ => rfl) hs18 hs19_eq hv19
      (.step (fun _ => rfl) hs19 hs20_eq hv20
      (.step (fun _ => rfl) hs20 hs21_eq hv21
      (.step (fun _ => rfl) hs21 hs22_eq hv22
      (.step (fun _ => rfl) hs22 hs23_eq hv23 hTail)))))))

private theorem eval_preset_minimal (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12) (hPre : a.preset = .minimal)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m15 : SailMachine) (s15 : CPU)
    (hb15 : ScalarBoard m15) (hv15 : StateAgrees e.canRead m15 s15)
    (hPc15 : s15.pc = e.base + 30#64) (hSp15 : s15.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS1_15 : s15.reg 9#5 = addr a.state) (hS2_15 : s15.reg 18#5 = addr a.epoch)
    (hS3_15 : s15.reg 19#5 = addr a.out) (hS8_15 : s15.reg 8#5 = e.cpu.reg 8#5)
    (hS27_15 : s15.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_15 : s15.reg 3#5 = e.cpu.reg 3#5 ∧ s15.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs s15.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hOutMem : ∀ p, ¬stack e p → s15.mem p = e.cpu.mem p)
    (hPl15 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s15.mem) :
    ∃ m23 s23 evs,
      ScalarBoard m23 ∧ StateAgrees e.canRead m23 s23 ∧
      s23.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset) ∧
      s23.reg 2#5 = e.cpu.reg 2#5 - 112#64 ∧ s23.reg 9#5 = addr a.state ∧
      s23.reg 18#5 = addr a.epoch ∧ s23.reg 19#5 = addr a.out ∧
      s23.reg 20#5 = BitVec.ofNat 64 (validatorsPartOffset m a) ∧
      s23.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
      s23.reg 8#5 = e.cpu.reg 8#5 ∧ s23.reg 27#5 = e.cpu.reg 27#5 ∧
      (s23.reg 3#5 = e.cpu.reg 3#5 ∧ s23.reg 4#5 = e.cpu.reg 4#5) ∧
      SavedRegs s23.mem (e.cpu.reg 2#5 - 112#64) e.cpu ∧
      (∀ p, ¬stack e p → s23.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
        (linkedByte a.preset hi20 lo12) e.base s23.mem ∧
      evs.length = 8 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 - 112#64) ∧
      dataBytes e false evs =
        (addr8 (a.state + validatorsCountOffset a.preset) ++
          addr8 (a.state + validatorsOffset a.preset)).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m23 s23 mEnd sEnd evTail →
        SailDWalk e.canRead 0 m15 s15 mEnd sEnd (evs ++ evTail)) := by
  let sp1 := e.cpu.reg 2#5 - 112#64
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hByte4 (off : Nat) (hlo : 30 ≤ off) (hhi : off + 4 ≤ 54) :
      ((linkedByte a.preset hi20 lo12 (off + 3) +++ linkedByte a.preset hi20 lo12 (off + 2)) +++
       linkedByte a.preset hi20 lo12 (off + 1)) +++ linkedByte a.preset hi20 lo12 off =
      ((BitVec.ofNat 8 (((minPreList[off + 3 - 30]?).getD default).toNat) +++
        BitVec.ofNat 8 (((minPreList[off + 2 - 30]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((minPreList[off + 1 - 30]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((minPreList[off - 30]?).getD default).toNat) := by
    rw [hPre]
    rw [linkedByte_minimal_part hi20 lo12 (off + 3) (by omega) (by omega),
      linkedByte_minimal_part hi20 lo12 (off + 2) (by omega) (by omega),
      linkedByte_minimal_part hi20 lo12 (off + 1) (by omega) (by omega),
      linkedByte_minimal_part hi20 lo12 off (by omega) (by omega),
      bytes1_minPre_eq_at (off + 3) (by omega) (by omega),
      bytes1_minPre_eq_at (off + 2) (by omega) (by omega),
      bytes1_minPre_eq_at (off + 1) (by omega) (by omega),
      bytes1_minPre_eq_at off (by omega) (by omega)]
  have hByte2 (off : Nat) (hlo : 30 ≤ off) (hhi : off + 2 ≤ 54) :
      linkedByte a.preset hi20 lo12 (off + 1) +++ linkedByte a.preset hi20 lo12 off =
      BitVec.ofNat 8 (((minPreList[off + 1 - 30]?).getD default).toNat) +++
        BitVec.ofNat 8 (((minPreList[off - 30]?).getD default).toNat) := by
    rw [hPre]
    rw [linkedByte_minimal_part hi20 lo12 (off + 1) (by omega) (by omega),
      linkedByte_minimal_part hi20 lo12 off (by omega) (by omega),
      bytes1_minPre_eq_at (off + 1) (by omega) (by omega),
      bytes1_minPre_eq_at off (by omega) (by omega)]
  have hPreLen : ∀ k, k ≤ 54 → k ≤ presetTextBytes a.preset := by rw [hPre]; intro k hk; dsimp [presetTextBytes]; omega
  have hFetchLen : ∀ k, k ≤ 54 → k ≤ fetchTextBytes a.preset := by rw [hPre]; intro k hk; dsimp [fetchTextBytes, presetTextBytes]; omega
  have hStAl : a.state % 8 = 0 := hEnt.1
  have hStFit : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hMinB : beaconStateMinBytes a.preset = 0x1be8 := by rw [hPre]; rfl
  have hOffC : validatorsCountOffset a.preset = 0x1130 := by rw [hPre]; rfl
  have hOffV : validatorsOffset a.preset = 0x1128 := by rw [hPre]; rfl
  have hFitC : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hStFit ⊢; omega
  have hFitV : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hStFit ⊢; omega
  have hAlC_nat : (a.state + validatorsCountOffset a.preset) % 8 = 0 := by rw [hOffC]; omega
  have hAlV_nat : (a.state + validatorsOffset a.preset) % 8 = 0 := by rw [hOffV]; omega
  have hPermC : ∀ j < 8, e.canRead (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hAdm.readPerm; left; unfold Fits at hStFit; unfold Within
    rw [BitVec.toNat_add, addr_toNat_eq_of_fits (by decide) hFitC, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hPermV : ∀ j < 8, e.canRead (addr (a.state + validatorsOffset a.preset) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hAdm.readPerm; left; unfold Fits at hStFit; unfold Within
    rw [BitVec.toNat_add, addr_toNat_eq_of_fits (by decide) hFitV, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hWinC := ramWindow_of_perm8 e hCR hFitC hPermC
  have hWinV := ramWindow_of_perm8 e hCR hFitV hPermV
  have hSpanC := canReadSpan_of 8 hPermC
  have hSpanV := canReadSpan_of 8 hPermV
  have hU64Eq (n : Nat) (hfn : Fits n 8) (hn : a.state ≤ n ∧ n + 8 ≤ a.state + beaconStateMinBytes a.preset) :
      read64Mem s15.mem (addr n) = BitVec.ofNat 64 (u64At m n) := by
    rw [read64Mem_eq_ofNat_u64At s15.mem hfn]
    refine congrArg (BitVec.ofNat 64) (u64At_eq_of_mem_agree m s15.mem n hfn fun p hp => ?_)
    have hrd : spec.readable m a p := Or.inl (by unfold Within at hp ⊢; omega)
    rw [hOutMem p (fun hs => (hAdm.stackApart p hs).2.1 hrd)]
    exact hAdm.memory p
  -- 30: c.lui a7, 1
  obtain ⟨m16, hs15, hb16, hv16'⟩ := step_c_lui1 m15 s15 e.base 30 (hPreLen 32 (by omega))
    (hFetchLen 34 (by omega)) (presetText_le_fetchText a.preset) (by decide)
    (by rw [hByte2 30 (by omega) (by omega)]; decide)
    hb15 hv15 hPl15 hImg hPc15
  obtain ⟨s16, hs16_eq⟩ := cpuStep_opaque s15 iClui1
  have hv16 : StateAgrees e.canRead m16 s16 := hs16_eq ▸ hv16'
  have hs16_pc : s16.pc = e.base + 32#64 := by
    rw [hs16_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hPc15, BitVec.add_assoc]
  have hs16_mem : s16.mem = s15.mem := by rw [hs16_eq]; rfl
  -- 32: addi a7, a7, 0x130
  obtain ⟨m17, hs16, hb17, hv17'⟩ := step_addi m16 s16 e.base 32 (hPreLen 36 (by omega))
    (presetText_le_fetchText a.preset) (by decide) 0x13088893#32
    (by rw [hByte4 32 (by omega) (by omega)]; decide) (by decide) 0x130#12 17#5 17#5
    (dec_addi_130 m16 hb16.bare) hb16 hv16 (hs16_mem ▸ hPl15) hImg hs16_pc
  obtain ⟨s17, hs17_eq⟩ := cpuStep_opaque s16 (iAddi 0x130#12 17#5 17#5)
  have hv17 : StateAgrees e.canRead m17 s17 := hs17_eq ▸ hv17'
  have hs17_pc : s17.pc = e.base + 36#64 := by
    rw [hs17_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs16_pc, BitVec.add_assoc]
  have hs17_mem : s17.mem = s15.mem := by rw [hs17_eq, hs16_eq]; rfl
  have hs17_a7 : s17.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset a.preset) := by
    rw [hs17_eq]
    change (cpuPut (cpuAdvance s16 4) 17#5 (s16.reg 17#5 + (0x130#12).signExtend 64)).reg 17#5 = _
    rw [cpuPut_reg_eq (by decide)]
    have h16_a7 : s16.reg 17#5 = (1#6).signExtend 64 <<< 12 := by
      rw [hs16_eq]; change (cpuPut (cpuAdvance s15 2) 17#5 _).reg 17#5 = _; rw [cpuPut_reg_eq (by decide)]
    rw [h16_a7, hOffC]; decide
  -- 36: c.add a7, s1
  obtain ⟨m18, hs17, hb18, hv18'⟩ := step_c_add m17 s17 e.base 36 (hPreLen 38 (by omega))
    (hFetchLen 40 (by omega)) (presetText_le_fetchText a.preset) (by decide) 0x98a6#16
    (by rw [hByte2 36 (by omega) (by omega)]; decide) (by decide) 17#5 9#5
    (dec_cadd_a7_s1 m17 hb17.bare) hb17 hv17 (hs17_mem ▸ hPl15) hImg hs17_pc
  obtain ⟨s18, hs18_eq⟩ := cpuStep_opaque s17 (iCadd 17#5 9#5)
  have hv18 : StateAgrees e.canRead m18 s18 := hs18_eq ▸ hv18'
  have hs18_pc : s18.pc = e.base + 38#64 := by
    rw [hs18_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs17_pc, BitVec.add_assoc]
  have hs18_a7 : s18.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
    rw [hs18_eq]
    change (cpuPut (cpuAdvance s17 2) 17#5 (s17.reg 17#5 + s17.reg 9#5)).reg 17#5 = _
    rw [cpuPut_reg_eq (by decide), hs17_a7, show s17.reg 9#5 = addr a.state by
      rw [hs17_eq]; change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs16_eq]
      change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hS1_15]]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hs18_mem : s18.mem = s15.mem := by rw [hs18_eq, hs17_eq, hs16_eq]; rfl
  -- 38: ld s5, 0(a7)
  obtain ⟨m19, hs18, hb19, hv19'⟩ := step_load_base m18 s18 e.base 38 (hPreLen 42 (by omega))
    (presetText_le_fetchText a.preset) (by decide) 0x0008ba83#32
    (by rw [hByte4 38 (by omega) (by omega)]; decide) (by decide) 17#5 21#5 (a.state + validatorsCountOffset a.preset)
    (dec_ld_s5_a7 m18 hb18.bare) hb18 hv18 (hs18_mem ▸ hPl15) hImg hs18_pc
    hs18_a7 hFitC hAlC_nat hWinC hSpanC
  obtain ⟨s19, hs19_eq⟩ := cpuStep_opaque s18 (iLd 0#12 17#5 21#5)
  have hv19 : StateAgrees e.canRead m19 s19 := by rw [hs19_eq]; simpa [cpuStep, instBytes] using hv19'
  have hs19_pc : s19.pc = e.base + 42#64 := by
    rw [hs19_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs18_pc, BitVec.add_assoc]
  have hs19_mem : s19.mem = s15.mem := by rw [hs19_eq, hs18_eq, hs17_eq, hs16_eq]; rfl
  have hs19_s5 : s19.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs19_eq]
    change (cpuPut (cpuAdvance s18 4) 21#5 (read64Mem s18.mem (s18.reg 17#5 + (0#12).signExtend 64))).reg 21#5 = _
    rw [cpuPut_reg_eq (by decide), show (0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs18_a7, hs18_mem]
    exact hU64Eq (a.state + validatorsCountOffset a.preset) hFitC (by omega)
  have hs19_s1 : s19.reg 9#5 = addr a.state := by
    rw [hs19_eq]; change (cpuPut _ 21#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs18_eq]
    change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs17_eq]
    change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs16_eq]
    change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hS1_15]
  -- 42: c.lui a7, 1
  obtain ⟨m20, hs19, hb20, hv20'⟩ := step_c_lui1 m19 s19 e.base 42 (hPreLen 44 (by omega))
    (hFetchLen 46 (by omega)) (presetText_le_fetchText a.preset) (by decide)
    (by rw [hByte2 42 (by omega) (by omega)]; decide)
    hb19 hv19 (hs19_mem ▸ hPl15) hImg hs19_pc
  obtain ⟨s20, hs20_eq⟩ := cpuStep_opaque s19 iClui1
  have hv20 : StateAgrees e.canRead m20 s20 := hs20_eq ▸ hv20'
  have hs20_pc : s20.pc = e.base + 44#64 := by
    rw [hs20_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs19_pc, BitVec.add_assoc]
  have hs20_mem : s20.mem = s15.mem := by rw [hs20_eq]; exact hs19_mem
  -- 44: addi a7, a7, 0x128
  obtain ⟨m21, hs20, hb21, hv21'⟩ := step_addi m20 s20 e.base 44 (hPreLen 48 (by omega))
    (presetText_le_fetchText a.preset) (by decide) 0x12888893#32
    (by rw [hByte4 44 (by omega) (by omega)]; decide) (by decide) 0x128#12 17#5 17#5
    (dec_addi_128 m20 hb20.bare) hb20 hv20 (hs20_mem ▸ hPl15) hImg hs20_pc
  obtain ⟨s21, hs21_eq⟩ := cpuStep_opaque s20 (iAddi 0x128#12 17#5 17#5)
  have hv21 : StateAgrees e.canRead m21 s21 := hs21_eq ▸ hv21'
  have hs21_pc : s21.pc = e.base + 48#64 := by
    rw [hs21_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs20_pc, BitVec.add_assoc]
  have hs21_mem : s21.mem = s15.mem := by rw [hs21_eq, hs20_eq]; exact hs19_mem
  have hs21_a7 : s21.reg 17#5 = BitVec.ofNat 64 (validatorsOffset a.preset) := by
    rw [hs21_eq]
    change (cpuPut (cpuAdvance s20 4) 17#5 (s20.reg 17#5 + (0x128#12).signExtend 64)).reg 17#5 = _
    rw [cpuPut_reg_eq (by decide)]
    have h20_a7 : s20.reg 17#5 = (1#6).signExtend 64 <<< 12 := by
      rw [hs20_eq]; change (cpuPut (cpuAdvance s19 2) 17#5 _).reg 17#5 = _; rw [cpuPut_reg_eq (by decide)]
    rw [h20_a7, hOffV]; decide
  -- 48: c.add a7, s1
  obtain ⟨m22, hs21, hb22, hv22'⟩ := step_c_add m21 s21 e.base 48 (hPreLen 50 (by omega))
    (hFetchLen 52 (by omega)) (presetText_le_fetchText a.preset) (by decide) 0x98a6#16
    (by rw [hByte2 48 (by omega) (by omega)]; decide) (by decide) 17#5 9#5
    (dec_cadd_a7_s1 m21 hb21.bare) hb21 hv21 (hs21_mem ▸ hPl15) hImg hs21_pc
  obtain ⟨s22, hs22_eq⟩ := cpuStep_opaque s21 (iCadd 17#5 9#5)
  have hv22 : StateAgrees e.canRead m22 s22 := hs22_eq ▸ hv22'
  have hs22_pc : s22.pc = e.base + 50#64 := by
    rw [hs22_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs21_pc, BitVec.add_assoc]
  have hs22_a7 : s22.reg 17#5 = addr (a.state + validatorsOffset a.preset) := by
    rw [hs22_eq]
    change (cpuPut (cpuAdvance s21 2) 17#5 (s21.reg 17#5 + s21.reg 9#5)).reg 17#5 = _
    rw [cpuPut_reg_eq (by decide), hs21_a7, show s21.reg 9#5 = addr a.state by
      rw [hs21_eq]; change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs20_eq]
      change (cpuPut _ 17#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs19_s1]]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hs22_mem : s22.mem = s15.mem := by rw [hs22_eq, hs21_eq, hs20_eq]; exact hs19_mem
  -- 50: ld s4, 0(a7)
  obtain ⟨m23, hs22, hb23, hv23'⟩ := step_load_base m22 s22 e.base 50 (hPreLen 54 (by omega))
    (presetText_le_fetchText a.preset) (by decide) 0x0008ba03#32
    (by rw [hByte4 50 (by omega) (by omega)]; decide) (by decide) 17#5 20#5 (a.state + validatorsOffset a.preset)
    (dec_ld_s4_a7 m22 hb22.bare) hb22 hv22 (hs22_mem ▸ hPl15) hImg hs22_pc
    hs22_a7 hFitV hAlV_nat hWinV hSpanV
  obtain ⟨s23, hs23_eq⟩ := cpuStep_opaque s22 (iLd 0#12 17#5 20#5)
  have hv23 : StateAgrees e.canRead m23 s23 := by rw [hs23_eq]; simpa [cpuStep, instBytes] using hv23'
  have hs23_pc : s23.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset) := by
    rw [hPre, hs23_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs22_pc, BitVec.add_assoc, pre2Off]
  have hs23_mem : s23.mem = s15.mem := by rw [hs23_eq]; exact hs22_mem
  have hs23_s4 : s23.reg 20#5 = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [hs23_eq]
    change (cpuPut (cpuAdvance s22 4) 20#5 (read64Mem s22.mem (s22.reg 17#5 + (0#12).signExtend 64))).reg 20#5 = _
    rw [cpuPut_reg_eq (by decide), show (0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs22_a7, hs22_mem]
    exact hU64Eq (a.state + validatorsOffset a.preset) hFitV (by omega)
  have hs23_s5 : s23.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs23_eq]; change (cpuPut _ 20#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs22_eq]
    change (cpuPut _ 17#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs21_eq]
    change (cpuPut _ 17#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs20_eq]
    change (cpuPut _ 17#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs19_s5]
  have hs23_reg_ne (r : Reg) (hr17 : r ≠ 17#5) (hr20 : r ≠ 20#5) (hr21 : r ≠ 21#5) : s23.reg r = s15.reg r := by
    rw [hs23_eq]; change (cpuPut _ 20#5 _).reg r = _; rw [cpuPut_reg_ne hr20, cpuAdvance_reg, hs22_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs21_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs20_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs19_eq]
    change (cpuPut _ 21#5 _).reg r = _; rw [cpuPut_reg_ne hr21, cpuAdvance_reg, hs18_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs17_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg, hs16_eq]
    change (cpuPut _ 17#5 _).reg r = _; rw [cpuPut_reg_ne hr17, cpuAdvance_reg]
  have hs23_sp : s23.reg 2#5 = e.cpu.reg 2#5 - 112#64 :=
    (hs23_reg_ne 2#5 (by decide) (by decide) (by decide)).trans hSp15
  have hs23_s1 : s23.reg 9#5 = addr a.state :=
    (hs23_reg_ne 9#5 (by decide) (by decide) (by decide)).trans hS1_15
  have hs23_s2 : s23.reg 18#5 = addr a.epoch :=
    (hs23_reg_ne 18#5 (by decide) (by decide) (by decide)).trans hS2_15
  have hs23_s3 : s23.reg 19#5 = addr a.out :=
    (hs23_reg_ne 19#5 (by decide) (by decide) (by decide)).trans hS3_15
  have hs23_8 : s23.reg 8#5 = e.cpu.reg 8#5 :=
    (hs23_reg_ne 8#5 (by decide) (by decide) (by decide)).trans hS8_15
  have hs23_27 : s23.reg 27#5 = e.cpu.reg 27#5 :=
    (hs23_reg_ne 27#5 (by decide) (by decide) (by decide)).trans hS27_15
  have hs23_gp_tp : s23.reg 3#5 = e.cpu.reg 3#5 ∧ s23.reg 4#5 = e.cpu.reg 4#5 :=
    ⟨(hs23_reg_ne 3#5 (by decide) (by decide) (by decide)).trans hGpTp_15.1,
     (hs23_reg_ne 4#5 (by decide) (by decide) (by decide)).trans hGpTp_15.2⟩
  let evs : List Event :=
    [mkEvent s15 iClui1, mkEvent s16 (iAddi 0x130#12 17#5 17#5), mkEvent s17 (iCadd 17#5 9#5),
     mkEvent s18 (iLd 0#12 17#5 21#5),
     mkEvent s19 iClui1, mkEvent s20 (iAddi 0x128#12 17#5 17#5), mkEvent s21 (iCadd 17#5 9#5),
     mkEvent s22 (iLd 0#12 17#5 20#5)]
  have hLdC : dataAccessesAt s18 (iLd 0#12 17#5 21#5) =
      [{ write := false, address := addr (a.state + validatorsCountOffset a.preset), bytes := 8 }] := by
    simp [dataAccessesAt, hs18_a7]
  have hLdV : dataAccessesAt s22 (iLd 0#12 17#5 20#5) =
      [{ write := false, address := addr (a.state + validatorsOffset a.preset), bytes := 8 }] := by
    simp [dataAccessesAt, hs22_a7]
  have hdbF : dataBytes e false evs =
      (addr8 (a.state + validatorsCountOffset a.preset) ++
        addr8 (a.state + validatorsOffset a.preset)).filter (pubFilter e) := by
    dsimp only [evs]
    rw [List.filter_append]
    exact dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s15 iClui1 = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s16 (iAddi 0x130#12 17#5 17#5) = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s17 (iCadd 17#5 9#5) = [] by rfl))
      (dataBytes_cons_append (by rw [dataBytes_single_addr8 hLdC]; rfl)
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s19 iClui1 = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s20 (iAddi 0x128#12 17#5 17#5) = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s21 (iCadd 17#5 9#5) = [] by rfl))
      (by rw [dataBytes_single_addr8 hLdV]; rfl)))))))
  have hdbT : dataBytes e true evs = [] := by
    dsimp only [evs]
    exact dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s15 iClui1 = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s16 (iAddi 0x130#12 17#5 17#5) = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s17 (iCadd 17#5 9#5) = [] by rfl))
      (dataBytes_cons_nil (by rw [dataBytes_single_addr8 hLdC]; rfl)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s19 iClui1 = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s20 (iAddi 0x128#12 17#5 17#5) = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s21 (iCadd 17#5 9#5) = [] by rfl))
      (by rw [dataBytes_single_addr8 hLdV]; rfl)))))))
  refine ⟨m23, s23, evs, hb23, hv23, hs23_pc, hs23_sp, hs23_s1, hs23_s2, hs23_s3, hs23_s4, hs23_s5,
    hs23_8, hs23_27, hs23_gp_tp, hs23_mem ▸ hSaved, fun p hp => hs23_mem ▸ hOutMem p hp, hs23_mem ▸ hPl15,
    rfl, ?_, ?_, hdbF, hdbT, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    have hs16_sp : s16.reg 2#5 = sp1 := by rw [hs16_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hSp15]
    have hs17_sp : s17.reg 2#5 = sp1 := by rw [hs17_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs16_sp]
    have hs18_sp : s18.reg 2#5 = sp1 := by rw [hs18_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs17_sp]
    have hs19_sp : s19.reg 2#5 = sp1 := by rw [hs19_eq]; change (cpuPut _ 21#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs18_sp]
    have hs20_sp : s20.reg 2#5 = sp1 := by rw [hs20_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs19_sp]
    have hs21_sp : s21.reg 2#5 = sp1 := by rw [hs21_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs20_sp]
    have hs22_sp : s22.reg 2#5 = sp1 := by rw [hs22_eq]; change (cpuPut _ 17#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs21_sp]
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hSp15
    · exact hs16_sp
    · exact hs17_sp
    · exact hs18_sp
    · exact hs19_sp
    · exact hs20_sp
    · exact hs21_sp
    · exact hs22_sp
  · intro mEnd sEnd evTail hTail
    exact .step (fun _ => rfl) hs15 hs16_eq hv16
      (.step (fun _ => rfl) hs16 hs17_eq hv17
      (.step (fun _ => rfl) hs17 hs18_eq hv18
      (.step (fun _ => rfl) hs18 hs19_eq hv19
      (.step (fun _ => rfl) hs19 hs20_eq hv20
      (.step (fun _ => rfl) hs20 hs21_eq hv21
      (.step (fun _ => rfl) hs21 hs22_eq hv22
      (.step (fun _ => rfl) hs22 hs23_eq hv23 hTail)))))))

private theorem eval_preset (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m15 : SailMachine) (s15 : CPU)
    (hb15 : ScalarBoard m15) (hv15 : StateAgrees e.canRead m15 s15)
    (hPc15 : s15.pc = e.base + 30#64) (hSp15 : s15.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS1_15 : s15.reg 9#5 = addr a.state) (hS2_15 : s15.reg 18#5 = addr a.epoch)
    (hS3_15 : s15.reg 19#5 = addr a.out) (hS8_15 : s15.reg 8#5 = e.cpu.reg 8#5)
    (hS27_15 : s15.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_15 : s15.reg 3#5 = e.cpu.reg 3#5 ∧ s15.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs s15.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hOutMem : ∀ p, ¬stack e p → s15.mem p = e.cpu.mem p)
    (hPl15 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s15.mem) :
    ∃ m23 s23 evs,
      ScalarBoard m23 ∧ StateAgrees e.canRead m23 s23 ∧
      s23.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset) ∧
      s23.reg 2#5 = e.cpu.reg 2#5 - 112#64 ∧ s23.reg 9#5 = addr a.state ∧
      s23.reg 18#5 = addr a.epoch ∧ s23.reg 19#5 = addr a.out ∧
      s23.reg 20#5 = BitVec.ofNat 64 (validatorsPartOffset m a) ∧
      s23.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
      s23.reg 8#5 = e.cpu.reg 8#5 ∧ s23.reg 27#5 = e.cpu.reg 27#5 ∧
      (s23.reg 3#5 = e.cpu.reg 3#5 ∧ s23.reg 4#5 = e.cpu.reg 4#5) ∧
      SavedRegs s23.mem (e.cpu.reg 2#5 - 112#64) e.cpu ∧
      (∀ p, ¬stack e p → s23.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
        (linkedByte a.preset hi20 lo12) e.base s23.mem ∧
      evs.length = 8 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 - 112#64) ∧
      dataBytes e false evs =
        (addr8 (a.state + validatorsCountOffset a.preset) ++
          addr8 (a.state + validatorsOffset a.preset)).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m23 s23 mEnd sEnd evTail →
        SailDWalk e.canRead 0 m15 s15 mEnd sEnd (evs ++ evTail)) := by
  cases hp : a.preset
  · simpa [hp] using eval_preset_mainnet e m a hi20 lo12 hp hEnt hFix hAdm m15 s15 hb15 hv15
      hPc15 hSp15 hS1_15 hS2_15 hS3_15 hS8_15 hS27_15 hGpTp_15 hSaved hOutMem hPl15
  · simpa [hp] using eval_preset_minimal e m a hi20 lo12 hp hEnt hFix hAdm m15 s15 hb15 hv15
      hPc15 hSp15 hS1_15 hS2_15 hS3_15 hS8_15 hS27_15 hGpTp_15 hSaved hOutMem hPl15

private theorem eval_tail_head (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m23 : SailMachine) (s23 : CPU)
    (hb23 : ScalarBoard m23) (hv23 : StateAgrees e.canRead m23 s23)
    (hPc23 : s23.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset))
    (hSp23 : s23.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS1_23 : s23.reg 9#5 = addr a.state) (hS2_23 : s23.reg 18#5 = addr a.epoch)
    (hS3_23 : s23.reg 19#5 = addr a.out)
    (hS4_23 : s23.reg 20#5 = BitVec.ofNat 64 (validatorsPartOffset m a))
    (hS5_23 : s23.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a))
    (hS8_23 : s23.reg 8#5 = e.cpu.reg 8#5) (hS27_23 : s23.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_23 : s23.reg 3#5 = e.cpu.reg 3#5 ∧ s23.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs s23.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hOutMem : ∀ p, ¬stack e p → s23.mem p = e.cpu.mem p)
    (hPl23 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s23.mem) :
    let isSmall := decide (listSize m a.out < 24 + 8 * validatorsCount m a)
    ∃ m28 s28 evs,
      ScalarBoard m28 ∧ StateAgrees e.canRead m28 s28 ∧
      s28.pc = e.base + BitVec.ofNat 64 (if isSmall then pre2Off a.preset + 112 else pre2Off a.preset + 16) ∧
      s28.reg 2#5 = e.cpu.reg 2#5 - 112#64 ∧ s28.reg 9#5 = addr a.state ∧
      s28.reg 18#5 = addr a.epoch ∧ s28.reg 19#5 = addr a.out ∧
      s28.reg 20#5 = addr (a.state + validatorsPartOffset m a) ∧
      s28.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
      s28.reg 8#5 = e.cpu.reg 8#5 ∧ s28.reg 27#5 = e.cpu.reg 27#5 ∧
      (s28.reg 3#5 = e.cpu.reg 3#5 ∧ s28.reg 4#5 = e.cpu.reg 4#5) ∧
      SavedRegs s28.mem (e.cpu.reg 2#5 - 112#64) e.cpu ∧
      (∀ p, ¬stack e p → s28.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
        (linkedByte a.preset hi20 lo12) e.base s28.mem ∧
      evs.length = 5 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 - 112#64) ∧
      dataBytes e false evs = (addr8 a.out).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m28 s28 mEnd sEnd evTail →
        SailDWalk e.canRead 0 m23 s23 mEnd sEnd (evs ++ evTail)) := by
  intro isSmall
  let sp1 := e.cpu.reg 2#5 - 112#64
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hTailA2 (k : Nat) (hk : k + 2 ≤ 12) :
      linkedByte a.preset hi20 lo12 (pre2Off a.preset + k + 1) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + k) =
      BitVec.ofNat 8 (((tailListA[k + 1]?).getD default).toNat) +++
        BitVec.ofNat 8 (((tailListA[k]?).getD default).toNat) := by
    rw [show pre2Off a.preset + k + 1 = pre2Off a.preset + (k + 1) from by omega]
    rw [linkedByte_tail_unreloc a.preset hi20 lo12 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailA_eq_at (k + 1) (by omega), bytes0_tailA_eq_at k (by omega)]
  have hTailA4 (k : Nat) (hk : k + 4 ≤ 12) :
      ((linkedByte a.preset hi20 lo12 (pre2Off a.preset + k + 3) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + k + 2)) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + k + 1)) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + k) =
      ((BitVec.ofNat 8 (((tailListA[k + 3]?).getD default).toNat) +++
        BitVec.ofNat 8 (((tailListA[k + 2]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((tailListA[k + 1]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((tailListA[k]?).getD default).toNat) := by
    rw [show pre2Off a.preset + k + 3 = pre2Off a.preset + (k + 3) from by omega,
      show pre2Off a.preset + k + 2 = pre2Off a.preset + (k + 2) from by omega,
      show pre2Off a.preset + k + 1 = pre2Off a.preset + (k + 1) from by omega]
    rw [linkedByte_tail_unreloc a.preset hi20 lo12 (k + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 (k + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailA_eq_at (k + 3) (by omega), bytes0_tailA_eq_at (k + 2) (by omega),
      bytes0_tailA_eq_at (k + 1) (by omega), bytes0_tailA_eq_at k (by omega)]
  have hPreLen : ∀ k, k ≤ 16 → pre2Off a.preset + k ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp [pre2Off, presetTextBytes] <;> intro k hk <;> omega
  have hPreMod : pre2Off a.preset % 2 = 0 := by cases a.preset <;> dsimp [pre2Off] <;> decide
  have hOutAl : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.1
  have hOutGe : 8 ≤ listSize m a.out := hEnt.2.2.2.2.2.2.2.2.1
  have hOutFitsFull : Fits a.out (listSize m a.out) := hEnt.2.2.2.2.2.2.2.2.2.1
  have hOutFits8 : Fits a.out 8 := by unfold Fits at hOutFitsFull ⊢; omega
  have hAlOut : (addr a.out).toNat % 8 = 0 := by rw [addr_toNat_eq_of_fits (by decide) hOutFits8]; exact hOutAl
  have hPermOut : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hAdm.readPerm; right; right; right; unfold Fits at hOutFits8; unfold Within
    rw [BitVec.toNat_add, addr_toNat_eq_of_fits (by decide) hOutFits8, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hWinOut := ramWindow_of_perm8 e hCR hOutFits8 hPermOut
  have hSpanOut := canReadSpan_of 8 hPermOut
  have hOutSizeEq : read64Mem s23.mem (addr a.out) = BitVec.ofNat 64 (listSize m a.out) := by
    rw [read64Mem_eq_ofNat_u64At s23.mem hOutFits8]
    refine congrArg (BitVec.ofNat 64) (u64At_eq_of_mem_agree m s23.mem a.out hOutFits8 fun p hp => ?_)
    have hrd : spec.readable m a p := Or.inr (Or.inr (Or.inr hp))
    rw [hOutMem p (fun hs => (hAdm.stackApart p hs).2.1 hrd)]
    exact hAdm.memory p
  -- +0: c.add s4, s1
  obtain ⟨m24, hs23, hb24, hv24'⟩ := step_c_add m23 s23 e.base (pre2Off a.preset) (hPreLen 2 (by omega))
    (Nat.le_trans (hPreLen 4 (by omega)) (presetText_le_fetchText a.preset)) (presetText_le_fetchText a.preset)
    hPreMod 0x9a26#16
    (by rw [show pre2Off a.preset + 1 = pre2Off a.preset + 0 + 1 from by omega,
        show pre2Off a.preset = pre2Off a.preset + 0 from by omega, hTailA2 0 (by omega)]; decide)
    (by decide) 20#5 9#5
    (dec_cadd_s4_s1 m23 hb23.bare) hb23 hv23 hPl23 hImg hPc23
  obtain ⟨s24, hs24_eq⟩ := cpuStep_opaque s23 (iCadd 20#5 9#5)
  have hv24 : StateAgrees e.canRead m24 s24 := hs24_eq ▸ hv24'
  have hs24_pc : s24.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 2) := by
    rw [hs24_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hPc23, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs24_mem : s24.mem = s23.mem := by rw [hs24_eq]; rfl
  have hs24_s4 : s24.reg 20#5 = addr (a.state + validatorsPartOffset m a) := by
    rw [hs24_eq]; change (cpuPut (cpuAdvance s23 2) 20#5 (s23.reg 20#5 + s23.reg 9#5)).reg 20#5 = _
    rw [cpuPut_reg_eq (by decide), hS4_23, hS1_23]
    dsimp only [addr, Lantern.Reference.addr]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hs24_s3 : s24.reg 19#5 = addr a.out := by
    rw [hs24_eq]; change (cpuPut _ 20#5 _).reg 19#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hS3_23]
  -- +2: ld t0, 0(s3)
  obtain ⟨m25, hs24, hb25, hv25'⟩ := step_load_base m24 s24 e.base (pre2Off a.preset + 2) (hPreLen 6 (by omega))
    (presetText_le_fetchText a.preset) (by omega) 0x0009b283#32
    (by rw [show pre2Off a.preset + 2 + 3 = pre2Off a.preset + 5 from by omega,
        show pre2Off a.preset + 2 + 2 = pre2Off a.preset + 4 from by omega,
        show pre2Off a.preset + 2 + 1 = pre2Off a.preset + 3 from by omega]; rw [hTailA4 2 (by omega)]; decide)
    (by decide) 19#5 5#5 a.out (dec_ld_t0_s3 m24 hb24.bare) hb24 hv24 (hs24_mem ▸ hPl23) hImg hs24_pc
    hs24_s3 hOutFits8 hOutAl hWinOut hSpanOut
  obtain ⟨s25, hs25_eq⟩ := cpuStep_opaque s24 (iLd 0#12 19#5 5#5)
  have hv25 : StateAgrees e.canRead m25 s25 := by rw [hs25_eq]; simpa [cpuStep, instBytes] using hv25'
  have hs25_pc : s25.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 6) := by
    rw [hs25_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs24_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs25_mem : s25.mem = s23.mem := by rw [hs25_eq]; exact hs24_mem
  have hs25_t0 : s25.reg 5#5 = BitVec.ofNat 64 (listSize m a.out) := by
    rw [hs25_eq]; change (cpuPut (cpuAdvance s24 4) 5#5 (read64Mem s24.mem (s24.reg 19#5 + (0#12).signExtend 64))).reg 5#5 = _
    rw [cpuPut_reg_eq (by decide), show (0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, hs24_s3, hs24_mem]
    exact hOutSizeEq
  have hs25_s5 : s25.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs25_eq]; change (cpuPut _ 5#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs24_eq]
    change (cpuPut _ 20#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hS5_23]
  -- +6: slli t1, s5, 3
  obtain ⟨m26, hs25, hb26, hv26'⟩ := step_slli3 m25 s25 e.base (pre2Off a.preset + 6) (hPreLen 10 (by omega))
    (presetText_le_fetchText a.preset) (by omega) 0x003a9313#32
    (by rw [show pre2Off a.preset + 6 + 3 = pre2Off a.preset + 9 from by omega,
        show pre2Off a.preset + 6 + 2 = pre2Off a.preset + 8 from by omega,
        show pre2Off a.preset + 6 + 1 = pre2Off a.preset + 7 from by omega]; rw [hTailA4 6 (by omega)]; decide)
    (by decide) 21#5 6#5 (dec_slli3 m25 hb25.bare) hb25 hv25 (hs25_mem ▸ hPl23) hImg hs25_pc
  obtain ⟨s26, hs26_eq⟩ := cpuStep_opaque s25 (iSlli3 21#5 6#5)
  have hv26 : StateAgrees e.canRead m26 s26 := hs26_eq ▸ hv26'
  have hs26_pc : s26.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 10) := by
    rw [hs26_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs25_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs26_mem : s26.mem = s23.mem := by rw [hs26_eq]; exact hs25_mem
  have hCntLt := validatorsCount_lt_pow57 hEnt
  have hs26_t1 : s26.reg 6#5 = BitVec.ofNat 64 (8 * validatorsCount m a) := by
    rw [hs26_eq]; change (cpuPut (cpuAdvance s25 4) 6#5 (s25.reg 21#5 <<< 3)).reg 6#5 = _
    rw [cpuPut_reg_eq (by decide), hs25_s5]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : validatorsCount m a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : validatorsCount m a * 2 ^ 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * validatorsCount m a < 2 ^ 64)]
    omega
  -- +10: c.addi t1, 24
  obtain ⟨m27, hs26, hb27, hv27'⟩ := step_c_addi m26 s26 e.base (pre2Off a.preset + 10) (hPreLen 12 (by omega))
    (Nat.le_trans (hPreLen 14 (by omega)) (presetText_le_fetchText a.preset)) (presetText_le_fetchText a.preset)
    (by omega) 0x0361#16
    (by rw [show pre2Off a.preset + 10 + 1 = pre2Off a.preset + 10 + 1 from rfl, hTailA2 10 (by omega)]; decide)
    (by decide) 0x18#6 6#5
    (dec_caddi_t1_24 m26 hb26.bare) hb26 hv26 (hs26_mem ▸ hPl23) hImg hs26_pc
  obtain ⟨s27, hs27_eq⟩ := cpuStep_opaque s26 (iCaddi 0x18#6 6#5)
  have hv27 : StateAgrees e.canRead m27 s27 := hs27_eq ▸ hv27'
  have hs27_pc : s27.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 12) := by
    rw [hs27_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs26_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs27_mem : s27.mem = s23.mem := by rw [hs27_eq]; exact hs26_mem
  have hs27_t0 : s27.reg 5#5 = BitVec.ofNat 64 (listSize m a.out) := by
    rw [hs27_eq]; change (cpuPut _ 6#5 _).reg 5#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs26_eq]
    change (cpuPut _ 6#5 _).reg 5#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs25_t0]
  have hs27_t1 : s27.reg 6#5 = BitVec.ofNat 64 (24 + 8 * validatorsCount m a) := by
    rw [hs27_eq]; change (cpuPut (cpuAdvance s26 2) 6#5 (s26.reg 6#5 + (0x18#6 : BitVec 6).signExtend 64)).reg 6#5 = _
    rw [cpuPut_reg_eq (by decide), hs26_t1, show ((0x18#6 : BitVec 6).signExtend 64) = 24#64 by decide]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  -- +12: bltu t0, t1, +100
  obtain ⟨m28, hs27, hb28, hv28'⟩ := step_bltu m27 s27 e.base (pre2Off a.preset + 12) (hPreLen 16 (by omega))
    (presetText_le_fetchText a.preset) (by omega) 0x0662e263#32
    (by rw [show pre2Off a.preset + 12 + 3 = pre2Off a.preset + 15 from by omega,
        show pre2Off a.preset + 12 + 2 = pre2Off a.preset + 14 from by omega,
        show pre2Off a.preset + 12 + 1 = pre2Off a.preset + 13 from by omega]
        exact linkedByte_bltu100 a.preset hi20 lo12)
    (by decide) 100#13 6#5 5#5 (by decide) (dec_bltu100 m27 hb27.bare) hb27 hv27
    (hs27_mem ▸ hPl23) hImg hs27_pc
  obtain ⟨s28, hs28_eq⟩ := cpuStep_opaque s27 iBltu100
  have hv28 : StateAgrees e.canRead m28 s28 := hs28_eq ▸ hv28'
  have hCond : decide ((s27.reg 5#5).toNat < (s27.reg 6#5).toNat) = isSmall := by
    dsimp only [isSmall]
    rw [hs27_t0, hs27_t1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold listSize
    rw [Nat.mod_eq_of_lt (u64At_lt m a.out), Nat.mod_eq_of_lt (outReq_lt_2p64 hEnt)]
  have hs28_pc : s28.pc =
      e.base + BitVec.ofNat 64 (if isSmall then pre2Off a.preset + 112 else pre2Off a.preset + 16) := by
    rw [hs28_eq]
    change (if (s27.reg 5#5).toNat < (s27.reg 6#5).toNat then { s27 with pc := s27.pc + (100#13).signExtend 64 }
      else cpuAdvance s27 4).pc = _
    by_cases hc : listSize m a.out < 24 + 8 * validatorsCount m a
    · have hlt : (s27.reg 5#5).toNat < (s27.reg 6#5).toNat := by
        have := congrArg (· = true) hCond; simp [isSmall, hc] at this; exact this
      simp [hlt, isSmall, hc, hs27_pc, show (100#13 : BitVec 13).signExtend 64 = 100#64 by decide,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    · have hnlt : ¬((s27.reg 5#5).toNat < (s27.reg 6#5).toNat) := by
        have := congrArg (· = true) hCond; simp [isSmall, hc] at this; omega
      simp [hnlt, isSmall, hc, cpuAdvance, hs27_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs28_mem : s28.mem = s23.mem := by
    rw [hs28_eq]
    change (if (s27.reg 5#5).toNat < (s27.reg 6#5).toNat then { s27 with pc := _ } else cpuAdvance s27 4).mem = _
    split <;> exact hs27_mem
  have hs28_reg (r : Reg) (hr5 : r ≠ 5#5) (hr6 : r ≠ 6#5) (hr20 : r ≠ 20#5) : s28.reg r = s23.reg r := by
    have hs27_r : s27.reg r = s23.reg r := by
      rw [hs27_eq]; change (cpuPut _ 6#5 _).reg r = _; rw [cpuPut_reg_ne hr6, cpuAdvance_reg, hs26_eq]
      change (cpuPut _ 6#5 _).reg r = _; rw [cpuPut_reg_ne hr6, cpuAdvance_reg, hs25_eq]
      change (cpuPut _ 5#5 _).reg r = _; rw [cpuPut_reg_ne hr5, cpuAdvance_reg, hs24_eq]
      change (cpuPut _ 20#5 _).reg r = _; rw [cpuPut_reg_ne hr20, cpuAdvance_reg]
    rw [hs28_eq]
    change (if (s27.reg 5#5).toNat < (s27.reg 6#5).toNat then { s27 with pc := _ } else cpuAdvance s27 4).reg r = _
    split <;> exact hs27_r
  have hs28_s4 : s28.reg 20#5 = addr (a.state + validatorsPartOffset m a) := by
    have hs27_s4 : s27.reg 20#5 = addr (a.state + validatorsPartOffset m a) := by
      rw [hs27_eq]; change (cpuPut _ 6#5 _).reg 20#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs26_eq]
      change (cpuPut _ 6#5 _).reg 20#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs25_eq]
      change (cpuPut _ 5#5 _).reg 20#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs24_s4]
    rw [hs28_eq]
    change (if (s27.reg 5#5).toNat < (s27.reg 6#5).toNat then { s27 with pc := _ } else cpuAdvance s27 4).reg 20#5 = _
    split <;> exact hs27_s4
  let evs : List Event :=
    [mkEvent s23 (iCadd 20#5 9#5), mkEvent s24 (iLd 0#12 19#5 5#5),
     mkEvent s25 (iSlli3 21#5 6#5), mkEvent s26 (iCaddi 0x18#6 6#5), mkEvent s27 iBltu100]
  have hLdOut : dataAccessesAt s24 (iLd 0#12 19#5 5#5) = [{ write := false, address := addr a.out, bytes := 8 }] := by
    simp [dataAccessesAt, hs24_s3]
  have hdbF : dataBytes e false evs = (addr8 a.out).filter (pubFilter e) := by
    dsimp only [evs]
    exact dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s23 (iCadd 20#5 9#5) = [] by rfl))
      (dataBytes_cons_keep (by rw [dataBytes_single_addr8 hLdOut]; rfl)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s25 (iSlli3 21#5 6#5) = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s26 (iCaddi 0x18#6 6#5) = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s27 iBltu100 = [] by rfl)))))
  have hdbT : dataBytes e true evs = [] := by
    dsimp only [evs]
    exact dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s23 (iCadd 20#5 9#5) = [] by rfl))
      (dataBytes_cons_nil (by rw [dataBytes_single_addr8 hLdOut]; rfl)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s25 (iSlli3 21#5 6#5) = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s26 (iCaddi 0x18#6 6#5) = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s27 iBltu100 = [] by rfl)))))
  refine ⟨m28, s28, evs, hb28, hv28, hs28_pc,
    (hs28_reg 2#5 (by decide) (by decide) (by decide)).trans hSp23,
    (hs28_reg 9#5 (by decide) (by decide) (by decide)).trans hS1_23,
    (hs28_reg 18#5 (by decide) (by decide) (by decide)).trans hS2_23,
    (hs28_reg 19#5 (by decide) (by decide) (by decide)).trans hS3_23,
    hs28_s4,
    (hs28_reg 21#5 (by decide) (by decide) (by decide)).trans hS5_23,
    (hs28_reg 8#5 (by decide) (by decide) (by decide)).trans hS8_23,
    (hs28_reg 27#5 (by decide) (by decide) (by decide)).trans hS27_23,
    ⟨(hs28_reg 3#5 (by decide) (by decide) (by decide)).trans hGpTp_23.1,
     (hs28_reg 4#5 (by decide) (by decide) (by decide)).trans hGpTp_23.2⟩,
    hs28_mem ▸ hSaved, fun p hp => hs28_mem ▸ hOutMem p hp, hs28_mem ▸ hPl23,
    rfl, ?_, ?_, hdbF, hdbT, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    have hs24_sp : s24.reg 2#5 = sp1 := hs24_eq ▸ (by change (cpuPut _ 20#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hSp23])
    have hs25_sp : s25.reg 2#5 = sp1 := hs25_eq ▸ (by change (cpuPut _ 5#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs24_sp])
    have hs26_sp : s26.reg 2#5 = sp1 := hs26_eq ▸ (by change (cpuPut _ 6#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs25_sp])
    have hs27_sp : s27.reg 2#5 = sp1 := hs27_eq ▸ (by change (cpuPut _ 6#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs26_sp])
    rcases hev with rfl|rfl|rfl|rfl|rfl
    · exact hSp23
    · exact hs24_sp
    · exact hs25_sp
    · exact hs26_sp
    · exact hs27_sp
  · intro mEnd sEnd evTail hTail
    exact .step (fun _ => rfl) hs23 hs24_eq hv24
      (.step (fun _ => rfl) hs24 hs25_eq hv25
      (.step (fun _ => rfl) hs25 hs26_eq hv26
      (.step (fun _ => rfl) hs26 hs27_eq hv27
      (.step (fun _ => rfl) hs27 hs28_eq hv28 hTail))))

private theorem eval_epil_1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (_hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (off : Nat) (hOffEq : off = pre2Off a.preset + 86 ∨ off = pre2Off a.preset + 114)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hPc0 : s0.pc = e.base + BitVec.ofNat 64 off)
    (hSp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS8_0 : s0.reg 8#5 = e.cpu.reg 8#5) (hS27_0 : s0.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_0 : s0.reg 3#5 = e.cpu.reg 3#5 ∧ s0.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs s0.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hPl0 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s0.mem) :
    let sp1 := e.cpu.reg 2#5 - 112#64
    ∃ m7 s7 evs,
      ScalarBoard m7 ∧ StateAgrees e.canRead m7 s7 ∧
      s7.pc = e.base + BitVec.ofNat 64 (off + 14) ∧
      s7.reg 2#5 = sp1 ∧
      s7.reg 10#5 = s0.reg 10#5 ∧
      s7.reg 8#5 = e.cpu.reg 8#5 ∧ s7.reg 27#5 = e.cpu.reg 27#5 ∧
      (s7.reg 3#5 = e.cpu.reg 3#5 ∧ s7.reg 4#5 = e.cpu.reg 4#5) ∧
      s7.reg 1#5 = e.cpu.reg 1#5 ∧ s7.reg 9#5 = e.cpu.reg 9#5 ∧
      s7.reg 18#5 = e.cpu.reg 18#5 ∧ s7.reg 19#5 = e.cpu.reg 19#5 ∧
      s7.reg 20#5 = e.cpu.reg 20#5 ∧ s7.reg 21#5 = e.cpu.reg 21#5 ∧
      s7.reg 22#5 = e.cpu.reg 22#5 ∧
      s7.mem = s0.mem ∧
      evs.length = 7 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m7 s7 mEnd sEnd evTail →
        SailDWalk e.canRead 0 m0 s0 mEnd sEnd (evs ++ evTail)) := by
  intro sp1
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hAdm.stackRAM; change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by
    have hram := hAdm.stackRAM; rw [hsp2] at hram; omega
  have hsp1_nat : sp1.toNat = (e.cpu.reg 2#5).toNat - 112 := by
    dsimp only [sp1]; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hOffMod : off % 2 = 0 := by rcases hOffEq with rfl | rfl <;> cases a.preset <;> dsimp [pre2Off] <;> decide
  have hOffLen : ∀ j, j ≤ 26 → off + j ≤ presetTextBytes a.preset := by
    rcases hOffEq with rfl | rfl <;> cases a.preset <;> dsimp [pre2Off, presetTextBytes] <;> intro j hj <;> omega
  have hOffFetch : ∀ j, j ≤ 24 → off + j + 4 ≤ fetchTextBytes a.preset := by
    rcases hOffEq with rfl | rfl <;> cases a.preset <;> dsimp [pre2Off, fetchTextBytes, presetTextBytes] <;> intro j hj <;> omega
  have hByte2 (j : Nat) (hj : j ≤ 24) :
      linkedByte a.preset hi20 lo12 (off + j + 1) +++ linkedByte a.preset hi20 lo12 (off + j) =
        BitVec.ofNat 8 (((tailListB[(off - pre2Off a.preset - 68) + j + 1]?).getD default).toNat) +++
          BitVec.ofNat 8 (((tailListB[(off - pre2Off a.preset - 68) + j]?).getD default).toNat) := by
    rcases hOffEq with rfl | rfl
    · have hk1 : pre2Off a.preset + 86 + j + 1 = pre2Off a.preset + (86 + j + 1) := by omega
      have hk0 : pre2Off a.preset + 86 + j = pre2Off a.preset + (86 + j) := by omega
      have he1 : pre2Off a.preset + 86 - pre2Off a.preset - 68 + j + 1 = 86 + j + 1 - 68 := by omega
      have he0 : pre2Off a.preset + 86 - pre2Off a.preset - 68 + j = 86 + j - 68 := by omega
      rw [hk1, hk0, he1, he0,
        linkedByte_tail_unreloc a.preset hi20 lo12 (86 + j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        linkedByte_tail_unreloc a.preset hi20 lo12 (86 + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        bytes0_tailB_eq_at (86 + j + 1) (by omega), bytes0_tailB_eq_at (86 + j) (by omega)]
    · have hk1 : pre2Off a.preset + 114 + j + 1 = pre2Off a.preset + (114 + j + 1) := by omega
      have hk0 : pre2Off a.preset + 114 + j = pre2Off a.preset + (114 + j) := by omega
      have he1 : pre2Off a.preset + 114 - pre2Off a.preset - 68 + j + 1 = 114 + j + 1 - 68 := by omega
      have he0 : pre2Off a.preset + 114 - pre2Off a.preset - 68 + j = 114 + j - 68 := by omega
      rw [hk1, hk0, he1, he0,
        linkedByte_tail_unreloc a.preset hi20 lo12 (114 + j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        linkedByte_tail_unreloc a.preset hi20 lo12 (114 + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        bytes0_tailB_eq_at (114 + j + 1) (by omega), bytes0_tailB_eq_at (114 + j) (by omega)]
  have hB2_eq (j : Nat) (hj : j ≤ 24) (w16 : BitVec 16)
      (h1 : BitVec.ofNat 8 (((tailListB[86 - 68 + j + 1]?).getD default).toNat) +++
            BitVec.ofNat 8 (((tailListB[86 - 68 + j]?).getD default).toNat) = w16)
      (h2 : BitVec.ofNat 8 (((tailListB[114 - 68 + j + 1]?).getD default).toNat) +++
            BitVec.ofNat 8 (((tailListB[114 - 68 + j]?).getD default).toNat) = w16) :
      linkedByte a.preset hi20 lo12 (off + j + 1) +++ linkedByte a.preset hi20 lo12 (off + j) = w16 := by
    rw [hByte2 j hj]
    rcases hOffEq with rfl | rfl
    · rw [show pre2Off a.preset + 86 - pre2Off a.preset - 68 + j + 1 = 86 - 68 + j + 1 by omega,
        show pre2Off a.preset + 86 - pre2Off a.preset - 68 + j = 86 - 68 + j by omega]; exact h1
    · rw [show pre2Off a.preset + 114 - pre2Off a.preset - 68 + j + 1 = 114 - 68 + j + 1 by omega,
        show pre2Off a.preset + 114 - pre2Off a.preset - 68 + j = 114 - 68 + j by omega]; exact h2
  -- +0..+20: 11 c.ldsp
  obtain ⟨m1, hs0, hb1, hv1⟩ := step_c_ldsp_stack hFix hAdm m0 s0 off (hOffLen 2 (by omega))
    (hOffFetch 0 (by omega)) hOffMod 0x60c2#16 (hB2_eq 0 (by omega) _ (by decide) (by decide)) (by decide)
    2#6 1#5 (dec_ldsp_2 m0 hb0.bare) hb0 hv0 hPl0 hPc0 hSp0 16 (by decide) (by omega) (by decide)
  let s1 := cpuStep s0 (iCldsp 2#6 1#5)
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (off + 2) := by
    simp [s1, cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hPc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_sp : s1.reg 2#5 = sp1 := by
    change (cpuPut _ 1#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hSp0]
  have hs1_mem : s1.mem = s0.mem := by simp [s1, cpuStep, cpuAdvance_mem, cpuPut_mem]
  obtain ⟨m2, hs1, hb2, hv2⟩ := step_c_ldsp_stack hFix hAdm m1 s1 (off + 2) (hOffLen 4 (by omega))
    (hOffFetch 2 (by omega)) (by omega) 0x64e2#16 (hB2_eq 2 (by omega) _ (by decide) (by decide)) (by decide)
    3#6 9#5 (dec_ldsp_3 m1 hb1.bare) hb1 hv1 (hs1_mem ▸ hPl0) hs1_pc hs1_sp 24 (by decide) (by omega) (by decide)
  let s2 := cpuStep s1 (iCldsp 3#6 9#5)
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (off + 4) := by
    simp [s2, cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_sp : s2.reg 2#5 = sp1 := by
    change (cpuPut _ 9#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs1_sp]
  have hs2_mem : s2.mem = s0.mem := by simp [s2, cpuStep, cpuAdvance_mem, cpuPut_mem, hs1_mem]
  obtain ⟨m3, hs2, hb3, hv3⟩ := step_c_ldsp_stack hFix hAdm m2 s2 (off + 4) (hOffLen 6 (by omega))
    (hOffFetch 4 (by omega)) (by omega) 0x7902#16 (hB2_eq 4 (by omega) _ (by decide) (by decide)) (by decide)
    4#6 18#5 (dec_ldsp_4 m2 hb2.bare) hb2 hv2 (hs2_mem ▸ hPl0) hs2_pc hs2_sp 32 (by decide) (by omega) (by decide)
  let s3 := cpuStep s2 (iCldsp 4#6 18#5)
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (off + 6) := by
    simp [s3, cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_sp : s3.reg 2#5 = sp1 := by
    change (cpuPut _ 18#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs2_sp]
  have hs3_mem : s3.mem = s0.mem := by simp [s3, cpuStep, cpuAdvance_mem, cpuPut_mem, hs2_mem]
  obtain ⟨m4, hs3, hb4, hv4⟩ := step_c_ldsp_stack hFix hAdm m3 s3 (off + 6) (hOffLen 8 (by omega))
    (hOffFetch 6 (by omega)) (by omega) 0x79a2#16 (hB2_eq 6 (by omega) _ (by decide) (by decide)) (by decide)
    5#6 19#5 (dec_ldsp_5 m3 hb3.bare) hb3 hv3 (hs3_mem ▸ hPl0) hs3_pc hs3_sp 40 (by decide) (by omega) (by decide)
  let s4 := cpuStep s3 (iCldsp 5#6 19#5)
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (off + 8) := by
    simp [s4, cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_sp : s4.reg 2#5 = sp1 := by
    change (cpuPut _ 19#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs3_sp]
  have hs4_mem : s4.mem = s0.mem := by simp [s4, cpuStep, cpuAdvance_mem, cpuPut_mem, hs3_mem]
  obtain ⟨m5, hs4, hb5, hv5⟩ := step_c_ldsp_stack hFix hAdm m4 s4 (off + 8) (hOffLen 10 (by omega))
    (hOffFetch 8 (by omega)) (by omega) 0x7a42#16 (hB2_eq 8 (by omega) _ (by decide) (by decide)) (by decide)
    6#6 20#5 (dec_ldsp_6 m4 hb4.bare) hb4 hv4 (hs4_mem ▸ hPl0) hs4_pc hs4_sp 48 (by decide) (by omega) (by decide)
  let s5 := cpuStep s4 (iCldsp 6#6 20#5)
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (off + 10) := by
    simp [s5, cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_sp : s5.reg 2#5 = sp1 := by
    change (cpuPut _ 20#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs4_sp]
  have hs5_mem : s5.mem = s0.mem := by simp [s5, cpuStep, cpuAdvance_mem, cpuPut_mem, hs4_mem]
  obtain ⟨m6, hs5, hb6, hv6⟩ := step_c_ldsp_stack hFix hAdm m5 s5 (off + 10) (hOffLen 12 (by omega))
    (hOffFetch 10 (by omega)) (by omega) 0x7ae2#16 (hB2_eq 10 (by omega) _ (by decide) (by decide)) (by decide)
    7#6 21#5 (dec_ldsp_7 m5 hb5.bare) hb5 hv5 (hs5_mem ▸ hPl0) hs5_pc hs5_sp 56 (by decide) (by omega) (by decide)
  let s6 := cpuStep s5 (iCldsp 7#6 21#5)
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (off + 12) := by
    simp [s6, cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_sp : s6.reg 2#5 = sp1 := by
    change (cpuPut _ 21#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs5_sp]
  have hs6_mem : s6.mem = s0.mem := by simp [s6, cpuStep, cpuAdvance_mem, cpuPut_mem, hs5_mem]
  obtain ⟨m7, hs6, hb7, hv7⟩ := step_c_ldsp_stack hFix hAdm m6 s6 (off + 12) (hOffLen 14 (by omega))
    (hOffFetch 12 (by omega)) (by omega) 0x6b06#16 (hB2_eq 12 (by omega) _ (by decide) (by decide)) (by decide)
    8#6 22#5 (dec_ldsp_8 m6 hb6.bare) hb6 hv6 (hs6_mem ▸ hPl0) hs6_pc hs6_sp 64 (by decide) (by omega) (by decide)
  let s7 := cpuStep s6 (iCldsp 8#6 22#5)
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (off + 14) := by
    simp [s7, cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_sp : s7.reg 2#5 = sp1 := by
    change (cpuPut _ 22#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs6_sp]
  have hs7_mem : s7.mem = s0.mem := by simp [s7, cpuStep, cpuAdvance_mem, cpuPut_mem, hs6_mem]
  have hs7_pres {r : Reg} (hr : r ≠ 1#5 ∧ r ≠ 9#5 ∧ r ≠ 18#5 ∧ r ≠ 19#5 ∧ r ≠ 20#5 ∧ r ≠ 21#5 ∧ r ≠ 22#5) :
      s7.reg r = s0.reg r := by
    change (cpuPut _ 22#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.2.2.2.2.2, cpuAdvance_reg]
    change (cpuPut _ 21#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.2.2.2.2.1, cpuAdvance_reg]
    change (cpuPut _ 20#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.2.2.2.1, cpuAdvance_reg]
    change (cpuPut _ 19#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.2.2.1, cpuAdvance_reg]
    change (cpuPut _ 18#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.2.1, cpuAdvance_reg]
    change (cpuPut _ 9#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.1, cpuAdvance_reg]
    change (cpuPut _ 1#5 _).reg r = _; rw [cpuPut_reg_ne hr.1, cpuAdvance_reg]
  have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut _ 22#5 _).reg 1#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 21#5 _).reg 1#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 20#5 _).reg 1#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 19#5 _).reg 1#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 18#5 _).reg 1#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 9#5 _).reg 1#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 1#5 _).reg 1#5 = _; rw [cpuPut_reg_eq (by decide), hSp0,
      show (zero_extend (m := 12) (2#6 +++ 0b000#3)).signExtend 64 = 16#64 by decide]; exact hSaved.1
  have hs7_9 : s7.reg 9#5 = e.cpu.reg 9#5 := by
    change (cpuPut _ 22#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 21#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 20#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 19#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 18#5 _).reg 9#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 9#5 _).reg 9#5 = _; rw [cpuPut_reg_eq (by decide), hs1_mem, hs1_sp,
      show (zero_extend (m := 12) (3#6 +++ 0b000#3)).signExtend 64 = 24#64 by decide]; exact hSaved.2.1
  have hs7_18 : s7.reg 18#5 = e.cpu.reg 18#5 := by
    change (cpuPut _ 22#5 _).reg 18#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 21#5 _).reg 18#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 20#5 _).reg 18#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 19#5 _).reg 18#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 18#5 _).reg 18#5 = _; rw [cpuPut_reg_eq (by decide), hs2_mem, hs2_sp,
      show (zero_extend (m := 12) (4#6 +++ 0b000#3)).signExtend 64 = 32#64 by decide]; exact hSaved.2.2.1
  have hs7_19 : s7.reg 19#5 = e.cpu.reg 19#5 := by
    change (cpuPut _ 22#5 _).reg 19#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 21#5 _).reg 19#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 20#5 _).reg 19#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 19#5 _).reg 19#5 = _; rw [cpuPut_reg_eq (by decide), hs3_mem, hs3_sp,
      show (zero_extend (m := 12) (5#6 +++ 0b000#3)).signExtend 64 = 40#64 by decide]; exact hSaved.2.2.2.1
  have hs7_20 : s7.reg 20#5 = e.cpu.reg 20#5 := by
    change (cpuPut _ 22#5 _).reg 20#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 21#5 _).reg 20#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 20#5 _).reg 20#5 = _; rw [cpuPut_reg_eq (by decide), hs4_mem, hs4_sp,
      show (zero_extend (m := 12) (6#6 +++ 0b000#3)).signExtend 64 = 48#64 by decide]; exact hSaved.2.2.2.2.1
  have hs7_21 : s7.reg 21#5 = e.cpu.reg 21#5 := by
    change (cpuPut _ 22#5 _).reg 21#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]
    change (cpuPut _ 21#5 _).reg 21#5 = _; rw [cpuPut_reg_eq (by decide), hs5_mem, hs5_sp,
      show (zero_extend (m := 12) (7#6 +++ 0b000#3)).signExtend 64 = 56#64 by decide]; exact hSaved.2.2.2.2.2.1
  have hs7_22 : s7.reg 22#5 = e.cpu.reg 22#5 := by
    change (cpuPut _ 22#5 _).reg 22#5 = _; rw [cpuPut_reg_eq (by decide), hs6_mem, hs6_sp,
      show (zero_extend (m := 12) (8#6 +++ 0b000#3)).signExtend 64 = 64#64 by decide]; exact hSaved.2.2.2.2.2.2.1
  let evs : List Event :=
    [mkEvent s0 (iCldsp 2#6 1#5), mkEvent s1 (iCldsp 3#6 9#5), mkEvent s2 (iCldsp 4#6 18#5),
     mkEvent s3 (iCldsp 5#6 19#5), mkEvent s4 (iCldsp 6#6 20#5), mkEvent s5 (iCldsp 7#6 21#5),
     mkEvent s6 (iCldsp 8#6 22#5)]
  have hld_acc (sk : CPU) (u : BitVec 6) (rd : Reg) (uNat : Nat)
      (hsk_sp : sk.reg 2#5 = sp1)
      (huNat : (zero_extend (m := 12) (u +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 uNat)
      (huBd : uNat + 8 ≤ 112) (w : Bool) :
      dataBytes e w [mkEvent sk (iCldsp u rd)] = [] := by
    apply dataBytes_single_stack (b := false) (p := sp1 + BitVec.ofNat 64 uNat)
    · simp [dataAccessesAt, hsk_sp, huNat]
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stack_within hb112 rfl (by omega) hlo hhi
  have hdb (w : Bool) : dataBytes e w evs = [] := by
    dsimp only [evs]
    exact dataBytes_cons_nil (hld_acc s0 2#6 1#5 16 hSp0 (by decide) (by omega) w)
      (dataBytes_cons_nil (hld_acc s1 3#6 9#5 24 hs1_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hld_acc s2 4#6 18#5 32 hs2_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hld_acc s3 5#6 19#5 40 hs3_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hld_acc s4 6#6 20#5 48 hs4_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hld_acc s5 7#6 21#5 56 hs5_sp (by decide) (by omega) w)
      (hld_acc s6 8#6 22#5 64 hs6_sp (by decide) (by omega) w))))))
  have hsp_sub112 : (e.cpu.reg 2 - sp1).toNat ≤ 112 := by
    have heq : e.cpu.reg 2 - sp1 = 112#64 := by
      dsimp only [sp1]; rw [hsp2]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega), hsp1_nat]
      simp [BitVec.toNat_ofNat]; omega
    rw [heq]; decide
  refine ⟨m7, s7, evs, hb7, hv7, hs7_pc, hs7_sp,
    hs7_pres ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    (hs7_pres ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans hS8_0,
    (hs7_pres ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans hS27_0,
    ⟨(hs7_pres ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans hGpTp_0.1,
     (hs7_pres ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩).trans hGpTp_0.2⟩,
    hs7_1, hs7_9, hs7_18, hs7_19, hs7_20, hs7_21, hs7_22, hs7_mem, rfl, ?_, ?_, hdb false, hdb true, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (e.cpu.reg 2 - s0.reg 2#5).toNat ≤ 112; rw [hSp0]; exact hsp_sub112
    · change (e.cpu.reg 2 - s1.reg 2#5).toNat ≤ 112; rw [hs1_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s2.reg 2#5).toNat ≤ 112; rw [hs2_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s3.reg 2#5).toNat ≤ 112; rw [hs3_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s4.reg 2#5).toNat ≤ 112; rw [hs4_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s5.reg 2#5).toNat ≤ 112; rw [hs5_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s6.reg 2#5).toNat ≤ 112; rw [hs6_sp]; exact hsp_sub112
  · intro mEnd sEnd evTail hTail
    exact .step (fun _ => rfl) hs0 rfl hv1
      (.step (fun _ => rfl) hs1 rfl hv2
      (.step (fun _ => rfl) hs2 rfl hv3
      (.step (fun _ => rfl) hs3 rfl hv4
      (.step (fun _ => rfl) hs4 rfl hv5
      (.step (fun _ => rfl) hs5 rfl hv6
      (.step (fun _ => rfl) hs6 rfl hv7 hTail))))))

private theorem eval_epil_2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (_hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (off : Nat) (hOffEq : off = pre2Off a.preset + 86 ∨ off = pre2Off a.preset + 114)
    (m7 : SailMachine) (s7 : CPU)
    (hb7 : ScalarBoard m7) (hv7 : StateAgrees e.canRead m7 s7)
    (hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (off + 14))
    (hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hs7_8 : s7.reg 8#5 = e.cpu.reg 8#5) (hs7_27 : s7.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_7 : s7.reg 3#5 = e.cpu.reg 3#5 ∧ s7.reg 4#5 = e.cpu.reg 4#5)
    (hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5) (hs7_9 : s7.reg 9#5 = e.cpu.reg 9#5)
    (hs7_18 : s7.reg 18#5 = e.cpu.reg 18#5) (hs7_19 : s7.reg 19#5 = e.cpu.reg 19#5)
    (hs7_20 : s7.reg 20#5 = e.cpu.reg 20#5) (hs7_21 : s7.reg 21#5 = e.cpu.reg 21#5)
    (hs7_22 : s7.reg 22#5 = e.cpu.reg 22#5)
    (hSaved : SavedRegs s7.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hPl7 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s7.mem) :
    let _sp1 := e.cpu.reg 2#5 - 112#64
    ∃ mEnd sEnd evs,
      SailDWalk e.canRead 0 m7 s7 mEnd sEnd evs ∧
      sEnd.pc = e.cpu.reg 1#5 ∧
      sEnd.reg 10#5 = s7.reg 10#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sEnd.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sEnd.mem = s7.mem ∧
      evs.length = 6 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] := by
  intro sp1
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hAdm.stackRAM; change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by
    have hram := hAdm.stackRAM; rw [hsp2] at hram; omega
  have hsp1_nat : sp1.toNat = (e.cpu.reg 2#5).toNat - 112 := by
    dsimp only [sp1]; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hOffMod : off % 2 = 0 := by rcases hOffEq with rfl | rfl <;> cases a.preset <;> dsimp [pre2Off] <;> decide
  have hOffLen : ∀ j, j ≤ 26 → off + j ≤ presetTextBytes a.preset := by
    rcases hOffEq with rfl | rfl <;> cases a.preset <;> dsimp [pre2Off, presetTextBytes] <;> intro j hj <;> omega
  have hOffFetch : ∀ j, j ≤ 24 → off + j + 4 ≤ fetchTextBytes a.preset := by
    rcases hOffEq with rfl | rfl <;> cases a.preset <;> dsimp [pre2Off, fetchTextBytes, presetTextBytes] <;> intro j hj <;> omega
  have hB2_eq (j : Nat) (hj : 14 ≤ j ∧ j ≤ 24) (w16 : BitVec 16)
      (h1 : BitVec.ofNat 8 (((tailListB[86 - 68 + j + 1]?).getD default).toNat) +++
            BitVec.ofNat 8 (((tailListB[86 - 68 + j]?).getD default).toNat) = w16)
      (h2 : BitVec.ofNat 8 (((tailListB[114 - 68 + j + 1]?).getD default).toNat) +++
            BitVec.ofNat 8 (((tailListB[114 - 68 + j]?).getD default).toNat) = w16) :
      linkedByte a.preset hi20 lo12 (off + j + 1) +++ linkedByte a.preset hi20 lo12 (off + j) = w16 := by
    rcases hOffEq with rfl | rfl
    · have hk1 : pre2Off a.preset + 86 + j + 1 = pre2Off a.preset + (86 + j + 1) := by omega
      have hk0 : pre2Off a.preset + 86 + j = pre2Off a.preset + (86 + j) := by omega
      rw [hk1, hk0,
        linkedByte_tail_unreloc a.preset hi20 lo12 (86 + j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        linkedByte_tail_unreloc a.preset hi20 lo12 (86 + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        bytes0_tailB_eq_at (86 + j + 1) (by omega), bytes0_tailB_eq_at (86 + j) (by omega)]
      simpa [show 86 + j + 1 - 68 = 86 - 68 + j + 1 by omega, show 86 + j - 68 = 86 - 68 + j by omega] using h1
    · have hk1 : pre2Off a.preset + 114 + j + 1 = pre2Off a.preset + (114 + j + 1) := by omega
      have hk0 : pre2Off a.preset + 114 + j = pre2Off a.preset + (114 + j) := by omega
      rw [hk1, hk0,
        linkedByte_tail_unreloc a.preset hi20 lo12 (114 + j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        linkedByte_tail_unreloc a.preset hi20 lo12 (114 + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        bytes0_tailB_eq_at (114 + j + 1) (by omega), bytes0_tailB_eq_at (114 + j) (by omega)]
      simpa [show 114 + j + 1 - 68 = 114 - 68 + j + 1 by omega, show 114 + j - 68 = 114 - 68 + j by omega] using h2
  obtain ⟨m8, hs7, hb8, hv8'⟩ := step_c_ldsp_stack hFix hAdm m7 s7 (off + 14) (hOffLen 16 (by omega))
    (hOffFetch 14 (by omega)) (by omega) 0x6ba6#16 (hB2_eq 14 (by omega) _ (by decide) (by decide)) (by decide)
    9#6 23#5 (dec_ldsp_9 m7 hb7.bare) hb7 hv7 hPl7 hs7_pc hs7_sp 72 (by decide) (by omega) (by decide)
  obtain ⟨s8, hs8_eq⟩ := cpuStep_opaque s7 (iCldsp 9#6 23#5)
  have hv8 : StateAgrees e.canRead m8 s8 := hs8_eq ▸ hv8'
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (off + 16) := by
    rw [hs8_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs8_sp : s8.reg 2#5 = sp1 := by
    rw [hs8_eq]; change (cpuPut _ 23#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs7_sp]
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; simp [cpuStep, cpuAdvance_mem, cpuPut_mem]
  obtain ⟨m9, hs8, hb9, hv9'⟩ := step_c_ldsp_stack hFix hAdm m8 s8 (off + 16) (hOffLen 18 (by omega))
    (hOffFetch 16 (by omega)) (by omega) 0x6c46#16 (hB2_eq 16 (by omega) _ (by decide) (by decide)) (by decide)
    10#6 24#5 (dec_ldsp_10 m8 hb8.bare) hb8 hv8 (hs8_mem ▸ hPl7) hs8_pc hs8_sp 80 (by decide) (by omega) (by decide)
  obtain ⟨s9, hs9_eq⟩ := cpuStep_opaque s8 (iCldsp 10#6 24#5)
  have hv9 : StateAgrees e.canRead m9 s9 := hs9_eq ▸ hv9'
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (off + 18) := by
    rw [hs9_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs9_sp : s9.reg 2#5 = sp1 := by
    rw [hs9_eq]; change (cpuPut _ 24#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs8_sp]
  have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq]; simp [cpuStep, cpuAdvance_mem, cpuPut_mem, hs8_mem]
  obtain ⟨m10, hs9, hb10, hv10'⟩ := step_c_ldsp_stack hFix hAdm m9 s9 (off + 18) (hOffLen 20 (by omega))
    (hOffFetch 18 (by omega)) (by omega) 0x6ce6#16 (hB2_eq 18 (by omega) _ (by decide) (by decide)) (by decide)
    11#6 25#5 (dec_ldsp_11 m9 hb9.bare) hb9 hv9 (hs9_mem ▸ hPl7) hs9_pc hs9_sp 88 (by decide) (by omega) (by decide)
  obtain ⟨s10, hs10_eq⟩ := cpuStep_opaque s9 (iCldsp 11#6 25#5)
  have hv10 : StateAgrees e.canRead m10 s10 := hs10_eq ▸ hv10'
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (off + 20) := by
    rw [hs10_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs10_sp : s10.reg 2#5 = sp1 := by
    rw [hs10_eq]; change (cpuPut _ 25#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs9_sp]
  have hs10_mem : s10.mem = s7.mem := by rw [hs10_eq]; simp [cpuStep, cpuAdvance_mem, cpuPut_mem, hs9_mem]
  obtain ⟨m11, hs10, hb11, hv11'⟩ := step_c_ldsp_stack hFix hAdm m10 s10 (off + 20) (hOffLen 22 (by omega))
    (hOffFetch 20 (by omega)) (by omega) 0x7d06#16 (hB2_eq 20 (by omega) _ (by decide) (by decide)) (by decide)
    12#6 26#5 (dec_ldsp_12 m10 hb10.bare) hb10 hv10 (hs10_mem ▸ hPl7) hs10_pc hs10_sp 96 (by decide) (by omega) (by decide)
  obtain ⟨s11, hs11_eq⟩ := cpuStep_opaque s10 (iCldsp 12#6 26#5)
  have hv11 : StateAgrees e.canRead m11 s11 := hs11_eq ▸ hv11'
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (off + 22) := by
    rw [hs11_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs11_sp : s11.reg 2#5 = sp1 := by
    rw [hs11_eq]; change (cpuPut _ 26#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs10_sp]
  have hs11_mem : s11.mem = s7.mem := by rw [hs11_eq]; simp [cpuStep, cpuAdvance_mem, cpuPut_mem, hs10_mem]
  -- +22: c.addi16sp sp, 112
  obtain ⟨m12, hs11, hb12, hv12'⟩ := step_c_addi16sp m11 s11 e.base (off + 22) (hOffLen 24 (by omega))
    (hOffFetch 22 (by omega)) (presetText_le_fetchText a.preset) (by omega) 0x6165#16
    (hB2_eq 22 (by omega) _ (by decide) (by decide)) (by decide) 0x07#6
    (dec_c_addi16sp_pos m11 hb11.bare) hb11 hv11 (hs11_mem ▸ hPl7) hImg hs11_pc
  obtain ⟨s12, hs12_eq⟩ := cpuStep_opaque s11 iCaddi16spPos
  have hv12 : StateAgrees e.canRead m12 s12 := hs12_eq ▸ hv12'
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (off + 24) := by
    rw [hs12_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs12_mem : s12.mem = s7.mem := by rw [hs12_eq]; simp [cpuStep, cpuAdvance_mem, cpuPut_mem, hs11_mem]
  have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs12_eq]
    change (cpuPut (cpuAdvance s11 2) 2#5 (s11.reg 2#5 + ((0x07#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64)).reg 2#5 = _
    rw [cpuPut_reg_eq (by decide), hs11_sp, show ((0x07#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64 = 112#64 by decide]
    dsimp only [sp1]; rw [BitVec.sub_add_cancel]
  have hs12_pres {r : Reg} (hr : r ≠ 2#5 ∧ r ≠ 23#5 ∧ r ≠ 24#5 ∧ r ≠ 25#5 ∧ r ≠ 26#5) :
      s12.reg r = s7.reg r := by
    rw [hs12_eq]; change (cpuPut _ 2#5 _).reg r = _; rw [cpuPut_reg_ne hr.1, cpuAdvance_reg, hs11_eq]
    change (cpuPut _ 26#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.2.2.2, cpuAdvance_reg, hs10_eq]
    change (cpuPut _ 25#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.2.2.1, cpuAdvance_reg, hs9_eq]
    change (cpuPut _ 24#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.2.1, cpuAdvance_reg, hs8_eq]
    change (cpuPut _ 23#5 _).reg r = _; rw [cpuPut_reg_ne hr.2.1, cpuAdvance_reg]
  have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 :=
    (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_1
  -- +24: c.jr ra
  obtain ⟨m13, hs12, _hb13, hv13'⟩ := step_c_jr_ra m12 s12 e.base (off + 24) (hOffLen 26 (by omega))
    (hOffFetch 24 (by omega)) (presetText_le_fetchText a.preset) (by omega)
    (hB2_eq 24 (by omega) _ (by decide) (by decide)) hb12 hv12 (hs12_mem ▸ hPl7) hImg hs12_pc
    (by rw [hs12_ra]; exact (show (e.cpu.reg 1#5).toNat % 2 = 0 from hAdm.raEven))
  obtain ⟨s13, hs13_eq⟩ := cpuStep_opaque s12 iRet
  have hv13 : StateAgrees e.canRead m13 s13 := hs13_eq ▸ hv13'
  have hs13_pc : s13.pc = e.cpu.reg 1#5 := by
    rw [hs13_eq]; change (s12.reg 1#5 &&& ~~~(1 : Addr)) = _
    rw [hs12_ra, mask1_eq_of_even _ (show (e.cpu.reg 1#5).toNat % 2 = 0 from hAdm.raEven)]
  have hs13_mem : s13.mem = s7.mem := by rw [hs13_eq]; exact hs12_mem
  have hs13_10 : s13.reg 10#5 = s7.reg 10#5 := by
    rw [hs13_eq]; exact hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hPres : ∀ r ∈ lp64dPreservedRegs, s13.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [hs13_eq]
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hs12_sp -- 2
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hGpTp_7.1 -- 3
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hGpTp_7.2 -- 4
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_8 -- 8
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_9 -- 9
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_18 -- 18
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_19 -- 19
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_20 -- 20
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_21 -- 21
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_22 -- 22
    · -- 23
      rw [show (cpuStep s12 iRet).reg 23#5 = s12.reg 23#5 from rfl,
        hs12_eq, show cpuStep s11 iCaddi16spPos = cpuPut (cpuAdvance s11 2) 2#5 (s11.reg 2#5 + ((7#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs11_eq,
        show cpuStep s10 (iCldsp 12#6 26#5) = cpuPut (cpuAdvance s10 2) 26#5 (read64Mem s10.mem (s10.reg 2#5 + (zero_extend (m := 12) (12#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs10_eq,
        show cpuStep s9 (iCldsp 11#6 25#5) = cpuPut (cpuAdvance s9 2) 25#5 (read64Mem s9.mem (s9.reg 2#5 + (zero_extend (m := 12) (11#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs9_eq,
        show cpuStep s8 (iCldsp 10#6 24#5) = cpuPut (cpuAdvance s8 2) 24#5 (read64Mem s8.mem (s8.reg 2#5 + (zero_extend (m := 12) (10#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs8_eq,
        show cpuStep s7 (iCldsp 9#6 23#5) = cpuPut (cpuAdvance s7 2) 23#5 (read64Mem s7.mem (s7.reg 2#5 + (zero_extend (m := 12) (9#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_eq (by decide), hs7_sp,
        show (zero_extend (m := 12) (9#6 +++ 0b000#3)).signExtend 64 = 72#64 by decide]; exact hSaved.2.2.2.2.2.2.2.1
    · -- 24
      rw [show (cpuStep s12 iRet).reg 24#5 = s12.reg 24#5 from rfl,
        hs12_eq, show cpuStep s11 iCaddi16spPos = cpuPut (cpuAdvance s11 2) 2#5 (s11.reg 2#5 + ((7#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs11_eq,
        show cpuStep s10 (iCldsp 12#6 26#5) = cpuPut (cpuAdvance s10 2) 26#5 (read64Mem s10.mem (s10.reg 2#5 + (zero_extend (m := 12) (12#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs10_eq,
        show cpuStep s9 (iCldsp 11#6 25#5) = cpuPut (cpuAdvance s9 2) 25#5 (read64Mem s9.mem (s9.reg 2#5 + (zero_extend (m := 12) (11#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs9_eq,
        show cpuStep s8 (iCldsp 10#6 24#5) = cpuPut (cpuAdvance s8 2) 24#5 (read64Mem s8.mem (s8.reg 2#5 + (zero_extend (m := 12) (10#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_eq (by decide), hs8_mem, hs8_sp,
        show (zero_extend (m := 12) (10#6 +++ 0b000#3)).signExtend 64 = 80#64 by decide]; exact hSaved.2.2.2.2.2.2.2.2.1
    · -- 25
      rw [show (cpuStep s12 iRet).reg 25#5 = s12.reg 25#5 from rfl,
        hs12_eq, show cpuStep s11 iCaddi16spPos = cpuPut (cpuAdvance s11 2) 2#5 (s11.reg 2#5 + ((7#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs11_eq,
        show cpuStep s10 (iCldsp 12#6 26#5) = cpuPut (cpuAdvance s10 2) 26#5 (read64Mem s10.mem (s10.reg 2#5 + (zero_extend (m := 12) (12#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs10_eq,
        show cpuStep s9 (iCldsp 11#6 25#5) = cpuPut (cpuAdvance s9 2) 25#5 (read64Mem s9.mem (s9.reg 2#5 + (zero_extend (m := 12) (11#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_eq (by decide), hs9_mem, hs9_sp,
        show (zero_extend (m := 12) (11#6 +++ 0b000#3)).signExtend 64 = 88#64 by decide]; exact hSaved.2.2.2.2.2.2.2.2.2.1
    · -- 26
      rw [show (cpuStep s12 iRet).reg 26#5 = s12.reg 26#5 from rfl,
        hs12_eq, show cpuStep s11 iCaddi16spPos = cpuPut (cpuAdvance s11 2) 2#5 (s11.reg 2#5 + ((7#6 +++ 0#4).signExtend 12 : BitVec 12).signExtend 64) from rfl,
        cpuPut_reg_ne (by decide), cpuAdvance_reg, hs11_eq,
        show cpuStep s10 (iCldsp 12#6 26#5) = cpuPut (cpuAdvance s10 2) 26#5 (read64Mem s10.mem (s10.reg 2#5 + (zero_extend (m := 12) (12#6 +++ 0b000#3)).signExtend 64)) from rfl,
        cpuPut_reg_eq (by decide), hs10_mem, hs10_sp,
        show (zero_extend (m := 12) (12#6 +++ 0b000#3)).signExtend 64 = 96#64 by decide]; exact hSaved.2.2.2.2.2.2.2.2.2.2
    · exact (hs12_pres ⟨by decide, by decide, by decide, by decide, by decide⟩).trans hs7_27 -- 27
  let evs : List Event :=
    [mkEvent s7 (iCldsp 9#6 23#5), mkEvent s8 (iCldsp 10#6 24#5),
     mkEvent s9 (iCldsp 11#6 25#5), mkEvent s10 (iCldsp 12#6 26#5),
     mkEvent s11 iCaddi16spPos, mkEvent s12 iRet]
  have hWalk : SailDWalk e.canRead 0 m7 s7 m13 s13 evs :=
    .step (fun _ => rfl) hs7 hs8_eq hv8
      (.step (fun _ => rfl) hs8 hs9_eq hv9
      (.step (fun _ => rfl) hs9 hs10_eq hv10
      (.step (fun _ => rfl) hs10 hs11_eq hv11
      (.step (fun _ => rfl) hs11 hs12_eq hv12
      (.last rfl hs12 hs13_eq hv13)))))
  have hld_acc (sk : CPU) (u : BitVec 6) (rd : Reg) (uNat : Nat)
      (hsk_sp : sk.reg 2#5 = sp1)
      (huNat : (zero_extend (m := 12) (u +++ 0b000#3)).signExtend 64 = BitVec.ofNat 64 uNat)
      (huBd : uNat + 8 ≤ 112) (w : Bool) :
      dataBytes e w [mkEvent sk (iCldsp u rd)] = [] := by
    apply dataBytes_single_stack (b := false) (p := sp1 + BitVec.ofNat 64 uNat)
    · simp [dataAccessesAt, hsk_sp, huNat]
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stack_within hb112 rfl (by omega) hlo hhi
  have hdb (w : Bool) : dataBytes e w evs = [] := by
    dsimp only [evs]
    exact dataBytes_cons_nil (hld_acc s7 9#6 23#5 72 hs7_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hld_acc s8 10#6 24#5 80 hs8_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hld_acc s9 11#6 25#5 88 hs9_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (hld_acc s10 12#6 26#5 96 hs10_sp (by decide) (by omega) w)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s11 iCaddi16spPos = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s12 iRet = [] by rfl))))))
  have hsp_sub112 : (e.cpu.reg 2 - sp1).toNat ≤ 112 := by
    have heq : e.cpu.reg 2 - sp1 = 112#64 := by
      dsimp only [sp1]; rw [hsp2]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega), hsp1_nat]
      simp [BitVec.toNat_ofNat]; omega
    rw [heq]; decide
  refine ⟨m13, s13, evs, hWalk, hs13_pc, hs13_10, hPres, hs13_mem, rfl, ?_, ?_, hdb false, hdb true⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl
    · change (e.cpu.reg 2 - s7.reg 2#5).toNat ≤ 112; rw [hs7_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s8.reg 2#5).toNat ≤ 112; rw [hs8_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s9.reg 2#5).toNat ≤ 112; rw [hs9_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s10.reg 2#5).toNat ≤ 112; rw [hs10_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s11.reg 2#5).toNat ≤ 112; rw [hs11_sp]; exact hsp_sub112
    · change (e.cpu.reg 2 - s12.reg 2#5).toNat ≤ 112; rw [hs12_sp, hsp2, BitVec.sub_self]; decide

private theorem eval_epil_restore (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (off : Nat) (hOffEq : off = pre2Off a.preset + 86 ∨ off = pre2Off a.preset + 114)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hPc0 : s0.pc = e.base + BitVec.ofNat 64 off)
    (hSp0 : s0.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS8_0 : s0.reg 8#5 = e.cpu.reg 8#5) (hS27_0 : s0.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_0 : s0.reg 3#5 = e.cpu.reg 3#5 ∧ s0.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs s0.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hPl0 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s0.mem) :
    ∃ mEnd sEnd evs,
      SailDWalk e.canRead 0 m0 s0 mEnd sEnd evs ∧
      sEnd.pc = e.cpu.reg 1#5 ∧
      sEnd.reg 10#5 = s0.reg 10#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sEnd.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sEnd.mem = s0.mem ∧
      evs.length = 13 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] := by
  obtain ⟨m7, s7, ev1, hb7, hv7, hPc7, hSp7, h10_7, h8_7, h27_7, hGpTp_7, h1_7, h9_7, h18_7, h19_7,
      h20_7, h21_7, h22_7, hMem7, hLen1, hTgt1, hStk1, hF1, hT1, hWalk1⟩ :=
    eval_epil_1 e m a hi20 lo12 hEnt hFix hAdm off hOffEq m0 s0 hb0 hv0 hPc0 hSp0 hS8_0 hS27_0 hGpTp_0 hSaved hPl0
  obtain ⟨mEnd, sEnd, ev2, hWalk2, hPc, h10, hPres, hMem, hLen2, hTgt2, hStk2, hF2, hT2⟩ :=
    eval_epil_2 e m a hi20 lo12 hEnt hFix hAdm off hOffEq m7 s7 hb7 hv7 hPc7 hSp7 h8_7 h27_7 hGpTp_7
      h1_7 h9_7 h18_7 h19_7 h20_7 h21_7 h22_7 (hMem7 ▸ hSaved) (hMem7 ▸ hPl0)
  refine ⟨mEnd, sEnd, ev1 ++ ev2, hWalk1 hWalk2, hPc, h10.trans h10_7, hPres, hMem.trans hMem7,
    by simp [hLen1, hLen2],
    fun ev hev => (List.mem_append.mp hev).elim (hTgt1 ev) (hTgt2 ev),
    fun ev hev => (List.mem_append.mp hev).elim (hStk1 ev) (hStk2 ev),
    by rw [dataBytes_append, hF1, hF2]; rfl,
    by rw [dataBytes_append, hT1, hT2]; rfl⟩

private theorem eval_tooSmall (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m28 : SailMachine) (s28 : CPU)
    (hb28 : ScalarBoard m28) (hv28 : StateAgrees e.canRead m28 s28)
    (hPc28 : s28.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 112))
    (hSp28 : s28.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS8_28 : s28.reg 8#5 = e.cpu.reg 8#5) (hS27_28 : s28.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_28 : s28.reg 3#5 = e.cpu.reg 3#5 ∧ s28.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs s28.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hPl28 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s28.mem) :
    ∃ mEnd sEnd evs,
      SailDWalk e.canRead 0 m28 s28 mEnd sEnd evs ∧
      sEnd.pc = e.cpu.reg 1#5 ∧
      sEnd.reg 10#5 = 1#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sEnd.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      sEnd.mem = s28.mem ∧
      evs.length = 14 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] := by
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hPreLen : pre2Off a.preset + 114 ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp [pre2Off, presetTextBytes] <;> decide
  have hFetchLen : pre2Off a.preset + 116 ≤ fetchTextBytes a.preset := by
    cases a.preset <;> dsimp [pre2Off, fetchTextBytes, presetTextBytes] <;> decide
  have hMod : (pre2Off a.preset + 112) % 2 = 0 := by cases a.preset <;> dsimp [pre2Off] <;> decide
  have hh : linkedByte a.preset hi20 lo12 (pre2Off a.preset + 112 + 1) +++
      linkedByte a.preset hi20 lo12 (pre2Off a.preset + 112) = 0x4505#16 := by
    rw [show pre2Off a.preset + 112 + 1 = pre2Off a.preset + 113 from by omega,
      linkedByte_tail_unreloc a.preset hi20 lo12 113 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 112 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailB_eq_at 113 (by omega), bytes0_tailB_eq_at 112 (by omega)]
    decide
  obtain ⟨m29, hs28, hb29, hv29⟩ := step_c_li m28 s28 e.base (pre2Off a.preset + 112) hPreLen
    hFetchLen (presetText_le_fetchText a.preset) hMod 0x4505#16 hh (by decide) 1#6 10#5
    (dec_cli_a0_1 m28 hb28.bare) hb28 hv28 hPl28 hImg hPc28
  let s29 := cpuStep s28 (iCli 1#6 10#5)
  have hs29_pc : s29.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 114) := by
    simp [s29, cpuStep, cpuAdvance, cpuPut, instBytes, hPc28, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs29_mem : s29.mem = s28.mem := rfl
  have hs29_a0 : s29.reg 10#5 = 1#64 := by
    change (cpuPut (cpuAdvance s28 2) 10#5 ((1#6 : BitVec 6).signExtend 64)).reg 10#5 = _
    rw [cpuPut_reg_eq (by decide)]; decide
  have hs29_sp : s29.reg 2#5 = e.cpu.reg 2#5 - 112#64 := by
    change (cpuPut _ 10#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]; exact hSp28
  have hs29_8 : s29.reg 8#5 = e.cpu.reg 8#5 := by
    change (cpuPut _ 10#5 _).reg 8#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]; exact hS8_28
  have hs29_27 : s29.reg 27#5 = e.cpu.reg 27#5 := by
    change (cpuPut _ 10#5 _).reg 27#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]; exact hS27_28
  have hs29_gp_tp : s29.reg 3#5 = e.cpu.reg 3#5 ∧ s29.reg 4#5 = e.cpu.reg 4#5 := by
    refine ⟨?_, ?_⟩
    · change (cpuPut _ 10#5 _).reg 3#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]; exact hGpTp_28.1
    · change (cpuPut _ 10#5 _).reg 4#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg]; exact hGpTp_28.2
  obtain ⟨mEnd, sEnd, evEpil, hWalkE, hEndPc, hEnd10, hEndPres, hEndMem, hLenE, hTgtE, hStkE, hdbEF, hdbET⟩ :=
    eval_epil_restore e m a hi20 lo12 hEnt hFix hAdm (pre2Off a.preset + 114) (Or.inr rfl)
      m29 s29 hb29 hv29 hs29_pc hs29_sp hs29_8 hs29_27 hs29_gp_tp (hs29_mem ▸ hSaved) (hs29_mem ▸ hPl28)
  have hsp_sub112 : (e.cpu.reg 2 - s28.reg 2#5).toNat ≤ 112 := by
    have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
    have hram := hAdm.stackRAM
    have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
      change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
    have heq : e.cpu.reg 2 - s28.reg 2#5 = 112#64 := by
      rw [hSp28, hsp2]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega),
        BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      simp [BitVec.toNat_ofNat]; omega
    rw [heq]; decide
  refine ⟨mEnd, sEnd, mkEvent s28 (iCli 1#6 10#5) :: evEpil,
    .step (fun _ => rfl) hs28 rfl hv29 hWalkE, hEndPc, hEnd10.trans hs29_a0, hEndPres,
    hEndMem.trans hs29_mem, by simp [hLenE], ?_, ?_, ?_, ?_⟩
  · intro ev hev; rcases List.mem_cons.mp hev with rfl | hev; rfl; exact hTgtE ev hev
  · intro ev hev; rcases List.mem_cons.mp hev with rfl | hev
    · exact hsp_sub112
    · exact hStkE ev hev
  · rw [dataBytes_cons_empty (show (mkEvent s28 (iCli 1#6 10#5)).accesses = [] by rfl)]; exact hdbEF
  · rw [dataBytes_cons_empty (show (mkEvent s28 (iCli 1#6 10#5)).accesses = [] by rfl)]; exact hdbET

private theorem eval_setup (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSuff : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    (m28 : SailMachine) (s28 : CPU)
    (hb28 : ScalarBoard m28) (hv28 : StateAgrees e.canRead m28 s28)
    (hPc28 : s28.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 16))
    (hSp28 : s28.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS2_28 : s28.reg 18#5 = addr a.epoch) (hS3_28 : s28.reg 19#5 = addr a.out)
    (hS4_28 : s28.reg 20#5 = addr (a.state + validatorsPartOffset m a))
    (hS5_28 : s28.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a))
    (hS8_28 : s28.reg 8#5 = e.cpu.reg 8#5) (hS27_28 : s28.reg 27#5 = e.cpu.reg 27#5)
    (hGpTp_28 : s28.reg 3#5 = e.cpu.reg 3#5 ∧ s28.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs s28.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hOutMem : ∀ p, ¬stack e p → s28.mem p = e.cpu.mem p)
    (hPl28 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s28.mem) :
    let sp1 := e.cpu.reg 2#5 - 112#64
    ∃ m32 s32 evs,
      ScalarBoard m32 ∧ StateAgrees e.canRead m32 s32 ∧
      s32.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      s32.reg 2#5 = sp1 ∧ s32.reg 18#5 = addr a.epoch ∧ s32.reg 19#5 = addr a.out ∧
      s32.reg 20#5 = addr (validatorAddr m a 0) ∧
      s32.reg 21#5 = BitVec.ofNat 64 (validatorsCount m a) ∧
      s32.reg 22#5 = 0#64 ∧
      s32.reg 23#5 = addr (a.out + 24) ∧
      s32.reg 8#5 = e.cpu.reg 8#5 ∧ s32.reg 27#5 = e.cpu.reg 27#5 ∧
      (s32.reg 3#5 = e.cpu.reg 3#5 ∧ s32.reg 4#5 = e.cpu.reg 4#5) ∧
      SavedRegs s32.mem sp1 e.cpu ∧
      HoldsU64 s32.mem a.out (listSize m a.out) ∧
      listOffset s32.mem a.out = 24 ∧
      (∀ p, ¬stack e p → ¬writtenOutput a 0 p → s32.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
        (linkedByte a.preset hi20 lo12) e.base s32.mem ∧
      evs.length = 4 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.sp = sp1) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = (addr8 (a.out + 8)).filter (pubFilter e) ∧
      (∀ {mEnd sEnd evTail}, SailDWalk e.canRead 0 m32 s32 mEnd sEnd evTail →
        SailDWalk e.canRead 0 m28 s28 mEnd sEnd (evs ++ evTail)) := by
  intro sp1
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hPreLen : ∀ k, k ≤ 28 → pre2Off a.preset + k ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp [pre2Off, presetTextBytes] <;> intro k hk <;> omega
  have hPreFetch : ∀ k, k ≤ 30 → pre2Off a.preset + k ≤ fetchTextBytes a.preset := by
    cases a.preset <;> dsimp [pre2Off, fetchTextBytes, presetTextBytes] <;> intro k hk <;> omega
  have hMod : pre2Off a.preset % 2 = 0 := by cases a.preset <;> dsimp [pre2Off] <;> decide
  have hTailA2 (k : Nat) (hk : 16 ≤ k ∧ k + 2 ≤ 28) :
      linkedByte a.preset hi20 lo12 (pre2Off a.preset + k + 1) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + k) =
      BitVec.ofNat 8 (((tailListA[k + 1]?).getD default).toNat) +++
        BitVec.ofNat 8 (((tailListA[k]?).getD default).toNat) := by
    rw [show pre2Off a.preset + k + 1 = pre2Off a.preset + (k + 1) from by omega,
      linkedByte_tail_unreloc a.preset hi20 lo12 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailA_eq_at (k + 1) (by omega), bytes0_tailA_eq_at k (by omega)]
  have hTailA4 (k : Nat) (hk : 16 ≤ k ∧ k + 4 ≤ 28) :
      ((linkedByte a.preset hi20 lo12 (pre2Off a.preset + k + 3) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + k + 2)) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + k + 1)) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + k) =
      ((BitVec.ofNat 8 (((tailListA[k + 3]?).getD default).toNat) +++
        BitVec.ofNat 8 (((tailListA[k + 2]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((tailListA[k + 1]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((tailListA[k]?).getD default).toNat) := by
    rw [show pre2Off a.preset + k + 3 = pre2Off a.preset + (k + 3) from by omega,
      show pre2Off a.preset + k + 2 = pre2Off a.preset + (k + 2) from by omega,
      show pre2Off a.preset + k + 1 = pre2Off a.preset + (k + 1) from by omega,
      linkedByte_tail_unreloc a.preset hi20 lo12 (k + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 (k + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailA_eq_at (k + 3) (by omega), bytes0_tailA_eq_at (k + 2) (by omega),
      bytes0_tailA_eq_at (k + 1) (by omega), bytes0_tailA_eq_at k (by omega)]
  have hOutAl : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.1
  have hOutFitFull : Fits a.out (listSize m a.out) := hEnt.2.2.2.2.2.2.2.2.2.1
  have hOut8Fit : Fits (a.out + 8) 8 := by unfold Fits at hOutFitFull ⊢; omega
  have hOut0Fit : Fits a.out 8 := by unfold Fits at hOutFitFull ⊢; omega
  have hAlOut8 : (addr (a.out + 8)).toNat % 8 = 0 := by
    rw [addr_toNat_eq_of_fits (by decide) hOut8Fit]; omega
  have hPermOut8 : ∀ j < 8, e.canRead (addr (a.out + 8) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply (hAdm.writePerm _ _).1
    show Within a.out (listSize m a.out) _; unfold Fits at hOut8Fit; unfold Within
    rw [BitVec.toNat_add, addr_toNat_eq_of_fits (by decide) hOut8Fit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hWinOut8 := ramWindow_of_perm8 e hCR hOut8Fit hPermOut8
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hram := hAdm.stackRAM
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by rw [hsp2] at hram; omega
  have hsp1_nat : sp1.toNat = (e.cpu.reg 2#5).toNat - 112 := by
    dsimp only [sp1]; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hsp1_hi : sp1.toNat + 112 ≤ 2 ^ 64 := by omega
  have hOut8_nat : (addr (a.out + 8)).toNat = a.out + 8 := addr_toNat_eq_of_fits (by decide) hOut8Fit
  have hOut8DisjStk : a.out + 8 + 8 ≤ sp1.toNat ∨ sp1.toNat + 112 ≤ a.out + 8 := by
    refine Classical.byContradiction fun hcon => ?_
    by_cases hle : sp1.toNat ≤ a.out + 8
    · have hs : stack e (addr (a.out + 8)) := (within_sp1_iff_stack hAdm _).mp (by
        change sp1.toNat ≤ (addr (a.out + 8)).toNat ∧ (addr (a.out + 8)).toNat < sp1.toNat + 112
        rw [hOut8_nat]; omega)
      have hw : spec.writable m a (addr (a.out + 8)) := by
        show Within a.out (listSize m a.out) (addr (a.out + 8))
        unfold Within; rw [hOut8_nat]; omega
      exact (hAdm.stackApart _ hs).2.2 hw
    · have hlt : a.out + 8 < sp1.toNat := by omega
      have hs : stack e sp1 := (within_sp1_iff_stack hAdm sp1).mp (by
        change sp1.toNat ≤ sp1.toNat ∧ sp1.toNat < sp1.toNat + 112; omega)
      have hw : spec.writable m a sp1 := by
        show Within a.out (listSize m a.out) sp1
        unfold Within; omega
      exact (hAdm.stackApart _ hs).2.2 hw
  -- +16: c.li t0, 24
  obtain ⟨m29, hs28, hb29, hv29'⟩ := step_c_li m28 s28 e.base (pre2Off a.preset + 16)
    (hPreLen 18 (by omega)) (hPreFetch 20 (by omega)) (presetText_le_fetchText a.preset)
    (by omega) 0x42e1#16 (by rw [hTailA2 16 (by omega)]; decide) (by decide) 0x18#6 5#5
    (dec_cli_t0_24 m28 hb28.bare) hb28 hv28 hPl28 hImg hPc28
  obtain ⟨s29, hs29_eq⟩ := cpuStep_opaque s28 (iCli 0x18#6 5#5)
  have hv29 : StateAgrees e.canRead m29 s29 := hs29_eq ▸ hv29'
  have hs29_pc : s29.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 18) := by
    rw [hs29_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hPc28, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs29_mem : s29.mem = s28.mem := by rw [hs29_eq]; rfl
  have hs29_t0 : s29.reg 5#5 = 24#64 := by
    rw [hs29_eq]; change (cpuPut (cpuAdvance s28 2) 5#5 ((0x18#6 : BitVec 6).signExtend 64)).reg 5#5 = _
    rw [cpuPut_reg_eq (by decide)]; decide
  have hs29_s3 : s29.reg 19#5 = addr a.out := by
    rw [hs29_eq]; change (cpuPut _ 5#5 _).reg 19#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hS3_28]
  have hs29_out8 : s29.reg 19#5 + (8#12 : BitVec 12).signExtend 64 = addr (a.out + 8) := by
    rw [hs29_s3, show (8#12 : BitVec 12).signExtend 64 = 8#64 by decide]
    dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
  -- +18: sd t0, 8(s3)
  obtain ⟨m30, hs29, hb30, hv30'⟩ := step_store_base m29 s29 e.base (pre2Off a.preset + 18)
    (hPreLen 22 (by omega)) (presetText_le_fetchText a.preset) (by omega) 0x0059b423#32
    (by rw [show pre2Off a.preset + 18 + 3 = pre2Off a.preset + 21 from by omega,
        show pre2Off a.preset + 18 + 2 = pre2Off a.preset + 20 from by omega,
        show pre2Off a.preset + 18 + 1 = pre2Off a.preset + 19 from by omega]; rw [hTailA4 18 (by omega)]; decide)
    (by decide) 8#12 5#5 19#5 (dec_sd_t0_8_s3 m29 hb29.bare) hb29 hv29 (hs29_mem ▸ hPl28) hImg hs29_pc
    (hs29_out8 ▸ hWinOut8) (hs29_out8 ▸ hAlOut8)
  obtain ⟨s30, hs30_eq⟩ := cpuStep_opaque s29 (iSd 8#12 5#5 19#5)
  have hv30 : StateAgrees e.canRead m30 s30 := hs30_eq ▸ hv30'
  have hs30_pc : s30.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 22) := by
    rw [hs30_eq]; simp [cpuStep, cpuAdvance, instBytes, hs29_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs30_mem : s30.mem = store64Mem s28.mem (addr (a.out + 8)) 24#64 := by
    rw [hs30_eq]; change store64Mem s29.mem (s29.reg 19#5 + (8#12).signExtend 64) (s29.reg 5#5) = _
    rw [hs29_out8, hs29_t0, hs29_mem]
  have hs30_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s30.mem := by
    rw [hs30_mem]
    refine codePlaced_store64Mem_writable e m a hi20 lo12 s28.mem hAdm hFix.1 hPl28 hOut8Fit (fun q hq => by
      show Within a.out (listSize m a.out) q; unfold Within at hq ⊢; omega) 24#64
  -- +22: addi s7, s3, 24
  obtain ⟨m31, hs30, hb31, hv31'⟩ := step_addi m30 s30 e.base (pre2Off a.preset + 22)
    (hPreLen 26 (by omega)) (presetText_le_fetchText a.preset) (by omega) 0x01898b93#32
    (by rw [show pre2Off a.preset + 22 + 3 = pre2Off a.preset + 25 from by omega,
        show pre2Off a.preset + 22 + 2 = pre2Off a.preset + 24 from by omega,
        show pre2Off a.preset + 22 + 1 = pre2Off a.preset + 23 from by omega]; rw [hTailA4 22 (by omega)]; decide)
    (by decide) 0x18#12 19#5 23#5 (dec_addi_s7_s3_24 m30 hb30.bare) hb30 hv30 hs30_pl hImg hs30_pc
  obtain ⟨s31, hs31_eq⟩ := cpuStep_opaque s30 (iAddi 0x18#12 19#5 23#5)
  have hv31 : StateAgrees e.canRead m31 s31 := hs31_eq ▸ hv31'
  have hs31_pc : s31.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 26) := by
    rw [hs31_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs30_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs31_mem : s31.mem = s30.mem := by rw [hs31_eq]; rfl
  -- +26: c.li s6, 0
  obtain ⟨m32, hs31, hb32, hv32'⟩ := step_c_li m31 s31 e.base (pre2Off a.preset + 26)
    (hPreLen 28 (by omega)) (hPreFetch 30 (by omega)) (presetText_le_fetchText a.preset)
    (by omega) 0x4b01#16 (by rw [hTailA2 26 (by omega)]; decide) (by decide) 0#6 22#5
    (dec_cli_s6_0 m31 hb31.bare) hb31 hv31 (hs31_mem ▸ hs30_pl) hImg hs31_pc
  obtain ⟨s32, hs32_eq⟩ := cpuStep_opaque s31 (iCli 0#6 22#5)
  have hv32 : StateAgrees e.canRead m32 s32 := hs32_eq ▸ hv32'
  have hs32_pc : s32.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hs32_eq]; simp [cpuStep, cpuAdvance, cpuPut, instBytes, hs31_pc, loopOff, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs32_mem : s32.mem = store64Mem s28.mem (addr (a.out + 8)) 24#64 := by
    rw [hs32_eq]; exact hs31_mem.trans hs30_mem
  have hs32_s6 : s32.reg 22#5 = 0#64 := by
    rw [hs32_eq]; change (cpuPut (cpuAdvance s31 2) 22#5 ((0#6 : BitVec 6).signExtend 64)).reg 22#5 = _
    rw [cpuPut_reg_eq (by decide)]; decide
  have hs32_s7 : s32.reg 23#5 = addr (a.out + 24) := by
    rw [hs32_eq, show cpuStep s31 (iCli 0#6 22#5) = cpuPut (cpuAdvance s31 2) 22#5 ((0#6 : BitVec 6).signExtend 64) from rfl,
      cpuPut_reg_ne (by decide), cpuAdvance_reg, hs31_eq,
      show cpuStep s30 (iAddi 24#12 19#5 23#5) = cpuPut (cpuAdvance s30 4) 23#5 (s30.reg 19#5 + (24#12 : BitVec 12).signExtend 64) from rfl,
      cpuPut_reg_eq (by decide), hs30_eq,
      show (cpuStep s29 (iSd 8#12 5#5 19#5)).reg 19#5 = s29.reg 19#5 from rfl,
      hs29_s3, show (0x18#12 : BitVec 12).signExtend 64 = 24#64 by decide]
    dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
  have hs32_reg (r : Reg) (hr5 : r ≠ 5#5) (hr22 : r ≠ 22#5) (hr23 : r ≠ 23#5) : s32.reg r = s28.reg r := by
    rw [hs32_eq, show cpuStep s31 (iCli 0#6 22#5) = cpuPut (cpuAdvance s31 2) 22#5 ((0#6 : BitVec 6).signExtend 64) from rfl,
      cpuPut_reg_ne hr22, cpuAdvance_reg, hs31_eq,
      show cpuStep s30 (iAddi 24#12 19#5 23#5) = cpuPut (cpuAdvance s30 4) 23#5 (s30.reg 19#5 + (24#12 : BitVec 12).signExtend 64) from rfl,
      cpuPut_reg_ne hr23, cpuAdvance_reg, hs30_eq,
      show (cpuStep s29 (iSd 8#12 5#5 19#5)).reg r = s29.reg r from rfl, hs29_eq,
      show cpuStep s28 (iCli 0x18#6 5#5) = cpuPut (cpuAdvance s28 2) 5#5 ((0x18#6 : BitVec 6).signExtend 64) from rfl,
      cpuPut_reg_ne hr5, cpuAdvance_reg]
  have hs32_s4 : s32.reg 20#5 = addr (validatorAddr m a 0) := by
    rw [hs32_reg 20#5 (by decide) (by decide) (by decide), hS4_28]
    simp [validatorAddr, validatorAddrAt, validatorsPartOffset]
  have hs32_saved : SavedRegs s32.mem sp1 e.cpu := by
    rw [hs32_mem]
    exact savedRegs_pres_write_nat hSaved hsp1_hi hOut8Fit 24#64 hOut8DisjStk
  have hs32_size : HoldsU64 s32.mem a.out (listSize m a.out) := by
    rw [hs32_mem]; unfold HoldsU64 listSize
    rw [u64At_store64Mem_outside s28.mem (a.out + 8) a.out 24#64 hOut8Fit hOut0Fit (Or.inr (by omega))]
    refine ⟨u64At_lt m a.out, ?_⟩
    exact (u64At_eq_of_mem_agree s28.mem m a.out hOut0Fit (fun p hp => by
      have hrd : spec.readable m a p := Or.inr (Or.inr (Or.inr hp))
      rw [hOutMem p (fun hs => (hAdm.stackApart p hs).2.1 hrd)]; exact (hAdm.memory p).symm)).symm
  have hs32_off : listOffset s32.mem a.out = 24 := by
    rw [hs32_mem]; unfold listOffset
    exact (holdsU64_of_store64Mem s28.mem hOut8Fit 24 (by decide)).2
  have hs32_out : ∀ p, ¬stack e p → ¬writtenOutput a 0 p → s32.mem p = e.cpu.mem p := by
    intro p hns hnw
    rw [hs32_mem, store64Mem_outside_nat s28.mem (a.out + 8) 24#64 hOut8Fit p (fun hp => by
      apply hnw; unfold writtenOutput; unfold Within at hp ⊢; omega)]
    exact hOutMem p hns
  let evs : List Event :=
    [mkEvent s28 (iCli 0x18#6 5#5), mkEvent s29 (iSd 8#12 5#5 19#5),
     mkEvent s30 (iAddi 0x18#12 19#5 23#5), mkEvent s31 (iCli 0#6 22#5)]
  have hSdAcc : dataAccessesAt s29 (iSd 8#12 5#5 19#5) =
      [{ write := true, address := addr (a.out + 8), bytes := 8 }] := by
    simp [dataAccessesAt]; exact hs29_out8
  have hdbF : dataBytes e false evs = [] := by
    dsimp only [evs]
    exact dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s28 (iCli 0x18#6 5#5) = [] by rfl))
      (dataBytes_cons_nil (by rw [dataBytes_single_addr8 hSdAcc]; rfl)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s30 (iAddi 0x18#12 19#5 23#5) = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s31 (iCli 0#6 22#5) = [] by rfl))))
  have hdbT : dataBytes e true evs = (addr8 (a.out + 8)).filter (pubFilter e) := by
    dsimp only [evs]
    exact dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s28 (iCli 0x18#6 5#5) = [] by rfl))
      (dataBytes_cons_keep (by rw [dataBytes_single_addr8 hSdAcc]; rfl)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s30 (iAddi 0x18#12 19#5 23#5) = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s31 (iCli 0#6 22#5) = [] by rfl))))
  have hs32_pl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s32.mem := by
    rw [hs32_eq]; exact hs31_mem ▸ hs30_pl
  refine ⟨m32, s32, evs, hb32, hv32, hs32_pc,
    (hs32_reg 2#5 (by decide) (by decide) (by decide)).trans hSp28,
    (hs32_reg 18#5 (by decide) (by decide) (by decide)).trans hS2_28,
    (hs32_reg 19#5 (by decide) (by decide) (by decide)).trans hS3_28,
    hs32_s4,
    (hs32_reg 21#5 (by decide) (by decide) (by decide)).trans hS5_28,
    hs32_s6, hs32_s7,
    (hs32_reg 8#5 (by decide) (by decide) (by decide)).trans hS8_28,
    (hs32_reg 27#5 (by decide) (by decide) (by decide)).trans hS27_28,
    ⟨(hs32_reg 3#5 (by decide) (by decide) (by decide)).trans hGpTp_28.1,
     (hs32_reg 4#5 (by decide) (by decide) (by decide)).trans hGpTp_28.2⟩,
    hs32_saved, hs32_size, hs32_off, hs32_out, hs32_pl, rfl, ?_, ?_, hdbF, hdbT, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    have hs29_sp : s29.reg 2#5 = sp1 := hs29_eq ▸ (by change (cpuPut _ 5#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hSp28])
    have hs30_sp : s30.reg 2#5 = sp1 := hs30_eq ▸ hs29_sp
    have hs31_sp : s31.reg 2#5 = sp1 := hs31_eq ▸ (by change (cpuPut _ 23#5 _).reg 2#5 = _; rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs30_sp])
    rcases hev with rfl|rfl|rfl|rfl
    · exact hSp28
    · exact hs29_sp
    · exact hs30_sp
    · exact hs31_sp
  · intro mEnd sEnd evTail hTail
    exact .step (fun _ => rfl) hs28 hs29_eq hv29
      (.step (fun _ => rfl) hs29 hs30_eq hv30
      (.step (fun _ => rfl) hs30 hs31_eq hv31
      (.step (fun _ => rfl) hs31 hs32_eq hv32 hTail)))








/-! ## Part 5: Callee Composition, Loop Induction, `equal`, `publicTrace` & `nonVacuity` -/

/-! ### `SailData` <-> Callee (`Lantern.RISCV64.lantern_is_active_validator`) Bridges -/

private theorem scalarBoard_to_callee {m : SailMachine} (b : ScalarBoard m) :
    _root_.Lantern.RISCV64.lantern_is_active_validator.SailPort.ScalarBoard m :=
  ⟨b.misa, b.privilege, b.status, b.security, b.pmpConfig, b.pmpAddresses, b.htif, b.pma⟩

private theorem readGpr_eq_callee (m : SailMachine) (r : Reg) :
    readGpr m r = _root_.Lantern.RISCV64.lantern_is_active_validator.SailPort.readGpr m r := by
  refine forall_reg
    (P := fun r => readGpr m r =
      _root_.Lantern.RISCV64.lantern_is_active_validator.SailPort.readGpr m r) ?_ r
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

private theorem stateAgrees_to_callee {cr crC : Addr → Nat → Bool}
    (hcr : ∀ p, crC p 1 = true → cr p 1 = true)
    {m : SailMachine} {s : CPU} (ha : StateAgrees cr m s) :
    _root_.Lantern.RISCV64.lantern_is_active_validator.StateAgrees crC m s :=
  ⟨⟨ha.regs.pc, fun r => (readGpr_eq_callee m r).symm.trans (ha.regs.gprs r)⟩,
   fun p hp => ha.ram p (hcr p hp)⟩

private theorem lp64d_preserved_ne_extra {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧ BitVec.ofNat 5 r ≠ 16#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem within_of_add {base len j : Nat} (hf : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hf
  unfold Within
  dsimp only [addr, Lantern.Reference.addr]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

private theorem callee_store64Mem_eq (mem : Lantern.Reference.Memory) (a v : Addr) :
    _root_.Lantern.RISCV64.lantern_is_active_validator.store64Mem mem a v = store64Mem mem a v := rfl

private theorem callee_cpuStep_eq_0 (s : CPU) :
    cpuStep s cInst0 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s cInst0 := by
  change cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5 + 0#64)) =
    cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 11#5))
  rw [BitVec.add_zero]

private theorem callee_event_eq_0 (s : CPU) :
    mkEvent s cInst0 =
      ⟨s.pc, s.reg 2#5, _root_.Lantern.RISCV64.lantern_is_active_validator.dataAccessesAt s cInst0, none⟩ := by
  change Event.mk s.pc (s.reg 2#5) [⟨false, s.reg 11#5 + 0#64, 8⟩] none =
    Event.mk s.pc (s.reg 2#5) [⟨false, s.reg 11#5, 8⟩] none
  rw [BitVec.add_zero]

private theorem callee_cpuStep_eq_6 (s : CPU) :
    cpuStep s cInst6 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s cInst6 := by
  simp only [cpuStep, _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep,
    cInst6, _root_.Lantern.RISCV64.lantern_is_active_validator.inst6,
    show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero, callee_store64Mem_eq]
  rfl

private theorem cpuStep_c_j_reg (s : CPU) (imm : BitVec 11) (r : Reg) :
    (cpuStep s (.Make_instruction_C (.C_J imm))).reg r = s.reg r := rfl

private theorem cpuStep_c_j_mem (s : CPU) (imm : BitVec 11) :
    (cpuStep s (.Make_instruction_C (.C_J imm))).mem = s.mem := rfl

/-! ### Callee (`lantern_is_active_validator`) Execution Inside Caller -/

private theorem callee_h0 : calleeByte 1 +++ calleeByte 0 = 0x6194#16 := by decide
private theorem callee_h2 : calleeByte 3 +++ calleeByte 2 = 0x7538#16 := by decide
private theorem callee_h4 : calleeByte 5 +++ calleeByte 4 = 0x793c#16 := by decide
private theorem callee_h6 : calleeByte 7 +++ calleeByte 6 = 0x4801#16 := by decide
private theorem callee_w8 :
    ((calleeByte 11 +++ calleeByte 10) +++ calleeByte 9) +++ calleeByte 8 = 0x00e6e463#32 := by decide
private theorem callee_w12 :
    ((calleeByte 15 +++ calleeByte 14) +++ calleeByte 13) +++ calleeByte 12 = 0x00f6b833#32 := by decide
private theorem callee_w16 :
    ((calleeByte 19 +++ calleeByte 18) +++ calleeByte 17) +++ calleeByte 16 = 0x01063023#32 := by decide
private theorem callee_h20 : calleeByte 21 +++ calleeByte 20 = 0x4501#16 := by decide
private theorem callee_h22 : calleeByte 23 +++ calleeByte 22 = 0x8082#16 := by decide

private theorem callee_tail_exec (e : Env)
    (calleeBase raC : Addr) (allowR : Addr → Nat → Bool)
    (m6 : SailMachine) (s6 : CPU) (spC : Addr) (resVal : BitVec 64)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hAllowR : ∀ p, allowR p 1 = true → e.canRead p 1 = true)
    (hCWin : RAMWindow calleeBase calleeTextBytes)
    (hCCan : ∀ j < calleeTextBytes, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true)
    (hRaEven : raC.toNat % 2 = 0)
    (hSpFit : Fits spC.toNat 8) (hSpAl : spC.toNat % 8 = 0)
    (hOutPerm : ∀ p, Within spC.toNat 8 p → allowR p 1 = true)
    (hOutStk : ∀ j < 8, stack e (spC + BitVec.ofNat 64 j))
    (hOutApartC : ∀ p, Within spC.toNat 8 p → ¬Within calleeBase.toNat calleeTextBytes p)
    (hb6 : ScalarBoard m6) (hv6 : StateAgrees e.canRead m6 s6)
    (hCPl6 : CodePlaced calleeTextBytes calleeTextBytes calleeByte calleeBase s6.mem)
    (hs6_pc : s6.pc = calleeBase + BitVec.ofNat 64 16)
    (hs6_1 : s6.reg 1#5 = raC) (hs6_2 : s6.reg 2#5 = spC)
    (hs6_12 : s6.reg 12#5 = spC) (hs6_16 : s6.reg 16#5 = resVal) :
    ∃ mEnd sEnd evsTail,
      ScalarBoard mEnd ∧ StateAgrees e.canRead mEnd sEnd ∧
      sEnd.pc = raC ∧
      sEnd.reg 10#5 = 0#64 ∧
      (∀ r : Reg, r ≠ 10#5 → sEnd.reg r = s6.reg r) ∧
      sEnd.mem = store64Mem s6.mem spC resVal ∧
      (∀ ev ∈ evsTail, ev.sp = spC) ∧
      (∀ ev ∈ evsTail, ev.target = none) ∧
      evsTail.length = 3 ∧
      dataBytes e false evsTail = [] ∧
      dataBytes e true evsTail = [] ∧
      _root_.Lantern.RISCV64.lantern_is_active_validator.SailWalk allowR m6 s6 mEnd sEnd evsTail ∧
      ∀ {mAfter sAfter evAfter},
        SailDWalk e.canRead 0 mEnd sEnd mAfter sAfter evAfter →
        SailDWalk e.canRead 1 m6 s6 mAfter sAfter (evsTail ++ evAfter) := by
  have hCImg : ∀ q, Within calleeBase.toNat calleeTextBytes q → e.canRead q 1 = true := by
    intro q hq; unfold Within at hq; have hno := hCWin.noWrap
    have hqeq : q = calleeBase + BitVec.ofNat 64 (q.toNat - calleeBase.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hqeq]; exact hCCan _ (by omega)
  have hOutWin : RAMWindow spC 8 := by
    have hperm : ∀ j < 8, e.canRead (addr spC.toNat + BitVec.ofNat 64 j) 1 = true := fun j hj => by
      have hw : Within spC.toNat 8 (addr spC.toNat + BitVec.ofNat 64 j) := within_of_add hSpFit hj
      exact hAllowR _ (hOutPerm _ hw)
    have hr := ramWindow_of_perm8 e hCR hSpFit hperm
    simpa [addr, Lantern.Reference.addr, BitVec.ofNat_toNat] using hr
  obtain ⟨m7, hc6, hb7, hv7'⟩ := step_store_base m6 s6 calleeBase 16 (by decide) (by decide) (by decide)
    0x01063023#32 callee_w16 (by decide) 0#12 16#5 12#5 (dec_c6 m6 hb6.bare) hb6 hv6 hCPl6 hCImg hs6_pc
    (by rw [hs6_12, show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]; exact hOutWin)
    (by rw [hs6_12, show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]; exact hSpAl)
  obtain ⟨s7, hs7_eq⟩ := cpuStep_opaque s6 cInst6
  have hv7 : StateAgrees e.canRead m7 s7 := hs7_eq ▸ hv7'
  have hs7_pc : s7.pc = calleeBase + BitVec.ofNat 64 20 := by
    rw [hs7_eq]; simp [cpuStep, cInst6, _root_.Lantern.RISCV64.lantern_is_active_validator.inst6,
      cpuAdvance_pc, instBytes, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_mem : s7.mem = store64Mem s6.mem spC resVal := by
    rw [hs7_eq]
    change store64Mem s6.mem (s6.reg 12#5 + (0#12 : BitVec 12).signExtend 64) (s6.reg 16#5) = _
    rw [hs6_12, hs6_16, show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq]; rfl
  have hCPl7 : CodePlaced calleeTextBytes calleeTextBytes calleeByte calleeBase s7.mem := by
    refine ⟨hCPl6.1, hCPl6.2.1, fun i hi => ?_⟩
    rw [hs7_mem, store64Mem_outside_addr s6.mem spC resVal hSpFit _
      (fun hw => hOutApartC _ hw (within_base_add hCWin.noWrap hi))]
    exact hCPl6.2.2 i hi
  obtain ⟨m8, hc7, hb8, hv8'⟩ := step_c_li m7 s7 calleeBase 20 (by decide) (by decide) (by decide) (by decide)
    0x4501#16 callee_h20 (by decide) 0#6 10#5 (dec_c7 m7 hb7.bare) hb7 hv7 hCPl7 hCImg hs7_pc
  obtain ⟨s8, hs8_eq⟩ := cpuStep_opaque s7 cInst7
  have hv8 : StateAgrees e.canRead m8 s8 := hs8_eq ▸ hv8'
  have hs8_pc : s8.pc = calleeBase + BitVec.ofNat 64 22 := by
    rw [hs8_eq]; simp [cpuStep, cInst7, _root_.Lantern.RISCV64.lantern_is_active_validator.inst7,
      cpuAdvance_pc, cpuPut_pc, instBytes, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs8_10 : s8.reg 10#5 = 0#64 := by
    rw [hs8_eq]; change (cpuPut (cpuAdvance s7 2) 10#5 ((0#6 : BitVec 6).signExtend 64)).reg 10#5 = _
    rw [cpuPut_reg_eq (by decide)]; decide
  have hs8_reg (r : Reg) (hr10 : r ≠ 10#5) : s8.reg r = s6.reg r := by
    rw [hs8_eq]; change (cpuPut (cpuAdvance s7 2) 10#5 _).reg r = _
    rw [cpuPut_reg_ne hr10, cpuAdvance_reg, hs7_reg]
  have hs8_mem : s8.mem = store64Mem s6.mem spC resVal := by rw [hs8_eq]; exact hs7_mem
  have hCPl8 : CodePlaced calleeTextBytes calleeTextBytes calleeByte calleeBase s8.mem :=
    hs8_mem ▸ hs7_mem ▸ hCPl7
  obtain ⟨mEnd, hc8, hbEnd, hvEnd'⟩ := step_c_jr_ra_off2 m8 s8 calleeBase 22 (by decide) (by decide)
    (by decide) (by decide) callee_h22 hb8 hv8 hCPl8 hCImg hs8_pc (by rw [hs8_reg 1#5 (by decide), hs6_1]; exact hRaEven)
  obtain ⟨sEnd, hsEnd_eq⟩ := cpuStep_opaque s8 cInst8
  have hvEnd : StateAgrees e.canRead mEnd sEnd := hsEnd_eq ▸ hvEnd'
  have hsEnd_pc : sEnd.pc = raC := by
    rw [hsEnd_eq]
    change s8.reg 1#5 &&& ~~~(1 : Addr) = raC
    rw [hs8_reg 1#5 (by decide), hs6_1, mask1_eq_of_even _ hRaEven]
  have hsEnd_reg (r : Reg) : sEnd.reg r = s8.reg r := by rw [hsEnd_eq]; rfl
  have hsEnd_10 : sEnd.reg 10#5 = 0#64 := (hsEnd_reg 10#5).trans hs8_10
  have hsEnd_mem : sEnd.mem = store64Mem s6.mem spC resVal := by rw [hsEnd_eq]; exact hs8_mem
  let evsTail : List Event := [mkEvent s6 cInst6, mkEvent s7 cInst7, mkEvent s8 cInst8]
  have hC6Acc : dataAccessesAt s6 cInst6 = [{ write := true, address := spC, bytes := 8 }] := by
    simp [dataAccessesAt, cInst6, _root_.Lantern.RISCV64.lantern_is_active_validator.inst6, hs6_12]
  have hdbF : dataBytes e false evsTail = [] := by
    dsimp only [evsTail]
    exact dataBytes_cons_nil (dataBytes_single_stack hC6Acc hOutStk)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s7 cInst7 = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s8 cInst8 = [] by rfl)))
  have hdbT : dataBytes e true evsTail = [] := by
    dsimp only [evsTail]
    exact dataBytes_cons_nil (dataBytes_single_stack hC6Acc hOutStk)
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s7 cInst7 = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s8 cInst8 = [] by rfl)))
  have hCalWalk : _root_.Lantern.RISCV64.lantern_is_active_validator.SailWalk allowR m6 s6 mEnd sEnd evsTail := by
    have hs7_c : s7 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s6 cInst6 :=
      hs7_eq.trans (callee_cpuStep_eq_6 s6)
    have hs8_c : s8 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s7 cInst7 := by
      rw [hs8_eq]; rfl
    have hsE_c : sEnd = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s8 cInst8 := by
      rw [hsEnd_eq]; rfl
    have hC6Acc_cal : _root_.Lantern.RISCV64.lantern_is_active_validator.dataAccessesAt s6 cInst6 =
        [{ write := true, address := spC, bytes := 8 }] := by
      simp [_root_.Lantern.RISCV64.lantern_is_active_validator.dataAccessesAt,
        cInst6, _root_.Lantern.RISCV64.lantern_is_active_validator.inst6, hs6_12]
    have hev6 : mkEvent s6 cInst6 = ⟨s6.pc, s6.reg 2#5,
        _root_.Lantern.RISCV64.lantern_is_active_validator.dataAccessesAt s6 cInst6, none⟩ := by
      dsimp only [mkEvent]
      rw [hC6Acc, hC6Acc_cal]
      simp [isCall, cInst6, _root_.Lantern.RISCV64.lantern_is_active_validator.inst6]
    have hev7 : mkEvent s7 cInst7 = ⟨s7.pc, s7.reg 2#5,
        _root_.Lantern.RISCV64.lantern_is_active_validator.dataAccessesAt s7 cInst7, none⟩ := rfl
    have hev8 : mkEvent s8 cInst8 = ⟨s8.pc, s8.reg 2#5,
        _root_.Lantern.RISCV64.lantern_is_active_validator.dataAccessesAt s8 cInst8, none⟩ := rfl
    dsimp only [evsTail]
    rw [hev6, hev7, hev8]
    exact .step (fun h => by simp [cInst6, _root_.Lantern.RISCV64.lantern_is_active_validator.inst6,
        _root_.Lantern.RISCV64.lantern_is_active_validator.inst8] at h)
      hc6 hs7_c (stateAgrees_to_callee hAllowR hv7)
      (.step (fun h => by simp [cInst7, _root_.Lantern.RISCV64.lantern_is_active_validator.inst7,
          _root_.Lantern.RISCV64.lantern_is_active_validator.inst8] at h)
        hc7 hs8_c (stateAgrees_to_callee hAllowR hv8)
      (.last rfl hc8 hsE_c (stateAgrees_to_callee hAllowR hvEnd)))
  refine ⟨mEnd, sEnd, evsTail, hbEnd, hvEnd, hsEnd_pc, hsEnd_10,
    fun r hr => (hsEnd_reg r).trans (hs8_reg r hr), hsEnd_mem, ?_, ?_, rfl, hdbF, hdbT, hCalWalk, ?_⟩
  · intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact hs6_2
    · exact (hs7_reg 2#5).trans hs6_2
    · exact (hs8_reg 2#5 (by decide)).trans hs6_2
  · intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rfl
  · intro mAfter sAfter evAfter hAfter
    exact .step (fun h => absurd h (by decide)) hc6 hs7_eq hv7
      (.step (fun h => absurd h (by decide)) hc7 hs8_eq hv8
      (.step (fun h => absurd h (by decide)) hc8 hsEnd_eq hvEnd hAfter))

private theorem callee_dwalk_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase raC : Addr) (allowR : Addr → Nat → Bool)
    (m0 : SailMachine) (s0 : CPU) (spC : Addr)
    (idx : Nat) (hIdx : idx < validatorsCount m a)
    (hEnt : entryFootprint m a)
    (hCR : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hAllowR : ∀ p, allowR p 1 = true → e.canRead p 1 = true)
    (hCWin : RAMWindow calleeBase calleeTextBytes)
    (hCCan : ∀ j < calleeTextBytes, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true)
    (hRaEven : raC.toNat % 2 = 0)
    (hSpFit : Fits spC.toNat 8) (hSpAl : spC.toNat % 8 = 0)
    (hValPerm : ∀ p, Within (validatorAddr m a idx) 128 p → allowR p 1 = true)
    (hEpPerm : ∀ p, Within a.epoch 8 p → allowR p 1 = true)
    (hOutPerm : ∀ p, Within spC.toNat 8 p → allowR p 1 = true)
    (hOutStk : ∀ j < 8, stack e (spC + BitVec.ofNat 64 j))
    (hOutApartC : ∀ p, Within spC.toNat 8 p → ¬Within calleeBase.toNat calleeTextBytes p)
    (hValAgree : ∀ p, Within (validatorAddr m a idx) 128 p → s0.mem p = m p)
    (hEpAgree : ∀ p, Within a.epoch 8 p → s0.mem p = m p)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hCPl0 : CodePlaced calleeTextBytes calleeTextBytes calleeByte calleeBase s0.mem)
    (hs0_pc : s0.pc = calleeBase)
    (hs0_1 : s0.reg 1#5 = raC) (hs0_2 : s0.reg 2#5 = spC)
    (hs0_10 : s0.reg 10#5 = addr (validatorAddr m a idx))
    (hs0_11 : s0.reg 11#5 = addr a.epoch)
    (hs0_12 : s0.reg 12#5 = spC) :
    let actBit : BitVec 64 := if isValidatorActive a.preset m a.state a.epoch idx then 1#64 else 0#64
    ∃ mEnd sEnd evsC,
      ScalarBoard mEnd ∧ StateAgrees e.canRead mEnd sEnd ∧
      sEnd.pc = raC ∧
      sEnd.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sEnd.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      sEnd.mem = store64Mem s0.mem spC actBit ∧
      (∀ ev ∈ evsC, ev.sp = spC) ∧
      (∀ ev ∈ evsC, ev.target = none) ∧
      evsC.length = (if u64At m a.epoch < u64At m (validatorAddr m a idx + 104) then 8 else 9) ∧
      dataBytes e false evsC =
        ((addr8 a.epoch ++ addr8 (validatorAddr m a idx + 104)) ++
          addr8 (validatorAddr m a idx + 112)).filter (pubFilter e) ∧
      dataBytes e true evsC = [] ∧
      _root_.Lantern.RISCV64.lantern_is_active_validator.SailWalk allowR m0 s0 mEnd sEnd evsC ∧
      ∀ {mAfter sAfter evAfter},
        SailDWalk e.canRead 0 mEnd sEnd mAfter sAfter evAfter →
        SailDWalk e.canRead 1 m0 s0 mAfter sAfter (evsC ++ evAfter) := by
  intro actBit
  have hCImg : ∀ q, Within calleeBase.toNat calleeTextBytes q → e.canRead q 1 = true := by
    intro q hq; unfold Within at hq; have hno := hCWin.noWrap
    have hqeq : q = calleeBase + BitVec.ofNat 64 (q.toNat - calleeBase.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hqeq]; exact hCCan _ (by omega)
  have hValFit : Fits (validatorAddr m a idx) 128 := validatorAddr_fits hEnt hIdx
  have hValAl : validatorAddr m a idx % 8 = 0 := validatorAddr_mod8 hEnt idx
  have hEpFit : Fits a.epoch 8 := hEnt.2.2.2.2.2.2.1
  have hEpAl : a.epoch % 8 = 0 := hEnt.2.2.2.2.2.1
  have h104Fit : Fits (validatorAddr m a idx + 104) 8 := by unfold Fits at hValFit ⊢; omega
  have h104Al : (validatorAddr m a idx + 104) % 8 = 0 := by omega
  have h112Fit : Fits (validatorAddr m a idx + 112) 8 := by unfold Fits at hValFit ⊢; omega
  have h112Al : (validatorAddr m a idx + 112) % 8 = 0 := by omega
  have hEpWin : RAMWindow (addr a.epoch) 8 :=
    ramWindow_of_perm8 e hCR hEpFit (fun j hj => hAllowR _ (hEpPerm _ (within_of_add hEpFit hj)))
  have hEpSpan : canReadSpan e.canRead (addr a.epoch) 8 = true :=
    canReadSpan_of 8 (fun j hj => hAllowR _ (hEpPerm _ (within_of_add hEpFit hj)))
  have h104Win : RAMWindow (addr (validatorAddr m a idx + 104)) 8 :=
    ramWindow_of_perm8 e hCR h104Fit (fun j hj => by
      have hw := within_of_add h104Fit hj
      have hwV : Within (validatorAddr m a idx) 128 (addr (validatorAddr m a idx + 104) + BitVec.ofNat 64 j) := by
        unfold Within at hw ⊢; omega
      exact hAllowR _ (hValPerm _ hwV))
  have h104Span : canReadSpan e.canRead (addr (validatorAddr m a idx + 104)) 8 = true :=
    canReadSpan_of 8 (fun j hj => by
      have hw := within_of_add h104Fit hj
      have hwV : Within (validatorAddr m a idx) 128 (addr (validatorAddr m a idx + 104) + BitVec.ofNat 64 j) := by
        unfold Within at hw ⊢; omega
      exact hAllowR _ (hValPerm _ hwV))
  have h112Win : RAMWindow (addr (validatorAddr m a idx + 112)) 8 :=
    ramWindow_of_perm8 e hCR h112Fit (fun j hj => by
      have hw := within_of_add h112Fit hj
      have hwV : Within (validatorAddr m a idx) 128 (addr (validatorAddr m a idx + 112) + BitVec.ofNat 64 j) := by
        unfold Within at hw ⊢; omega
      exact hAllowR _ (hValPerm _ hwV))
  have h112Span : canReadSpan e.canRead (addr (validatorAddr m a idx + 112)) 8 = true :=
    canReadSpan_of 8 (fun j hj => by
      have hw := within_of_add h112Fit hj
      have hwV : Within (validatorAddr m a idx) 128 (addr (validatorAddr m a idx + 112) + BitVec.ofNat 64 j) := by
        unfold Within at hw ⊢; omega
      exact hAllowR _ (hValPerm _ hwV))
  have h0_eq : s0.reg 11#5 + (zero_extend (m := 12) (0#5 +++ 0b000#3)).signExtend 64 = addr a.epoch := by
    rw [hs0_11, show (zero_extend (m := 12) (0#5 +++ 0b000#3)).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  obtain ⟨m1, hc0, hb1, hv1'⟩ := step_c_ld m0 s0 calleeBase 0 (by decide) (by decide) (by decide) (by decide)
    0x6194#16 callee_h0 (by decide) 0#5 (.Cregidx 3#3 : cregidx) (.Cregidx 5#3 : cregidx) 11#5 13#5 rfl rfl (dec_c0 m0 hb0.bare)
    hb0 hv0 hCPl0 hCImg (by simpa using hs0_pc) (h0_eq ▸ hEpWin) (by rw [h0_eq, addr_toNat_eq_of_fits (by decide) hEpFit]; exact hEpAl)
    (h0_eq ▸ hEpSpan)
  obtain ⟨s1, hs1_eq⟩ := cpuStep_opaque s0 cInst0
  have hv1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hv1'
  have hs1_pc : s1.pc = calleeBase + BitVec.ofNat 64 2 := by
    rw [hs1_eq]; simp [cpuStep, cInst0, _root_.Lantern.RISCV64.lantern_is_active_validator.inst0,
      cpuAdvance_pc, cpuPut_pc, instBytes, hs0_pc]
  have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_eq]; change (cpuPut (cpuAdvance s0 2) 13#5 (read64Mem s0.mem (s0.reg 11#5 + _))).reg 13#5 = _
    rw [cpuPut_reg_eq (by decide), h0_eq, read64Mem_eq_ofNat_u64At s0.mem hEpFit,
      u64At_eq_of_mem_agree s0.mem m a.epoch hEpFit (fun p hp => (hEpAgree p hp).symm)]
  have hs1_reg (r : Reg) (hr : r ≠ 13#5) : s1.reg r = s0.reg r := by
    rw [hs1_eq]; change (cpuPut (cpuAdvance s0 2) 13#5 _).reg r = _
    rw [cpuPut_reg_ne hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq]; rfl
  have h104_eq : s1.reg 10#5 + (zero_extend (m := 12) (0b01101#5 +++ 0b000#3)).signExtend 64 =
      addr (validatorAddr m a idx + 104) := by
    rw [hs1_reg 10#5 (by decide), hs0_10,
      show (zero_extend (m := 12) (0b01101#5 +++ 0b000#3)).signExtend 64 = 104#64 by decide]
    dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
  obtain ⟨m2, hc1, hb2, hv2'⟩ := step_c_ld m1 s1 calleeBase 2 (by decide) (by decide) (by decide) (by decide)
    0x7538#16 callee_h2 (by decide) 0b01101#5 (.Cregidx 2#3 : cregidx) (.Cregidx 6#3 : cregidx) 10#5 14#5 rfl rfl (dec_c1 m1 hb1.bare)
    hb1 hv1 (hs1_mem ▸ hCPl0) hCImg hs1_pc (h104_eq ▸ h104Win)
    (by rw [h104_eq, addr_toNat_eq_of_fits (by decide) h104Fit]; exact h104Al) (h104_eq ▸ h104Span)
  obtain ⟨s2, hs2_eq⟩ := cpuStep_opaque s1 cInst1
  have hv2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hv2'
  have hs2_pc : s2.pc = calleeBase + BitVec.ofNat 64 4 := by
    rw [hs2_eq]; simp [cpuStep, cInst1, _root_.Lantern.RISCV64.lantern_is_active_validator.inst1,
      cpuAdvance_pc, cpuPut_pc, instBytes, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (u64At m (validatorAddr m a idx + 104)) := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 10#5 + _))).reg 14#5 = _
    rw [cpuPut_reg_eq (by decide), h104_eq, hs1_mem, read64Mem_eq_ofNat_u64At s0.mem h104Fit]
    rw [u64At_eq_of_mem_agree s0.mem m (validatorAddr m a idx + 104) h104Fit (fun p hp =>
      (hValAgree p (by unfold Within at hp ⊢; omega)).symm)]
  have hs2_reg (r : Reg) (hr13 : r ≠ 13#5) (hr14 : r ≠ 14#5) : s2.reg r = s0.reg r := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 2) 14#5 _).reg r = _
    rw [cpuPut_reg_ne hr14, cpuAdvance_reg, hs1_reg r hr13]
  have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 2) 14#5 _).reg 13#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs1_13]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_eq]; exact hs1_mem
  have h112_eq : s2.reg 10#5 + (zero_extend (m := 12) (0b01110#5 +++ 0b000#3)).signExtend 64 =
      addr (validatorAddr m a idx + 112) := by
    rw [hs2_reg 10#5 (by decide) (by decide), hs0_10,
      show (zero_extend (m := 12) (0b01110#5 +++ 0b000#3)).signExtend 64 = 112#64 by decide]
    dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
  obtain ⟨m3, hc2, hb3, hv3'⟩ := step_c_ld m2 s2 calleeBase 4 (by decide) (by decide) (by decide) (by decide)
    0x793c#16 callee_h4 (by decide) 0b01110#5 (.Cregidx 2#3 : cregidx) (.Cregidx 7#3 : cregidx) 10#5 15#5 rfl rfl (dec_c2 m2 hb2.bare)
    hb2 hv2 (hs2_mem ▸ hCPl0) hCImg hs2_pc (h112_eq ▸ h112Win)
    (by rw [h112_eq, addr_toNat_eq_of_fits (by decide) h112Fit]; exact h112Al) (h112_eq ▸ h112Span)
  obtain ⟨s3, hs3_eq⟩ := cpuStep_opaque s2 cInst2
  have hv3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hv3'
  have hs3_pc : s3.pc = calleeBase + BitVec.ofNat 64 6 := by
    rw [hs3_eq]; simp [cpuStep, cInst2, _root_.Lantern.RISCV64.lantern_is_active_validator.inst2,
      cpuAdvance_pc, cpuPut_pc, instBytes, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_15 : s3.reg 15#5 = BitVec.ofNat 64 (u64At m (validatorAddr m a idx + 112)) := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 15#5 (read64Mem s2.mem (s2.reg 10#5 + _))).reg 15#5 = _
    rw [cpuPut_reg_eq (by decide), h112_eq, hs2_mem, read64Mem_eq_ofNat_u64At s0.mem h112Fit]
    rw [u64At_eq_of_mem_agree s0.mem m (validatorAddr m a idx + 112) h112Fit (fun p hp =>
      (hValAgree p (by unfold Within at hp ⊢; omega)).symm)]
  have hs3_reg (r : Reg) (hr13 : r ≠ 13#5) (hr14 : r ≠ 14#5) (hr15 : r ≠ 15#5) : s3.reg r = s0.reg r := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 15#5 _).reg r = _
    rw [cpuPut_reg_ne hr15, cpuAdvance_reg, hs2_reg r hr13 hr14]
  have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 15#5 _).reg 13#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs2_13]
  have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (u64At m (validatorAddr m a idx + 104)) := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 15#5 _).reg 14#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs2_14]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq]; exact hs2_mem
  obtain ⟨m4, hc3, hb4, hv4'⟩ := step_c_li m3 s3 calleeBase 6 (by decide) (by decide) (by decide) (by decide)
    0x4801#16 callee_h6 (by decide) 0#6 16#5 (dec_c3 m3 hb3.bare) hb3 hv3 (hs3_mem ▸ hCPl0) hCImg hs3_pc
  obtain ⟨s4, hs4_eq⟩ := cpuStep_opaque s3 cInst3
  have hv4 : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hv4'
  have hs4_pc : s4.pc = calleeBase + BitVec.ofNat 64 8 := by
    rw [hs4_eq]; simp [cpuStep, cInst3, _root_.Lantern.RISCV64.lantern_is_active_validator.inst3,
      cpuAdvance_pc, cpuPut_pc, instBytes, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_16 : s4.reg 16#5 = 0#64 := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 16#5 ((0#6 : BitVec 6).signExtend 64)).reg 16#5 = _
    rw [cpuPut_reg_eq (by decide)]; decide
  have hs4_reg (r : Reg) (hr13 : r ≠ 13#5) (hr14 : r ≠ 14#5) (hr15 : r ≠ 15#5) (hr16 : r ≠ 16#5) :
      s4.reg r = s0.reg r := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 16#5 _).reg r = _
    rw [cpuPut_reg_ne hr16, cpuAdvance_reg, hs3_reg r hr13 hr14 hr15]
  have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 16#5 _).reg 13#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs3_13]
  have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (u64At m (validatorAddr m a idx + 104)) := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 16#5 _).reg 14#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs3_14]
  have hs4_15 : s4.reg 15#5 = BitVec.ofNat 64 (u64At m (validatorAddr m a idx + 112)) := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 16#5 _).reg 15#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs3_15]
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq]; exact hs3_mem
  obtain ⟨m5, hc4, hb5, hv5'⟩ := step_bltu m4 s4 calleeBase 8 (by decide) (by decide) (by decide)
    0x00e6e463#32 callee_w8 (by decide) 8#13 14#5 13#5 (by decide) (dec_c4 m4 hb4.bare)
    hb4 hv4 (hs4_mem ▸ hCPl0) hCImg hs4_pc
  obtain ⟨s5, hs5_eq⟩ := cpuStep_opaque s4 cInst4
  have hv5 : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hv5'
  have hs5_mem : s5.mem = s0.mem := by
    rw [hs5_eq]; dsimp only [cpuStep, cInst4, _root_.Lantern.RISCV64.lantern_is_active_validator.inst4]
    split <;> exact hs4_mem
  have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by
    rw [hs5_eq]; dsimp only [cpuStep, cInst4, _root_.Lantern.RISCV64.lantern_is_active_validator.inst4]
    split <;> rfl
  have h13_nat : (s4.reg 13#5).toNat = u64At m a.epoch := by
    rw [hs4_13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m _)]
  have h14_nat : (s4.reg 14#5).toNat = u64At m (validatorAddr m a idx + 104) := by
    rw [hs4_14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m _)]
  have h15_nat : (s4.reg 15#5).toNat = u64At m (validatorAddr m a idx + 112) := by
    rw [hs4_15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m _)]
  have hC0Acc : dataAccessesAt s0 cInst0 = [{ write := false, address := addr a.epoch, bytes := 8 }] :=
    congrArg (fun p => [DataAccess.mk false p 8]) h0_eq
  have hC1Acc : dataAccessesAt s1 cInst1 =
      [{ write := false, address := addr (validatorAddr m a idx + 104), bytes := 8 }] :=
    congrArg (fun p => [DataAccess.mk false p 8]) h104_eq
  have hC2Acc : dataAccessesAt s2 cInst2 =
      [{ write := false, address := addr (validatorAddr m a idx + 112), bytes := 8 }] :=
    congrArg (fun p => [DataAccess.mk false p 8]) h112_eq
  have hActEq : isValidatorActive a.preset m a.state a.epoch idx =
      decide (u64At m (validatorAddr m a idx + 104) ≤ u64At m a.epoch ∧
        u64At m a.epoch < u64At m (validatorAddr m a idx + 112)) := by
    unfold isValidatorActive
    rw [Lantern.Reference.IsActiveValidator.activeBool_eq]
    rfl
  by_cases hLtAct : u64At m a.epoch < u64At m (validatorAddr m a idx + 104)
  · have hs5_pc : s5.pc = calleeBase + BitVec.ofNat 64 16 := by
      rw [hs5_eq]
      change (if (s4.reg 13#5).toNat < (s4.reg 14#5).toNat then
        { s4 with pc := s4.pc + (8#13 : BitVec 13).signExtend 64 } else cpuAdvance s4 4).pc = _
      rw [h13_nat, h14_nat]; simp only [hLtAct, ↓reduceIte]
      simp [hs4_pc, show (8#13 : BitVec 13).signExtend 64 = 8#64 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hActFalse : actBit = 0#64 := by
      dsimp only [actBit]; rw [hActEq]; simp [show ¬(u64At m (validatorAddr m a idx + 104) ≤ u64At m a.epoch) by omega]
    obtain ⟨mEnd, sEnd, evsTail, hbEnd, hvEnd, hsEnd_pc, hsEnd_10, hsEnd_reg, hsEnd_mem,
        hSpT, hTgtT, hLenT, hdbFT, hdbTT, hCalWalkT, hWalkT⟩ :=
      callee_tail_exec e calleeBase raC allowR m5 s5 spC 0#64 hCR hAllowR hCWin hCCan hRaEven
        hSpFit hSpAl hOutPerm hOutStk hOutApartC hb5 hv5 (hs5_mem ▸ hCPl0) hs5_pc
        ((hs5_reg 1#5).trans ((hs4_reg 1#5 (by decide) (by decide) (by decide) (by decide)).trans hs0_1))
        ((hs5_reg 2#5).trans ((hs4_reg 2#5 (by decide) (by decide) (by decide) (by decide)).trans hs0_2))
        ((hs5_reg 12#5).trans ((hs4_reg 12#5 (by decide) (by decide) (by decide) (by decide)).trans hs0_12))
        ((hs5_reg 16#5).trans hs4_16)
    let evsC := [mkEvent s0 cInst0, mkEvent s1 cInst1, mkEvent s2 cInst2,
      mkEvent s3 cInst3, mkEvent s4 cInst4] ++ evsTail
    have hdbFC : dataBytes e false evsC =
        ((addr8 a.epoch ++ addr8 (validatorAddr m a idx + 104)) ++
          addr8 (validatorAddr m a idx + 112)).filter (pubFilter e) := by
      dsimp only [evsC]
      rw [dataBytes_append, hdbFT, List.append_nil, List.filter_append, List.filter_append, List.append_assoc]
      have hd0 : dataBytes e false [mkEvent s0 cInst0] = (addr8 a.epoch).filter (pubFilter e) := by
        rw [dataBytes_single_addr8 hC0Acc]; simp
      have hd1 : dataBytes e false [mkEvent s1 cInst1] = (addr8 (validatorAddr m a idx + 104)).filter (pubFilter e) := by
        rw [dataBytes_single_addr8 hC1Acc]; simp
      have hd2 : dataBytes e false [mkEvent s2 cInst2] = (addr8 (validatorAddr m a idx + 112)).filter (pubFilter e) := by
        rw [dataBytes_single_addr8 hC2Acc]; simp
      have hd3 : dataBytes e false [mkEvent s3 cInst3] = [] :=
        dataBytes_single_empty (show dataAccessesAt s3 cInst3 = [] by rfl)
      have hd4 : dataBytes e false [mkEvent s4 cInst4] = [] :=
        dataBytes_single_empty (show dataAccessesAt s4 cInst4 = [] by rfl)
      exact dataBytes_cons_append hd0 (dataBytes_cons_append hd1 (dataBytes_cons_keep hd2 (dataBytes_cons_nil hd3 hd4)))
    have hdbTC : dataBytes e true evsC = [] := by
      dsimp only [evsC]
      rw [dataBytes_append, hdbTT, List.append_nil]
      have hd0 : dataBytes e true [mkEvent s0 cInst0] = [] := by rw [dataBytes_single_addr8 hC0Acc]; simp
      have hd1 : dataBytes e true [mkEvent s1 cInst1] = [] := by rw [dataBytes_single_addr8 hC1Acc]; simp
      have hd2 : dataBytes e true [mkEvent s2 cInst2] = [] := by rw [dataBytes_single_addr8 hC2Acc]; simp
      exact dataBytes_cons_nil hd0 (dataBytes_cons_nil hd1 (dataBytes_cons_nil hd2
        (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s3 cInst3 = [] by rfl))
        (dataBytes_single_empty (show dataAccessesAt s4 cInst4 = [] by rfl)))))
    have hCalWalkC : _root_.Lantern.RISCV64.lantern_is_active_validator.SailWalk allowR m0 s0 mEnd sEnd evsC := by
      have hs1_c : s1 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s0 cInst0 := hs1_eq.trans (callee_cpuStep_eq_0 s0)
      have hs2_c : s2 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s1 cInst1 := hs2_eq.trans rfl
      have hs3_c : s3 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s2 cInst2 := hs3_eq.trans rfl
      have hs4_c : s4 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s3 cInst3 := hs4_eq.trans rfl
      have hs5_c : s5 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s4 cInst4 := by rw [hs5_eq]; rfl
      dsimp only [evsC, List.cons_append, List.nil_append]
      rw [callee_event_eq_0]
      exact .step (fun h => by cases h) hc0 hs1_c (stateAgrees_to_callee hAllowR hv1)
        (.step (fun h => by cases h) hc1 hs2_c (stateAgrees_to_callee hAllowR hv2)
        (.step (fun h => by cases h) hc2 hs3_c (stateAgrees_to_callee hAllowR hv3)
        (.step (fun h => by cases h) hc3 hs4_c (stateAgrees_to_callee hAllowR hv4)
        (.step (fun h => by cases h) hc4 hs5_c (stateAgrees_to_callee hAllowR hv5) hCalWalkT))))
    refine ⟨mEnd, sEnd, evsC, hbEnd, hvEnd, hsEnd_pc, hsEnd_10, ?_, ?_, ?_, ?_, ?_, hdbFC, hdbTC, hCalWalkC, ?_⟩
    · intro r hr
      have ⟨_, hne10, hne13, hne14, hne15, hne16⟩ := lp64d_preserved_ne_extra hr
      exact (hsEnd_reg _ hne10).trans ((hs5_reg _).trans (hs4_reg _ hne13 hne14 hne15 hne16))
    · rw [hsEnd_mem, hs5_mem, hActFalse]
    · intro ev hev
      simp only [evsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | ht
      · exact hs0_2
      · exact (hs1_reg 2#5 (by decide)).trans hs0_2
      · exact (hs2_reg 2#5 (by decide) (by decide)).trans hs0_2
      · exact (hs3_reg 2#5 (by decide) (by decide) (by decide)).trans hs0_2
      · exact (hs4_reg 2#5 (by decide) (by decide) (by decide) (by decide)).trans hs0_2
      · exact hSpT ev ht
    · intro ev hev
      simp only [evsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | ht <;> first | rfl | exact hTgtT ev ht
    · dsimp only [evsC]; rw [List.length_append, hLenT]; simp only [hLtAct, ↓reduceIte]; rfl
    · intro mAfter sAfter evAfter hAfter
      dsimp only [evsC]; simp only [List.cons_append, List.nil_append]
      exact .step (fun h => absurd h (by decide)) hc0 hs1_eq hv1
        (.step (fun h => absurd h (by decide)) hc1 hs2_eq hv2
        (.step (fun h => absurd h (by decide)) hc2 hs3_eq hv3
        (.step (fun h => absurd h (by decide)) hc3 hs4_eq hv4
        (.step (fun h => absurd h (by decide)) hc4 hs5_eq hv5 (hWalkT hAfter)))))
  · have hs5_pc : s5.pc = calleeBase + BitVec.ofNat 64 12 := by
      rw [hs5_eq]
      change (if (s4.reg 13#5).toNat < (s4.reg 14#5).toNat then
        { s4 with pc := s4.pc + (8#13 : BitVec 13).signExtend 64 } else cpuAdvance s4 4).pc = _
      rw [h13_nat, h14_nat]; simp only [hLtAct, ↓reduceIte]
      simp [cpuAdvance, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨m6, hc5, hb6, hv6'⟩ := step_sltu m5 s5 calleeBase 12 (by decide) (by decide) (by decide)
      0x00f6b833#32 callee_w12 (by decide) 15#5 13#5 16#5 (dec_c5 m5 hb5.bare)
      hb5 hv5 (hs5_mem ▸ hCPl0) hCImg hs5_pc
    obtain ⟨s6, hs6_eq⟩ := cpuStep_opaque s5 cInst5
    have hv6 : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hv6'
    have hs6_pc : s6.pc = calleeBase + BitVec.ofNat 64 16 := by
      rw [hs6_eq]; simp [cpuStep, cInst5, _root_.Lantern.RISCV64.lantern_is_active_validator.inst5,
        cpuAdvance_pc, cpuPut_pc, instBytes, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs6_16 : s6.reg 16#5 = actBit := by
      rw [hs6_eq]
      change (cpuPut (cpuAdvance s5 4) 16#5 (if (s5.reg 13#5).toNat < (s5.reg 15#5).toNat then 1#64 else 0#64)).reg 16#5 = _
      rw [cpuPut_reg_eq (by decide), hs5_reg 13#5, hs5_reg 15#5, h13_nat, h15_nat]
      dsimp only [actBit]; rw [hActEq]
      by_cases hLtEx : u64At m a.epoch < u64At m (validatorAddr m a idx + 112)
      · have hact : u64At m (validatorAddr m a idx + 104) ≤ u64At m a.epoch := by omega
        simp [hLtEx, hact]
      · simp [hLtEx]
    have hs6_reg (r : Reg) (hr16 : r ≠ 16#5) : s6.reg r = s5.reg r := by
      rw [hs6_eq]; change (cpuPut (cpuAdvance s5 4) 16#5 _).reg r = _
      rw [cpuPut_reg_ne hr16, cpuAdvance_reg]
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_eq]; exact hs5_mem
    obtain ⟨mEnd, sEnd, evsTail, hbEnd, hvEnd, hsEnd_pc, hsEnd_10, hsEnd_reg, hsEnd_mem,
        hSpT, hTgtT, hLenT, hdbFT, hdbTT, hCalWalkT, hWalkT⟩ :=
      callee_tail_exec e calleeBase raC allowR m6 s6 spC actBit hCR hAllowR hCWin hCCan hRaEven
        hSpFit hSpAl hOutPerm hOutStk hOutApartC hb6 hv6 (hs6_mem ▸ hCPl0) hs6_pc
        ((hs6_reg 1#5 (by decide)).trans ((hs5_reg 1#5).trans
          ((hs4_reg 1#5 (by decide) (by decide) (by decide) (by decide)).trans hs0_1)))
        ((hs6_reg 2#5 (by decide)).trans ((hs5_reg 2#5).trans
          ((hs4_reg 2#5 (by decide) (by decide) (by decide) (by decide)).trans hs0_2)))
        ((hs6_reg 12#5 (by decide)).trans ((hs5_reg 12#5).trans
          ((hs4_reg 12#5 (by decide) (by decide) (by decide) (by decide)).trans hs0_12)))
        hs6_16
    let evsC := [mkEvent s0 cInst0, mkEvent s1 cInst1, mkEvent s2 cInst2,
      mkEvent s3 cInst3, mkEvent s4 cInst4, mkEvent s5 cInst5] ++ evsTail
    have hdbFC : dataBytes e false evsC =
        ((addr8 a.epoch ++ addr8 (validatorAddr m a idx + 104)) ++
          addr8 (validatorAddr m a idx + 112)).filter (pubFilter e) := by
      dsimp only [evsC]
      rw [dataBytes_append, hdbFT, List.append_nil, List.filter_append, List.filter_append, List.append_assoc]
      have hd0 : dataBytes e false [mkEvent s0 cInst0] = (addr8 a.epoch).filter (pubFilter e) := by
        rw [dataBytes_single_addr8 hC0Acc]; simp
      have hd1 : dataBytes e false [mkEvent s1 cInst1] = (addr8 (validatorAddr m a idx + 104)).filter (pubFilter e) := by
        rw [dataBytes_single_addr8 hC1Acc]; simp
      have hd2 : dataBytes e false [mkEvent s2 cInst2] = (addr8 (validatorAddr m a idx + 112)).filter (pubFilter e) := by
        rw [dataBytes_single_addr8 hC2Acc]; simp
      have hd3 : dataBytes e false [mkEvent s3 cInst3] = [] :=
        dataBytes_single_empty (show dataAccessesAt s3 cInst3 = [] by rfl)
      have hd4 : dataBytes e false [mkEvent s4 cInst4] = [] :=
        dataBytes_single_empty (show dataAccessesAt s4 cInst4 = [] by rfl)
      have hd5 : dataBytes e false [mkEvent s5 cInst5] = [] :=
        dataBytes_single_empty (show dataAccessesAt s5 cInst5 = [] by rfl)
      exact dataBytes_cons_append hd0 (dataBytes_cons_append hd1 (dataBytes_cons_keep hd2
        (dataBytes_cons_nil hd3 (dataBytes_cons_nil hd4 hd5))))
    have hdbTC : dataBytes e true evsC = [] := by
      dsimp only [evsC]
      rw [dataBytes_append, hdbTT, List.append_nil]
      have hd0 : dataBytes e true [mkEvent s0 cInst0] = [] := by rw [dataBytes_single_addr8 hC0Acc]; simp
      have hd1 : dataBytes e true [mkEvent s1 cInst1] = [] := by rw [dataBytes_single_addr8 hC1Acc]; simp
      have hd2 : dataBytes e true [mkEvent s2 cInst2] = [] := by rw [dataBytes_single_addr8 hC2Acc]; simp
      exact dataBytes_cons_nil hd0 (dataBytes_cons_nil hd1 (dataBytes_cons_nil hd2
        (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s3 cInst3 = [] by rfl))
        (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s4 cInst4 = [] by rfl))
        (dataBytes_single_empty (show dataAccessesAt s5 cInst5 = [] by rfl))))))
    have hCalWalkC : _root_.Lantern.RISCV64.lantern_is_active_validator.SailWalk allowR m0 s0 mEnd sEnd evsC := by
      have hs1_c : s1 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s0 cInst0 := hs1_eq.trans (callee_cpuStep_eq_0 s0)
      have hs2_c : s2 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s1 cInst1 := hs2_eq.trans rfl
      have hs3_c : s3 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s2 cInst2 := hs3_eq.trans rfl
      have hs4_c : s4 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s3 cInst3 := hs4_eq.trans rfl
      have hs5_c : s5 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s4 cInst4 := by rw [hs5_eq]; rfl
      have hs6_c : s6 = _root_.Lantern.RISCV64.lantern_is_active_validator.cpuStep s5 cInst5 := hs6_eq.trans rfl
      dsimp only [evsC, List.cons_append, List.nil_append]
      rw [callee_event_eq_0]
      exact .step (fun h => by cases h) hc0 hs1_c (stateAgrees_to_callee hAllowR hv1)
        (.step (fun h => by cases h) hc1 hs2_c (stateAgrees_to_callee hAllowR hv2)
        (.step (fun h => by cases h) hc2 hs3_c (stateAgrees_to_callee hAllowR hv3)
        (.step (fun h => by cases h) hc3 hs4_c (stateAgrees_to_callee hAllowR hv4)
        (.step (fun h => by cases h) hc4 hs5_c (stateAgrees_to_callee hAllowR hv5)
        (.step (fun h => by cases h) hc5 hs6_c (stateAgrees_to_callee hAllowR hv6) hCalWalkT)))))
    refine ⟨mEnd, sEnd, evsC, hbEnd, hvEnd, hsEnd_pc, hsEnd_10, ?_, ?_, ?_, ?_, ?_, hdbFC, hdbTC, hCalWalkC, ?_⟩
    · intro r hr
      have ⟨_, hne10, hne13, hne14, hne15, hne16⟩ := lp64d_preserved_ne_extra hr
      exact (hsEnd_reg _ hne10).trans ((hs6_reg _ hne16).trans ((hs5_reg _).trans (hs4_reg _ hne13 hne14 hne15 hne16)))
    · rw [hsEnd_mem, hs6_mem]
    · intro ev hev
      simp only [evsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | ht
      · exact hs0_2
      · exact (hs1_reg 2#5 (by decide)).trans hs0_2
      · exact (hs2_reg 2#5 (by decide) (by decide)).trans hs0_2
      · exact (hs3_reg 2#5 (by decide) (by decide) (by decide)).trans hs0_2
      · exact (hs4_reg 2#5 (by decide) (by decide) (by decide) (by decide)).trans hs0_2
      · exact ((hs5_reg 2#5).trans (hs4_reg 2#5 (by decide) (by decide) (by decide) (by decide))).trans hs0_2
      · exact hSpT ev ht
    · intro ev hev
      simp only [evsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | ht <;> first | rfl | exact hTgtT ev ht
    · dsimp only [evsC]; rw [List.length_append, hLenT]; simp only [hLtAct, ↓reduceIte]; rfl
    · intro mAfter sAfter evAfter hAfter
      dsimp only [evsC]; simp only [List.cons_append, List.nil_append]
      exact .step (fun h => absurd h (by decide)) hc0 hs1_eq hv1
        (.step (fun h => absurd h (by decide)) hc1 hs2_eq hv2
        (.step (fun h => absurd h (by decide)) hc2 hs3_eq hv3
        (.step (fun h => absurd h (by decide)) hc3 hs4_eq hv4
        (.step (fun h => absurd h (by decide)) hc4 hs5_eq hv5
        (.step (fun h => absurd h (by decide)) hc5 hs6_eq hv6 (hWalkT hAfter))))))

/-! ### Reference Trace Helpers -/

private def iterReads (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) :
    List Lantern.Reference.Address :=
  addr8 a.epoch ++ addr8 (validatorAddr m a idx + 104) ++ addr8 (validatorAddr m a idx + 112)

private def loopReads (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List Lantern.Reference.Address
  | _, 0 => []
  | idx, rem + 1 => iterReads m a idx ++ loopReads m a (idx + 1) rem

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let head :=
    addr8 (a.state + validatorsCountOffset a.preset) ++
    addr8 (a.state + validatorsOffset a.preset) ++
    addr8 a.out
  let raw :=
    if listSize m a.out < 24 + 8 * validatorsCount m a then head
    else head ++ loopReads m a 0 (validatorsCount m a)
  raw.filter (pubFilter e)

private def loopWrites (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Lantern.Reference.Address
  | _, 0, _ => []
  | idx, rem + 1, cursor =>
    if isValidatorActive a.preset m a.state a.epoch idx then
      addr8 (a.out + 24 + 8 * cursor) ++ loopWrites m a (idx + 1) rem (cursor + 1)
    else
      loopWrites m a (idx + 1) rem cursor

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then []
  else
    (addr8 (a.out + 8) ++
      loopWrites m a 0 (validatorsCount m a) 0 ++
      addr8 (a.out + 16)).filter (pubFilter e)

private def expectedCalls (m : Lantern.Reference.Memory) (a : Args) : List String :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then []
  else List.replicate (validatorsCount m a) "lantern_is_active_validator"

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 19
  | idx, rem + 1 =>
    (12 + (if u64At m a.epoch < u64At m (validatorAddr m a idx + 104) then 8 else 9) +
      (if isValidatorActive a.preset m a.state a.epoch idx then 2 else 0)) +
      loopSteps m a (idx + 1) rem

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then 42
  else 32 + loopSteps m a 0 (validatorsCount m a)

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  51 + 23 * validatorsCount m a

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ idx rem, loopSteps m a idx rem ≤ 19 + 23 * rem
  | _, 0 => by simp [loopSteps]
  | idx, rem + 1 => by
    have ih := loopSteps_le m a (idx + 1) rem
    simp only [loopSteps]
    split <;> split <;> omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  have hloop := loopSteps_le m a 0 (validatorsCount m a)
  unfold expectedSteps stepBound
  split <;> omega

/-! ### Loop Body Step, Loop Induction & Loop Exit -/

private theorem loopBytes_eq (p : Preset) (hi20 : BitVec 20) (lo12 : BitVec 12) :
    (∀ k, k + 2 ≤ 40 → 4 ≤ k → (k + 2 ≤ 10 ∨ 18 ≤ k) → (k + 2 ≤ 20 ∨ 24 ≤ k) → k + 2 ≤ 38 →
      linkedByte p hi20 lo12 (loopOff p + k + 1) +++ linkedByte p hi20 lo12 (loopOff p + k) =
        BitVec.ofNat 8 (((tailListA[28 + k + 1]?).getD default).toNat) +++
        BitVec.ofNat 8 (((tailListA[28 + k]?).getD default).toNat)) ∧
    (∀ k, k + 4 ≤ 40 → 4 ≤ k → (k + 4 ≤ 10 ∨ 18 ≤ k) → (k + 4 ≤ 20 ∨ 24 ≤ k) → k + 4 ≤ 38 →
      ((linkedByte p hi20 lo12 (loopOff p + k + 3) +++ linkedByte p hi20 lo12 (loopOff p + k + 2)) +++
        linkedByte p hi20 lo12 (loopOff p + k + 1)) +++ linkedByte p hi20 lo12 (loopOff p + k) =
        ((BitVec.ofNat 8 (((tailListA[28 + k + 3]?).getD default).toNat) +++
          BitVec.ofNat 8 (((tailListA[28 + k + 2]?).getD default).toNat)) +++
          BitVec.ofNat 8 (((tailListA[28 + k + 1]?).getD default).toNat)) +++
          BitVec.ofNat 8 (((tailListA[28 + k]?).getD default).toNat)) := by
  constructor
  · intro k hk h0 h10 h20 h38
    rw [show loopOff p + k + 1 = pre2Off p + (28 + k + 1) from by dsimp only [loopOff]; omega,
      show loopOff p + k = pre2Off p + (28 + k) from by dsimp only [loopOff]; omega,
      linkedByte_tail_unreloc p hi20 lo12 (28 + k + 1) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc p hi20 lo12 (28 + k) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailA_eq_at (28 + k + 1) (by omega),
      bytes0_tailA_eq_at (28 + k) (by omega)]
  · intro k hk h0 h10 h20 h38
    rw [show loopOff p + k + 3 = pre2Off p + (28 + k + 3) from by dsimp only [loopOff]; omega,
      show loopOff p + k + 2 = pre2Off p + (28 + k + 2) from by dsimp only [loopOff]; omega,
      show loopOff p + k + 1 = pre2Off p + (28 + k + 1) from by dsimp only [loopOff]; omega,
      show loopOff p + k = pre2Off p + (28 + k) from by dsimp only [loopOff]; omega,
      linkedByte_tail_unreloc p hi20 lo12 (28 + k + 3) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc p hi20 lo12 (28 + k + 2) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc p hi20 lo12 (28 + k + 1) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc p hi20 lo12 (28 + k) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailA_eq_at (28 + k + 3) (by omega),
      bytes0_tailA_eq_at (28 + k + 2) (by omega),
      bytes0_tailA_eq_at (28 + k + 1) (by omega),
      bytes0_tailA_eq_at (28 + k) (by omega)]

set_option maxRecDepth 65536 in
private theorem eval_loop_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (idx rem : Nat)
    (mT : SailMachine) (sT : CPU)
    (hbT : ScalarBoard mT) (hvT : StateAgrees e.canRead mT sT)
    (hPcT : sT.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 30))
    (hSpT : sT.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS4T : sT.reg 20#5 = addr (validatorAddr m a idx))
    (hS5T : sT.reg 21#5 = BitVec.ofNat 64 (rem + 1))
    (hS6T : sT.reg 22#5 = BitVec.ofNat 64 idx)
    (hPlT : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base sT.mem) :
    ∃ mN sN evsTail,
      ScalarBoard mN ∧ StateAgrees e.canRead mN sN ∧
      sN.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      sN.reg 20#5 = addr (validatorAddr m a (idx + 1)) ∧
      sN.reg 21#5 = BitVec.ofNat 64 rem ∧
      sN.reg 22#5 = BitVec.ofNat 64 (idx + 1) ∧
      (∀ r : Reg, r ≠ 20#5 → r ≠ 21#5 → r ≠ 22#5 → sN.reg r = sT.reg r) ∧
      sN.mem = sT.mem ∧
      evsTail.length = 4 ∧
      (∀ ev ∈ evsTail, ev.sp = e.cpu.reg 2#5 - 112#64) ∧
      (∀ ev ∈ evsTail, ev.target = none) ∧
      dataBytes e false evsTail = [] ∧
      dataBytes e true evsTail = [] ∧
      ∀ {mAfter sAfter evAfter},
        SailDWalk e.canRead 0 mN sN mAfter sAfter evAfter →
        SailDWalk e.canRead 0 mT sT mAfter sAfter (evsTail ++ evAfter) := by
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hLoopLen : loopOff a.preset + 40 ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp [loopOff, pre2Off, presetTextBytes] <;> decide
  have hFetchLen : loopOff a.preset + 42 ≤ fetchTextBytes a.preset := by
    cases a.preset <;> dsimp [loopOff, pre2Off, fetchTextBytes] <;> decide
  have hMod : loopOff a.preset % 2 = 0 := by
    cases a.preset <;> dsimp [loopOff, pre2Off] <;> decide
  have hLb := loopBytes_eq a.preset hi20 lo12
  -- +30 (4B): addi s4, s4, 128
  obtain ⟨m1, ht0, hb1, hv1'⟩ := step_addi mT sT e.base (loopOff a.preset + 30) (by omega)
    (presetText_le_fetchText a.preset) (by omega) 0x080a0a13#32
    (by rw [hLb.2 30 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
    (by decide) 0x80#12 20#5 20#5 (dec_addi_s4_128 mT hbT.bare) hbT hvT hPlT hImg hPcT
  obtain ⟨s1, hs1_eq⟩ := cpuStep_opaque sT (iAddi 0x80#12 20#5 20#5)
  have hv1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hv1'
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 34) := by
    rw [hs1_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hPcT, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_s4 : s1.reg 20#5 = addr (validatorAddr m a (idx + 1)) := by
    rw [hs1_eq]; change (cpuPut (cpuAdvance sT 4) 20#5 (sT.reg 20#5 + (0x80#12 : BitVec 12).signExtend 64)).reg 20#5 = _
    rw [cpuPut_reg_eq (by decide), hS4T, show (0x80#12 : BitVec 12).signExtend 64 = 128#64 by decide]
    simp [addr, Lantern.Reference.addr, validatorAddr, validatorAddrAt, validatorMemBytes,
      Nat.mul_add, Nat.add_assoc, ← BitVec.ofNat_add]
  have hs1_reg (r : Reg) (hr : r ≠ 20#5) : s1.reg r = sT.reg r := by
    rw [hs1_eq]; change (cpuPut (cpuAdvance sT 4) 20#5 _).reg r = _; rw [cpuPut_reg_ne hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = sT.mem := by rw [hs1_eq]; rfl
  -- +34 (2B): c.addi s6, 1
  obtain ⟨m2, ht1, hb2, hv2'⟩ := step_c_addi m1 s1 e.base (loopOff a.preset + 34) (by omega)
    (by omega) (presetText_le_fetchText a.preset) (by omega) 0x0b05#16
    (by rw [hLb.1 34 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
    (by decide) 1#6 22#5 (dec_caddi_s6_1 m1 hb1.bare) hb1 hv1 (hs1_mem ▸ hPlT) hImg hs1_pc
  obtain ⟨s2, hs2_eq⟩ := cpuStep_opaque s1 (iCaddi 1#6 22#5)
  have hv2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hv2'
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 36) := by
    rw [hs2_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_s6 : s2.reg 22#5 = BitVec.ofNat 64 (idx + 1) := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 2) 22#5 (s1.reg 22#5 + (1#6 : BitVec 6).signExtend 64)).reg 22#5 = _
    rw [cpuPut_reg_eq (by decide), hs1_reg 22#5 (by decide), hS6T,
      show (1#6 : BitVec 6).signExtend 64 = 1#64 by decide, ← BitVec.ofNat_add]
  have hs2_reg (r : Reg) (hr20 : r ≠ 20#5) (hr22 : r ≠ 22#5) : s2.reg r = sT.reg r := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 2) 22#5 _).reg r = _
    rw [cpuPut_reg_ne hr22, cpuAdvance_reg, hs1_reg r hr20]
  have hs2_s4 : s2.reg 20#5 = addr (validatorAddr m a (idx + 1)) := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 2) 22#5 _).reg 20#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs1_s4]
  have hs2_mem : s2.mem = sT.mem := by rw [hs2_eq]; exact hs1_mem
  -- +36 (2B): c.addi s5, -1
  obtain ⟨m3, ht2, hb3, hv3'⟩ := step_c_addi m2 s2 e.base (loopOff a.preset + 36) (by omega)
    (by omega) (presetText_le_fetchText a.preset) (by omega) 0x1afd#16
    (by rw [hLb.1 36 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
    (by decide) 0x3f#6 21#5 (dec_caddi_s5_m1 m2 hb2.bare) hb2 hv2 (hs2_mem ▸ hPlT) hImg hs2_pc
  obtain ⟨s3, hs3_eq⟩ := cpuStep_opaque s2 (iCaddi 0x3f#6 21#5)
  have hv3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hv3'
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 38) := by
    rw [hs3_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_s5 : s3.reg 21#5 = BitVec.ofNat 64 rem := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 21#5 (s2.reg 21#5 + (0x3f#6 : BitVec 6).signExtend 64)).reg 21#5 = _
    rw [cpuPut_reg_eq (by decide), hs2_reg 21#5 (by decide) (by decide), hS5T,
      show (0x3f#6 : BitVec 6).signExtend 64 = -(1#64) by decide,
      BitVec.ofNat_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  have hs3_reg (r : Reg) (hr20 : r ≠ 20#5) (hr21 : r ≠ 21#5) (hr22 : r ≠ 22#5) : s3.reg r = sT.reg r := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 21#5 _).reg r = _
    rw [cpuPut_reg_ne hr21, cpuAdvance_reg, hs2_reg r hr20 hr22]
  have hs3_s4 : s3.reg 20#5 = addr (validatorAddr m a (idx + 1)) := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 21#5 _).reg 20#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs2_s4]
  have hs3_s6 : s3.reg 22#5 = BitVec.ofNat 64 (idx + 1) := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 21#5 _).reg 22#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs2_s6]
  have hs3_mem : s3.mem = sT.mem := by rw [hs3_eq]; exact hs2_mem
  -- +38 (2B): c.j -40
  obtain ⟨mN, ht3, hbN, hvN'⟩ := step_c_j_loop m3 s3 e.base (loopOff a.preset + 38) (by omega)
    (by omega) (presetText_le_fetchText a.preset) (by omega) (linkedByte_cj_loop a.preset hi20 lo12)
    hb3 hv3 (hs3_mem ▸ hPlT) hImg hs3_pc
  obtain ⟨sN, hsN_eq⟩ := cpuStep_opaque s3 iCjLoop
  have hvN : StateAgrees e.canRead mN sN := hsN_eq ▸ hvN'
  have hsN_pc : sN.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) := by
    rw [hsN_eq]
    change s3.pc + ((0x7ed#11 +++ 0#1 : BitVec 12).signExtend 64) = _
    have hse : ((0x7ed#11 +++ 0#1 : BitVec 12).signExtend 64) = -(38#64) := by decide
    rw [hs3_pc, BitVec.add_assoc, hse, BitVec.ofNat_add, ← BitVec.sub_eq_add_neg,
      BitVec.add_sub_cancel]
  have hsN_reg (r : Reg) : sN.reg r = s3.reg r := by
    rw [hsN_eq]; exact cpuStep_c_j_reg s3 0x7ed#11 r
  have hsN_mem : sN.mem = sT.mem := by
    rw [hsN_eq, cpuStep_c_j_mem]; exact hs3_mem
  let evsTail : List Event :=
    [mkEvent sT (iAddi 0x80#12 20#5 20#5), mkEvent s1 (iCaddi 1#6 22#5),
     mkEvent s2 (iCaddi 0x3f#6 21#5), mkEvent s3 iCjLoop]
  have hdbF : dataBytes e false evsTail = [] := by
    dsimp only [evsTail]
    exact dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt sT _ = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s1 _ = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s2 _ = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s3 _ = [] by rfl))))
  have hdbT : dataBytes e true evsTail = [] := by
    dsimp only [evsTail]
    exact dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt sT _ = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s1 _ = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s2 _ = [] by rfl))
      (dataBytes_single_empty (show dataAccessesAt s3 _ = [] by rfl))))
  refine ⟨mN, sN, evsTail, hbN, hvN, hsN_pc, (hsN_reg 20#5).trans hs3_s4,
    (hsN_reg 21#5).trans hs3_s5, (hsN_reg 22#5).trans hs3_s6,
    fun r h20 h21 h22 => (hsN_reg r).trans (hs3_reg r h20 h21 h22), hsN_mem, rfl, ?_, ?_, hdbF, hdbT, ?_⟩
  · intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl
    · exact hSpT
    · exact (hs1_reg 2#5 (by decide)).trans hSpT
    · exact (hs2_reg 2#5 (by decide) (by decide)).trans hSpT
    · exact (hs3_reg 2#5 (by decide) (by decide) (by decide)).trans hSpT
  · intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> rfl
  · intro mAfter sAfter evAfter hAfter
    exact .step (fun _ => rfl) ht0 hs1_eq hv1
      (.step (fun _ => rfl) ht1 hs2_eq hv2
      (.step (fun _ => rfl) ht2 hs3_eq hv3
      (.step (fun _ => rfl) ht3 hsN_eq hvN hAfter)))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 65536 in
private theorem eval_loop_step (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12) (calleeBase : Addr)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSuff : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    (hCName : e.calleeName calleeBase = "lantern_is_active_validator")
    (hTgtCalc : ((e.base + BitVec.ofNat 64 (relocOff a.preset)) + (hi20 +++ 0#12).signExtend 64) +
      lo12.signExtend 64 = calleeBase)
    (hCWin : RAMWindow calleeBase calleeTextBytes) (hC4 : calleeBase.toNat % 4 = 0)
    (hCCan : ∀ j < calleeTextBytes, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true)
    (hCProps : ∀ q, Within calleeBase.toNat calleeTextBytes q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true)
    (hCBytes : ∀ i < calleeTextBytes, e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = calleeByte i)
    (idx rem cnt : Nat)
    (hTot : idx + (rem + 1) = validatorsCount m a)
    (hCntEq : cnt = (collectActive a.preset m a.state a.epoch 0 idx).length)
    (mL : SailMachine) (sL : CPU)
    (hbL : ScalarBoard mL) (hvL : StateAgrees e.canRead mL sL)
    (hPcL : sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset))
    (hSpL : sL.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS2L : sL.reg 18#5 = addr a.epoch) (hS3L : sL.reg 19#5 = addr a.out)
    (hS4L : sL.reg 20#5 = addr (validatorAddr m a idx))
    (hS5L : sL.reg 21#5 = BitVec.ofNat 64 (rem + 1))
    (hS6L : sL.reg 22#5 = BitVec.ofNat 64 idx)
    (hS7L : sL.reg 23#5 = addr (a.out + 24 + 8 * cnt))
    (hS8L : sL.reg 8#5 = e.cpu.reg 8#5) (hS27L : sL.reg 27#5 = e.cpu.reg 27#5)
    (hGpTpL : sL.reg 3#5 = e.cpu.reg 3#5 ∧ sL.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs sL.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hSize : HoldsU64 sL.mem a.out (listSize m a.out))
    (hOff : listOffset sL.mem a.out = 24)
    (hEntries : ∀ i : Fin cnt,
      HoldsU64 sL.mem (a.out + 24 + 8 * i.val)
        ((collectActive a.preset m a.state a.epoch 0 idx).get ⟨i.val, hCntEq ▸ i.isLt⟩))
    (hOutMem : ∀ p, ¬stack e p → ¬writtenOutput a cnt p → sL.mem p = e.cpu.mem p)
    (hPlL : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base sL.mem) :
    let sp1 := e.cpu.reg 2#5 - 112#64
    let active := isValidatorActive a.preset m a.state a.epoch idx
    let cnt' := if active then cnt + 1 else cnt
    ∃ mN sN evsIter,
      ScalarBoard mN ∧ StateAgrees e.canRead mN sN ∧
      sN.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
      sN.reg 2#5 = sp1 ∧ sN.reg 18#5 = addr a.epoch ∧ sN.reg 19#5 = addr a.out ∧
      sN.reg 20#5 = addr (validatorAddr m a (idx + 1)) ∧
      sN.reg 21#5 = BitVec.ofNat 64 rem ∧
      sN.reg 22#5 = BitVec.ofNat 64 (idx + 1) ∧
      sN.reg 23#5 = addr (a.out + 24 + 8 * cnt') ∧
      sN.reg 8#5 = e.cpu.reg 8#5 ∧ sN.reg 27#5 = e.cpu.reg 27#5 ∧
      (sN.reg 3#5 = e.cpu.reg 3#5 ∧ sN.reg 4#5 = e.cpu.reg 4#5) ∧
      SavedRegs sN.mem sp1 e.cpu ∧
      HoldsU64 sN.mem a.out (listSize m a.out) ∧
      listOffset sN.mem a.out = 24 ∧
      (∀ i : Fin cnt',
        HoldsU64 sN.mem (a.out + 24 + 8 * i.val)
          ((collectActive a.preset m a.state a.epoch 0 (idx + 1)).get ⟨i.val, by
            have hi_lt' : i.val < if active then cnt + 1 else cnt := i.isLt
            dsimp only [active] at hi_lt'
            rw [collectActive_succ, List.length_append, ← hCntEq]
            by_cases ha : isValidatorActive a.preset m a.state a.epoch idx
            · simp [ha] at hi_lt' ⊢; omega
            · simp [ha] at hi_lt' ⊢; omega⟩)) ∧
      (∀ p, ¬stack e p → ¬writtenOutput a cnt' p → sN.mem p = e.cpu.mem p) ∧
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
        (linkedByte a.preset hi20 lo12) e.base sN.mem ∧
      evsIter.length =
        12 + (if u64At m a.epoch < u64At m (validatorAddr m a idx + 104) then 8 else 9) +
          (if active then 2 else 0) ∧
      (∀ ev ∈ evsIter, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      calls e evsIter = ["lantern_is_active_validator"] ∧
      dataBytes e false evsIter = (iterReads m a idx).filter (pubFilter e) ∧
      dataBytes e true evsIter =
        (if active then (addr8 (a.out + 24 + 8 * cnt)).filter (pubFilter e) else []) ∧
      ∀ {mAfter sAfter evAfter},
        SailDWalk e.canRead 0 mN sN mAfter sAfter evAfter →
        SailDWalk e.canRead 0 mL sL mAfter sAfter (evsIter ++ evAfter) := by
  intro sp1 active cnt'
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hAdm.stackRAM; change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by
    have hram := hAdm.stackRAM; rw [hsp2] at hram; omega
  have hsp1_nat : sp1.toNat = (e.cpu.reg 2#5).toNat - 112 := by
    dsimp only [sp1]; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hsp1_hi : sp1.toNat + 112 ≤ 2 ^ 64 := by omega
  have hSp8 : (e.cpu.reg 2#5).toNat % 8 = 0 := by have := hAdm.spAligned; rw [hsp2] at this; omega
  have hSpAl : sp1.toNat % 8 = 0 := by rw [hsp1_nat]; omega
  have hSpFit : Fits sp1.toNat 8 := by unfold Fits; omega
  have hSpWin : RAMWindow sp1 8 := by
    have := stack_win_of_perm e hCR hAdm.stackPerm hb112 hsp2 hlo hhi 0 (by decide)
    simpa using this
  have hSpSpan : canReadSpan e.canRead sp1 8 = true := by
    have := stack_canReadSpan8 e hAdm.stackPerm hb112 hsp2 hlo hhi 0 (by decide)
    simpa using this
  have hSpStk : ∀ j < 8, stack e (sp1 + BitVec.ofNat 64 j) := fun j hj => by
    have := stack_within hb112 hsp2 (off := j) (by omega) hlo hhi
    simpa [sp1] using this
  have hLoopLen : loopOff a.preset + 40 ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp [loopOff, pre2Off, presetTextBytes] <;> decide
  have hFetchLen : loopOff a.preset + 40 ≤ fetchTextBytes a.preset := by
    cases a.preset <;> dsimp [loopOff, pre2Off, fetchTextBytes] <;> decide
  have hMod : loopOff a.preset % 2 = 0 := by
    cases a.preset <;> dsimp [loopOff, pre2Off] <;> decide
  have hLb := loopBytes_eq a.preset hi20 lo12
  have hIdxLt : idx < validatorsCount m a := by omega
  have hValCntLt : validatorsCount m a < 2 ^ 57 := validatorsCount_lt_pow57 hEnt
  have hValFit : Fits (validatorAddr m a idx) 128 := validatorAddr_fits hEnt hIdxLt
  have hValAl : validatorAddr m a idx % 8 = 0 := validatorAddr_mod8 hEnt idx
  have hEpFit : Fits a.epoch 8 := hEnt.2.2.2.2.2.2.1
  have hEpAl : a.epoch % 8 = 0 := hEnt.2.2.2.2.2.1
  have hCntLe : cnt ≤ idx := by
    rw [hCntEq]
    simpa using collectActive_length_le a.preset m a.state a.epoch 0 idx
  have hOutFitFull : Fits a.out (listSize m a.out) := hEnt.2.2.2.2.2.2.2.2.2.1
  have hSlotFit : Fits (a.out + 24 + 8 * cnt) 8 := by unfold Fits at hOutFitFull ⊢; omega
  have hSlotAl : (a.out + 24 + 8 * cnt) % 8 = 0 := by
    have := hEnt.2.2.2.2.2.2.2.1; omega
  have hSlotApartStk : a.out + 24 + 8 * cnt + 8 ≤ sp1.toNat ∨ sp1.toNat + 112 ≤ a.out + 24 + 8 * cnt := by
    by_cases h1 : a.out + 24 + 8 * cnt + 8 ≤ sp1.toNat
    · exact Or.inl h1
    · by_cases h2 : sp1.toNat + 112 ≤ a.out + 24 + 8 * cnt
      · exact Or.inr h2
      · exfalso
        by_cases hle : sp1.toNat ≤ a.out + 24 + 8 * cnt
        · have hw : Within a.out (listSize m a.out) (addr (a.out + 24 + 8 * cnt)) := by
            unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega)]; omega
          have hs : stack e (addr (a.out + 24 + 8 * cnt)) := by
            unfold stack; rw [hb112, hsp2]; unfold addr
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hSlotFit; omega)]; omega
          exact (hAdm.stackApart _ hs).2.2 hw
        · have hw : Within a.out (listSize m a.out) sp1 := by unfold Within; omega
          have hs : stack e sp1 := by unfold stack; rw [hb112, hsp2]; omega
          exact (hAdm.stackApart _ hs).2.2 hw
  have hSlotWin : RAMWindow (addr (a.out + 24 + 8 * cnt)) 8 := by
    refine ramWindow_of_perm8 e hCR hSlotFit (fun j hj => ?_)
    have hw : Within a.out (listSize m a.out) (addr (a.out + 24 + 8 * cnt) + BitVec.ofNat 64 j) := by
      have hw1 := within_of_add hSlotFit hj
      unfold Within at hw1 ⊢; omega
    exact (hAdm.writePerm _ hw).1
  have hAgreeNonOut : ∀ p, spec.readable m a p → ¬spec.writable m a p → sL.mem p = m p := fun p hr hnw => by
    rw [hOutMem p (fun hs => (hAdm.stackApart p hs).2.1 hr) (fun h => hnw (writtenOutput_within (by omega) h)), hAdm.memory p]
  have hValAgree : ∀ p, Within (validatorAddr m a idx) 128 p → sL.mem p = m p := fun p hp => by
    have hrd : spec.readable m a p := Or.inr (Or.inl (within_validator_of_lt hIdxLt hp))
    have hnw : ¬spec.writable m a p := fun hw => by
      have hap := hEnt.2.2.2.2.2.2.2.2.2.2.2.1
      have hvw := within_validator_of_lt hIdxLt hp
      change Within a.out (listSize m a.out) p at hw
      dsimp only [Apart] at hap; unfold Within at hw hvw; omega
    exact hAgreeNonOut p hrd hnw
  have hEpAgree : ∀ p, Within a.epoch 8 p → sL.mem p = m p := fun p hp => by
    have hrd : spec.readable m a p := Or.inr (Or.inr (Or.inl hp))
    have hnw : ¬spec.writable m a p := fun hw => by
      have hap := hEnt.2.2.2.2.2.2.2.2.2.2.2.2
      change Within a.out (listSize m a.out) p at hw
      dsimp only [Apart] at hap; unfold Within at hw hp; omega
    exact hAgreeNonOut p hrd hnw
  have hCPlL : CodePlaced calleeTextBytes calleeTextBytes calleeByte calleeBase sL.mem := by
    refine ⟨hCWin, hC4, fun i hi => ?_⟩
    have hc := hCProps _ (within_base_add hCWin.noWrap hi)
    have hnw : ¬spec.writable m a (calleeBase + BitVec.ofNat 64 i) := fun hw =>
      hc.2.2.2 (hAdm.writePerm _ hw).2
    rw [hOutMem _ hc.2.1 (fun h => hnw (writtenOutput_within (by omega) h)), hCBytes i hi]
  -- +0 (4B): beqz s5, +40 (not taken)
  obtain ⟨m1, hsL0, hb1, hv1'⟩ := step_beqz mL sL e.base (loopOff a.preset) (by omega)
    (presetText_le_fetchText a.preset) hMod 0x020a8463#32 (linkedByte_beqz_exit a.preset hi20 lo12) (by decide)
    40#13 21#5 (by decide) (dec_beqz_40_s5 mL hbL.bare) hbL hvL hPlL hImg hPcL
  obtain ⟨s1, hs1_eq⟩ := cpuStep_opaque sL (iBeqz 40#13 21#5)
  have hv1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hv1'
  have hRemNe : ¬(sL.reg 21#5 = sL.reg 0#5) := by
    rw [hS5L]; change BitVec.ofNat 64 (rem + 1) ≠ 0#64
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change rem + 1 = 0 at this; omega
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 4) := by
    rw [hs1_eq]; dsimp only [cpuStep, iBeqz]
    simp only [hRemNe, ↓reduceIte]
    simp [cpuAdvance_pc, instBytes, hPcL, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_reg (r : Reg) : s1.reg r = sL.reg r := by
    rw [hs1_eq]; dsimp only [cpuStep, iBeqz]
    simp only [hRemNe, ↓reduceIte]; rfl
  have hs1_mem : s1.mem = sL.mem := by
    rw [hs1_eq]; dsimp only [cpuStep, iBeqz]
    simp only [hRemNe, ↓reduceIte]; rfl
  -- +4 (2B): c.mv a0, s4
  obtain ⟨m2, hsL1, hb2, hv2'⟩ := step_c_mv m1 s1 e.base (loopOff a.preset + 4) (by omega)
    (by omega) (presetText_le_fetchText a.preset) (by omega) 0x8552#16
    (by rw [hLb.1 4 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
    (by decide) 10#5 20#5 (dec_mv_a0_s4 m1 hb1.bare) hb1 hv1 (hs1_mem ▸ hPlL) hImg hs1_pc
  obtain ⟨s2, hs2_eq⟩ := cpuStep_opaque s1 (iCmv 10#5 20#5)
  have hv2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hv2'
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 6) := by
    rw [hs2_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_10 : s2.reg 10#5 = addr (validatorAddr m a idx) := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 2) 10#5 (s1.reg 20#5)).reg 10#5 = _
    rw [cpuPut_reg_eq (by decide), hs1_reg 20#5, hS4L]
  have hs2_reg (r : Reg) (hr10 : r ≠ 10#5) : s2.reg r = sL.reg r := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 2) 10#5 _).reg r = _
    rw [cpuPut_reg_ne hr10, cpuAdvance_reg, hs1_reg r]
  have hs2_mem : s2.mem = sL.mem := by rw [hs2_eq]; exact hs1_mem
  -- +6 (2B): c.mv a1, s2
  obtain ⟨m3, hsL2, hb3, hv3'⟩ := step_c_mv m2 s2 e.base (loopOff a.preset + 6) (by omega)
    (by omega) (presetText_le_fetchText a.preset) (by omega) 0x85ca#16
    (by rw [hLb.1 6 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
    (by decide) 11#5 18#5 (dec_mv_a1_s2 m2 hb2.bare) hb2 hv2 (hs2_mem ▸ hPlL) hImg hs2_pc
  obtain ⟨s3, hs3_eq⟩ := cpuStep_opaque s2 (iCmv 11#5 18#5)
  have hv3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hv3'
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 8) := by
    rw [hs3_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_11 : s3.reg 11#5 = addr a.epoch := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 11#5 (s2.reg 18#5)).reg 11#5 = _
    rw [cpuPut_reg_eq (by decide), hs2_reg 18#5 (by decide), hS2L]
  have hs3_reg (r : Reg) (hr10 : r ≠ 10#5) (hr11 : r ≠ 11#5) : s3.reg r = sL.reg r := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 11#5 _).reg r = _
    rw [cpuPut_reg_ne hr11, cpuAdvance_reg, hs2_reg r hr10]
  have hs3_10 : s3.reg 10#5 = addr (validatorAddr m a idx) := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 2) 11#5 _).reg 10#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs2_10]
  have hs3_mem : s3.mem = sL.mem := by rw [hs3_eq]; exact hs2_mem
  -- +8 (2B): c.mv a2, sp
  obtain ⟨m4, hsL3, hb4, hv4'⟩ := step_c_mv m3 s3 e.base (loopOff a.preset + 8) (by omega)
    (by omega) (presetText_le_fetchText a.preset) (by omega) 0x860a#16
    (by rw [hLb.1 8 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
    (by decide) 12#5 2#5 (dec_mv_a2_sp m3 hb3.bare) hb3 hv3 (hs3_mem ▸ hPlL) hImg hs3_pc
  obtain ⟨s4, hs4_eq⟩ := cpuStep_opaque s3 (iCmv 12#5 2#5)
  have hv4 : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hv4'
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 10) := by
    rw [hs4_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_12 : s4.reg 12#5 = sp1 := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 12#5 (s3.reg 2#5)).reg 12#5 = _
    rw [cpuPut_reg_eq (by decide), hs3_reg 2#5 (by decide) (by decide), hSpL]
  have hs4_reg (r : Reg) (hr10 : r ≠ 10#5) (hr11 : r ≠ 11#5) (hr12 : r ≠ 12#5) : s4.reg r = sL.reg r := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 12#5 _).reg r = _
    rw [cpuPut_reg_ne hr12, cpuAdvance_reg, hs3_reg r hr10 hr11]
  have hs4_10 : s4.reg 10#5 = addr (validatorAddr m a idx) := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 12#5 _).reg 10#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs3_10]
  have hs4_11 : s4.reg 11#5 = addr a.epoch := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 2) 12#5 _).reg 11#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs3_11]
  have hs4_mem : s4.mem = sL.mem := by rw [hs4_eq]; exact hs3_mem
  -- +10 (4B, relocOff + 0): auipc ra, hi20
  have hRelocEq : loopOff a.preset + 10 = relocOff a.preset := rfl
  obtain ⟨m5, hsL4, hb5, hv5'⟩ := step_auipc_ra m4 s4 e.base (relocOff a.preset) (by omega)
    (presetText_le_fetchText a.preset) (by omega) hi20 (linkedByte_auipc a.preset hi20 lo12) hb4 hv4
    (hs4_mem ▸ hPlL) hImg (hRelocEq ▸ hs4_pc)
  obtain ⟨s5, hs5_eq⟩ := cpuStep_opaque s4 (iAuipcRa hi20)
  have hv5 : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hv5'
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (relocOff a.preset + 4) := by
    rw [hs5_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hRelocEq ▸ hs4_pc,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_1 : s5.reg 1#5 = e.base + BitVec.ofNat 64 (relocOff a.preset) + (hi20 +++ 0#12).signExtend 64 := by
    rw [hs5_eq]; change (cpuPut (cpuAdvance s4 4) 1#5 (s4.pc + (hi20 +++ 0#12).signExtend 64)).reg 1#5 = _
    rw [cpuPut_reg_eq (by decide), hs4_pc]; rfl
  have hs5_reg (r : Reg) (hr1 : r ≠ 1#5) (hr10 : r ≠ 10#5) (hr11 : r ≠ 11#5) (hr12 : r ≠ 12#5) :
      s5.reg r = sL.reg r := by
    rw [hs5_eq]; change (cpuPut (cpuAdvance s4 4) 1#5 _).reg r = _
    rw [cpuPut_reg_ne hr1, cpuAdvance_reg, hs4_reg r hr10 hr11 hr12]
  have hs5_10 : s5.reg 10#5 = addr (validatorAddr m a idx) := by
    rw [hs5_eq]; change (cpuPut (cpuAdvance s4 4) 1#5 _).reg 10#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs4_10]
  have hs5_11 : s5.reg 11#5 = addr a.epoch := by
    rw [hs5_eq]; change (cpuPut (cpuAdvance s4 4) 1#5 _).reg 11#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs4_11]
  have hs5_12 : s5.reg 12#5 = sp1 := by
    rw [hs5_eq]; change (cpuPut (cpuAdvance s4 4) 1#5 _).reg 12#5 = _
    rw [cpuPut_reg_ne (by decide), cpuAdvance_reg, hs4_12]
  have hs5_mem : s5.mem = sL.mem := by rw [hs5_eq]; exact hs4_mem
  -- +14 (4B, relocOff + 4): jalr ra, lo12(ra)
  have hTgtEq : s5.reg 1#5 + lo12.signExtend 64 = calleeBase := by rw [hs5_1]; exact hTgtCalc
  have hTgtMod : (s5.reg 1#5 + lo12.signExtend 64).toNat % 2 = 0 := by rw [hTgtEq]; omega
  obtain ⟨m6, hsL5, hb6, hv6'⟩ := step_jalr_call m5 s5 e.base (relocOff a.preset + 4) (by omega)
    (presetText_le_fetchText a.preset) (by omega) lo12 (linkedByte_jalr a.preset hi20 lo12) hb5 hv5
    (hs5_mem ▸ hPlL) hImg hs5_pc hTgtMod
  obtain ⟨s6, hs6_eq⟩ := cpuStep_opaque s5 (iJalrCall lo12)
  have hv6 : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hv6'
  have hs6_pc : s6.pc = calleeBase := by
    rw [hs6_eq]
    change (s5.reg 1#5 + lo12.signExtend 64) &&& ~~~(1 : Addr) = calleeBase
    rw [hTgtEq, mask1_eq_of_even _ (by omega : calleeBase.toNat % 2 = 0)]
  have hs6_1 : s6.reg 1#5 = e.base + BitVec.ofNat 64 (loopOff a.preset + 18) := by
    rw [hs6_eq]
    change (cpuPut { s5 with pc := (s5.reg 1#5 + lo12.signExtend 64) &&& ~~~(1 : Addr) } 1#5
      (cpuAdvance s5 4).pc).reg 1#5 = _
    rw [cpuPut_reg_eq (by decide)]
    simp only [cpuAdvance, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hs6_reg (r : Reg) (hr1 : r ≠ 1#5) (hr10 : r ≠ 10#5) (hr11 : r ≠ 11#5) (hr12 : r ≠ 12#5) :
      s6.reg r = sL.reg r := by
    rw [hs6_eq]
    change (cpuPut { s5 with pc := _ } 1#5 _).reg r = _
    rw [cpuPut_reg_ne hr1]; exact hs5_reg r hr1 hr10 hr11 hr12
  have hs6_10 : s6.reg 10#5 = addr (validatorAddr m a idx) := by
    rw [hs6_eq]; change (cpuPut { s5 with pc := _ } 1#5 _).reg 10#5 = _
    rw [cpuPut_reg_ne (by decide)]; exact hs5_10
  have hs6_11 : s6.reg 11#5 = addr a.epoch := by
    rw [hs6_eq]; change (cpuPut { s5 with pc := _ } 1#5 _).reg 11#5 = _
    rw [cpuPut_reg_ne (by decide)]; exact hs5_11
  have hs6_12 : s6.reg 12#5 = sp1 := by
    rw [hs6_eq]; change (cpuPut { s5 with pc := _ } 1#5 _).reg 12#5 = _
    rw [cpuPut_reg_ne (by decide)]; exact hs5_12
  have hs6_2 : s6.reg 2#5 = sp1 := (hs6_reg 2#5 (by decide) (by decide) (by decide) (by decide)).trans hSpL
  have hs6_mem : s6.mem = sL.mem := by rw [hs6_eq]; exact hs5_mem
  have hRaEven6 : (s6.reg 1#5).toNat % 2 = 0 := by
    rw [hs6_1]
    have hno := hPlL.1.noWrap
    have hbLt := e.base.isLt
    have hlt : loopOff a.preset + 18 ≤ fetchTextBytes a.preset := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : loopOff a.preset + 18 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + (loopOff a.preset + 18) < 2 ^ 64)]
    have h18 : (loopOff a.preset + 18) % 2 = 0 := by cases a.preset <;> dsimp [loopOff, pre2Off] <;> decide
    have hb4 : e.base.toNat % 4 = 0 := hPlL.2.1
    omega
  -- Compose with `Lantern.RISCV64.lantern_is_active_validator.equal` + `callee_dwalk_exec`
  let allowR : Addr → Nat → Bool := fun p n =>
    if n = 1 then
      decide (e.canRead p 1 = true ∧
        (Within calleeBase.toNat calleeTextBytes p ∨ Within (validatorAddr m a idx) 128 p ∨
          Within a.epoch 8 p ∨ Within sp1.toNat 8 p))
    else false
  let allowW : Addr → Nat → Bool := fun p n =>
    if n = 1 then
      decide (e.canRead p 1 = true ∧ e.canWrite p 1 = true ∧ Within sp1.toNat 8 p)
    else false
  have hAllowR : ∀ p, allowR p 1 = true → e.canRead p 1 = true := fun p hp => by
    simp only [allowR, ↓reduceIte, decide_eq_true_eq] at hp; exact hp.1
  have hValPerm : ∀ p, Within (validatorAddr m a idx) 128 p → allowR p 1 = true := fun p hp => by
    have hcr := hAdm.readPerm p (Or.inr (Or.inl (within_validator_of_lt hIdxLt hp)))
    simp [allowR, hcr, hp]
  have hEpPerm : ∀ p, Within a.epoch 8 p → allowR p 1 = true := fun p hp => by
    have hcr := hAdm.readPerm p (Or.inr (Or.inr (Or.inl hp)))
    simp [allowR, hcr, hp]
  have hOutPerm : ∀ p, Within sp1.toNat 8 p → allowR p 1 = true := fun p hp => by
    have hs : stack e p := by unfold stack; rw [hb112, hsp2]; unfold Within at hp; omega
    simp [allowR, (hAdm.stackPerm p hs).1, hp]
  have hOutApartC : ∀ p, Within sp1.toNat 8 p → ¬Within calleeBase.toNat calleeTextBytes p := fun p hp hc => by
    have hs : stack e p := by unfold stack; rw [hb112, hsp2]; unfold Within at hp; omega
    exact (hCProps p hc).2.1 hs
  let aCallee : Lantern.Reference.IsActiveValidator.Args := ⟨validatorAddr m a idx, a.epoch, sp1.toNat⟩
  let eCallee : Env :=
    { sail := m6
      cpu := s6
      base := calleeBase
      textBytes := calleeTextBytes
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := _root_.Lantern.RISCV64.lantern_is_active_validator.StateAgrees allowR m6 s6
      board := _root_.Lantern.RISCV64.lantern_is_active_validator.SailPort.ScalarBoard m6
      placed := RAMWindow calleeBase 24 ∧ calleeBase.toNat % 4 = 0 ∧
        ∀ i < 24, s6.mem (calleeBase + BitVec.ofNat 64 i) =
          _root_.Lantern.RISCV64.lantern_is_active_validator.imageBytes[i]!.toBitVec
      imageRead := ∀ p, Within calleeBase.toNat 24 p → allowR p 1 = true
      canRead := allowR
      canWrite := allowW
      execRun := _root_.Lantern.RISCV64.lantern_is_active_validator.SailWalk allowR }
  have hEntC : Lantern.Reference.IsActiveValidator.entry s6.mem aCallee := by
    refine ⟨hValAl, hValFit, hEpAl, hEpFit, hSpAl, hSpFit, ?_, ?_⟩
    · refine Or.imp (fun h => by omega) (fun h => by omega) ?_
      by_cases h1 : sp1.toNat + 8 ≤ validatorAddr m a idx
      · exact Or.inl h1
      · by_cases h2 : validatorAddr m a idx + 128 ≤ sp1.toNat
        · exact Or.inr h2
        · exfalso
          by_cases hle : sp1.toNat ≤ validatorAddr m a idx
          · have hs : stack e (addr (validatorAddr m a idx)) := by
              unfold stack; rw [hb112, hsp2]; unfold addr
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hValFit; omega)]; omega
            have hrd : spec.readable m a (addr (validatorAddr m a idx)) :=
              Or.inr (Or.inl (within_validator_of_lt hIdxLt (by
                unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hValFit; omega)]; omega)))
            exact (hAdm.stackApart _ hs).2.1 hrd
          · have hs : stack e sp1 := by unfold stack; rw [hb112, hsp2]; omega
            have hrd : spec.readable m a sp1 :=
              Or.inr (Or.inl (within_validator_of_lt hIdxLt (by unfold Within; omega)))
            exact (hAdm.stackApart _ hs).2.1 hrd
    · refine Or.imp (fun h => by omega) (fun h => by omega) ?_
      by_cases h1 : sp1.toNat + 8 ≤ a.epoch
      · exact Or.inl h1
      · by_cases h2 : a.epoch + 8 ≤ sp1.toNat
        · exact Or.inr h2
        · exfalso
          by_cases hle : sp1.toNat ≤ a.epoch
          · have hs : stack e (addr a.epoch) := by
              unfold stack; rw [hb112, hsp2]; unfold addr
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hEpFit; omega)]; omega
            have hrd : spec.readable m a (addr a.epoch) :=
              Or.inr (Or.inr (Or.inl (by
                unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hEpFit; omega)]; omega)))
            exact (hAdm.stackApart _ hs).2.1 hrd
          · have hs : stack e sp1 := by unfold stack; rw [hb112, hsp2]; omega
            have hrd : spec.readable m a sp1 := Or.inr (Or.inr (Or.inl (by unfold Within; omega)))
            exact (hAdm.stackApart _ hs).2.1 hrd
  have hFixC : _root_.Lantern.RISCV64.lantern_is_active_validator.fixEnv eCallee :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => hCR q (hAllowR q hq), rfl⟩
  have hArgFitC : ∀ x ∈ Lantern.Reference.IsActiveValidator.argsList aCallee, x < 2 ^ 64 := fun x hx => by
    simp only [Lantern.Reference.IsActiveValidator.argsList, aCallee, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · unfold Fits at hValFit; omega
    · unfold Fits at hEpFit; omega
    · unfold Fits at hSpFit; omega
  have hAdmC : _root_.Lantern.RISCV64.lantern_is_active_validator.machine.admissible eCallee s6.mem aCallee := by
    refine ⟨hFixC,
      { board := scalarBoard_to_callee hb6
        view := stateAgrees_to_callee hAllowR hv6
        placed := ⟨hCWin, hC4, fun i hi => by
          rw [hs6_mem, hCPlL.2.2 i hi]
          apply BitVec.eq_of_toNat_eq
          change (BitVec.ofNat 8 (_root_.Lantern.RISCV64.lantern_is_active_validator.imageBytes[i]!.toNat)).toNat = _
          simp⟩
        imageRead := fun q hq => by
          change Within calleeBase.toNat calleeTextBytes q at hq
          have hRead := (hCProps q hq).1
          simp [allowR, hRead, hq]
        memory := fun _ => rfl
        pc := by
          change s6.pc = calleeBase + BitVec.ofNat 64 0
          rw [BitVec.add_zero, hs6_pc]
        argCount := by simp [Lantern.Reference.IsActiveValidator.argsList, aCallee]
        argRegs := fun i hi => by
          match i with
          | 0 => exact hs6_10
          | 1 => exact hs6_11
          | 2 => change s6.reg 12#5 = addr sp1.toNat; rw [hs6_12]; simp [addr, Lantern.Reference.addr, BitVec.ofNat_toNat]
          | n + 3 => exfalso; simp [Lantern.Reference.IsActiveValidator.argsList] at hi; omega
        argFit := hArgFitC
        spAligned := by
          dsimp only [eCallee]; rw [show s6.reg 2 = s6.reg 2#5 from rfl, hs6_2, hsp1_nat]
          have := hAdm.spAligned; rw [hsp2] at this; omega
        stackBound := rfl
        stackRAM := by
          dsimp only [eCallee]; rw [show s6.reg 2 = s6.reg 2#5 from rfl, hs6_2, hsp1_nat]
          have hram := hAdm.stackRAM
          change 0x80000000 + 112 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000 at hram
          rw [hsp2] at hram
          change 0x80000000 ≤ (e.cpu.reg 2#5).toNat - 112 ∧ (e.cpu.reg 2#5).toNat - 112 ≤ 0x100000000
          omega
        raEven := hRaEven6
        stackApart := fun p hp => by
          exfalso; dsimp only [eCallee, stack] at hp
          rw [show s6.reg 2 = s6.reg 2#5 from rfl, hs6_2] at hp; omega
        dataApart := fun p hp hw => hOutApartC p hp hw
        stackPerm := fun p hp => by
          exfalso; dsimp only [eCallee, stack] at hp
          rw [show s6.reg 2 = s6.reg 2#5 from rfl, hs6_2] at hp; omega
        readPerm := fun p hp => by rcases hp with hp | hp; exact hValPerm p hp; exact hEpPerm p hp
        writePerm := fun p hp => by
          change Within sp1.toNat 8 p at hp
          have hs : stack e p := by unfold stack; rw [hb112, hsp2]; unfold Within at hp; omega
          have hpm := hAdm.stackPerm p hs
          refine ⟨hOutPerm p hp, ?_⟩
          change allowW p 1 = true
          simp [allowW, hpm.1, hpm.2, hp] }⟩
  have hAllCalleeRuns :=
    (_root_.Lantern.RISCV64.lantern_is_active_validator.equal eCallee s6.mem aCallee hEntC hAdmC).2
  obtain ⟨mCalEnd, sCalEnd, evsC, hbCalEnd, hvCalEnd, hsCalEnd_pc, _hsCalEnd_10, hsCalEnd_pr, hsCalEnd_mem,
      hSpC, hTgtC, hLenC, hdbFC, hdbTC, hCalWalk, hWalkC⟩ :=
    callee_dwalk_exec e m a calleeBase (s6.reg 1#5) allowR m6 s6 sp1 idx hIdxLt hEnt hCR hAllowR hCWin hCCan
      hRaEven6 hSpFit hSpAl hValPerm hEpPerm hOutPerm hSpStk hOutApartC
      (fun p hp => hs6_mem ▸ hValAgree p hp) (fun p hp => hs6_mem ▸ hEpAgree p hp)
      hb6 hv6 (hs6_mem ▸ hCPlL) hs6_pc rfl hs6_2 hs6_10 hs6_11 hs6_12
  obtain ⟨hCalleeSpec, hCalleeReturned⟩ :=
    hAllCalleeRuns ⟨mCalEnd, sCalEnd⟩ (project eCallee sCalEnd evsC) ⟨evsC, hCalWalk, rfl⟩
  let actBit : BitVec 64 := if active then 1#64 else 0#64
  have hCalPc : sCalEnd.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 18) :=
    hCalleeReturned.1.trans hs6_1
  have hCalMem : sCalEnd.mem = store64Mem sL.mem sp1 actBit := by rw [hsCalEnd_mem, hs6_mem]
  have hCalPl : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base sCalEnd.mem := by
    rw [hCalMem, show sp1 = sp1 + BitVec.ofNat 64 0 by simp]
    exact codePlaced_store64Mem_nonstack e m a hi20 lo12 sL.mem hAdm hFix.1 hPlL sp1 rfl
      hb112 hlo hhi 0 (by omega) actBit
  have hCalSaved : SavedRegs sCalEnd.mem sp1 e.cpu := by
    rw [hCalMem]; exact savedRegs_pres_write_sp1 hSaved hsp1_hi actBit
  have hCalSize : HoldsU64 sCalEnd.mem a.out (listSize m a.out) := by
    rw [hCalMem]
    refine ⟨hSize.1, ?_⟩
    rw [u64At_eq_of_mem_agree sL.mem (store64Mem sL.mem sp1 actBit) a.out
      (by unfold Fits at hOutFitFull ⊢; omega) (fun p hp => by
        apply store64Mem_outside_addr sL.mem sp1 actBit hSpFit p
        intro hw
        have hs : stack e p := by unfold stack; rw [hb112, hsp2]; unfold Within at hw; omega
        have hwr : spec.writable m a p := by
          change Within a.out (listSize m a.out) p; unfold Within at hp ⊢; unfold Fits at hOutFitFull; omega
        exact (hAdm.stackApart p hs).2.2 hwr), hSize.2]
  have hCalOff : listOffset sCalEnd.mem a.out = 24 := by
    rw [hCalMem, ← hOff]; unfold listOffset
    apply u64At_eq_of_mem_agree
    · unfold Fits at hOutFitFull ⊢; omega
    · intro p hp
      exact store64Mem_outside_addr sL.mem sp1 actBit hSpFit p (fun hw => by
        have hs : stack e p := by unfold stack; rw [hb112, hsp2]; unfold Within at hw; omega
        have hwr : spec.writable m a p := by
          change Within a.out (listSize m a.out) p; unfold Within at hp ⊢; unfold Fits at hOutFitFull; omega
        exact (hAdm.stackApart p hs).2.2 hwr)
  have hCalEntries : ∀ i : Fin cnt,
      HoldsU64 sCalEnd.mem (a.out + 24 + 8 * i.val)
        ((collectActive a.preset m a.state a.epoch 0 idx).get ⟨i.val, hCntEq ▸ i.isLt⟩) := fun i => by
    rw [hCalMem]
    have hfi : Fits (a.out + 24 + 8 * i.val) 8 := by unfold Fits at hOutFitFull ⊢; omega
    refine ⟨(hEntries i).1, ?_⟩
    rw [u64At_eq_of_mem_agree sL.mem (store64Mem sL.mem sp1 actBit) (a.out + 24 + 8 * i.val) hfi
      (fun p hp => by
        apply store64Mem_outside_addr sL.mem sp1 actBit hSpFit p
        intro hw
        have hs : stack e p := by unfold stack; rw [hb112, hsp2]; unfold Within at hw; omega
        have hwr : spec.writable m a p := by
          change Within a.out (listSize m a.out) p; unfold Within at hp ⊢; omega
        exact (hAdm.stackApart p hs).2.2 hwr), (hEntries i).2]
  have hCalOutMem : ∀ p, ¬stack e p → ¬writtenOutput a cnt p → sCalEnd.mem p = e.cpu.mem p := fun p hns hnw => by
    rw [hCalMem, store64Mem_outside_addr sL.mem sp1 actBit hSpFit p (fun hw =>
      hns (by unfold stack; rw [hb112, hsp2]; unfold Within at hw; omega))]
    exact hOutMem p hns hnw
  have hCalSp : sCalEnd.reg 2#5 = sp1 := (hCalleeReturned.2 2 (by decide)).trans hs6_2
  -- +18 (2B): c.ldsp t0, 0(sp)
  have h0SpEq : sCalEnd.reg 2#5 + (zero_extend (m := 12) (0#6 +++ 0b000#3)).signExtend 64 = sp1 := by
    rw [hCalSp, show (zero_extend (m := 12) (0#6 +++ 0b000#3)).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  obtain ⟨m7, hsL6, hb7, hv7'⟩ := step_c_ldsp mCalEnd sCalEnd e.base (loopOff a.preset + 18) (by omega)
    (by omega) (presetText_le_fetchText a.preset) (by omega) 0x6282#16
    (by rw [hLb.1 18 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
    (by decide) 0#6 5#5 (dec_ldsp_0 mCalEnd hbCalEnd.bare) hbCalEnd hvCalEnd hCalPl hImg hCalPc
    (h0SpEq ▸ hSpWin) (by rw [h0SpEq]; exact hSpAl) (h0SpEq ▸ hSpSpan)
  obtain ⟨s7, hs7_eq⟩ := cpuStep_opaque sCalEnd (iCldsp 0#6 5#5)
  have hv7 : StateAgrees e.canRead m7 s7 := hs7_eq ▸ hv7'
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 20) := by
    rw [hs7_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hCalPc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_t0 : s7.reg 5#5 = actBit := by
    rw [hs7_eq]; change (cpuPut (cpuAdvance sCalEnd 2) 5#5 (read64Mem sCalEnd.mem (sCalEnd.reg 2#5 + _))).reg 5#5 = _
    rw [cpuPut_reg_eq (by decide), h0SpEq]
    have hActRead := hCalleeSpec.result.2.2
    change u64At sCalEnd.mem sp1.toNat =
      (if Lantern.Reference.IsActiveValidator.activeBool s6.mem aCallee then 1 else 0) at hActRead
    have hRead := read64Mem_eq_ofNat_u64At sCalEnd.mem hSpFit
    change read64Mem sCalEnd.mem (BitVec.ofNat 64 sp1.toNat) = _ at hRead
    have hAddress : BitVec.ofNat 64 sp1.toNat = sp1 := by simp
    rw [hAddress] at hRead
    rw [hRead, hActRead]
    have hSameBit : Lantern.Reference.IsActiveValidator.activeBool s6.mem aCallee = active := by
      have hv (off : Nat) (hoff : off + 8 ≤ 128) :
          u64At s6.mem (validatorAddr m a idx + off) = u64At m (validatorAddr m a idx + off) := by
        have hf : Fits (validatorAddr m a idx + off) 8 := by unfold Fits at hValFit ⊢; omega
        apply u64At_eq_of_mem_agree
        · exact hf
        · intro p hp
          rw [hs6_mem]
          exact hValAgree p (by unfold Within at hp ⊢; omega)
      have he : u64At s6.mem a.epoch = u64At m a.epoch :=
        u64At_eq_of_mem_agree m s6.mem a.epoch hEpFit (fun p hp => by rw [hs6_mem]; exact hEpAgree p hp)
      rw [Lantern.Reference.IsActiveValidator.activeBool_eq]
      unfold active isValidatorActive
      rw [Lantern.Reference.IsActiveValidator.activeBool_eq]
      change decide (u64At s6.mem (validatorAddr m a idx + 104) ≤ u64At s6.mem a.epoch ∧
        u64At s6.mem a.epoch < u64At s6.mem (validatorAddr m a idx + 112)) = _
      rw [he, hv 104 (by decide), hv 112 (by decide)]
      rfl
    rw [hSameBit]
    change BitVec.ofNat 64 (if active = true then 1 else 0) = if active = true then 1#64 else 0#64
    by_cases ha : active = true <;> simp [ha]
  have hs7_reg (r : Reg) (hr5 : r ≠ 5#5) : s7.reg r = sCalEnd.reg r := by
    rw [hs7_eq]; change (cpuPut (cpuAdvance sCalEnd 2) 5#5 _).reg r = _
    rw [cpuPut_reg_ne hr5, cpuAdvance_reg]
  have hs7_mem : s7.mem = sCalEnd.mem := by rw [hs7_eq]; rfl
  have hLdspAcc : dataAccessesAt sCalEnd (iCldsp 0#6 5#5) =
      [{ write := false, address := sp1, bytes := 8 }] := by
    change [DataAccess.mk false (sCalEnd.reg 2#5 + 0#64) 8] = _
    rw [BitVec.add_zero, hCalSp]
  -- +20 (4B): beqz t0, +10
  obtain ⟨m8, hsL7, hb8, hv8'⟩ := step_beqz m7 s7 e.base (loopOff a.preset + 20) (by omega)
    (presetText_le_fetchText a.preset) (by omega) 0x00028563#32 (linkedByte_beqz_inact a.preset hi20 lo12) (by decide)
    10#13 5#5 (by decide) (dec_beqz_10_t0 m7 hb7.bare) hb7 hv7 (hs7_mem ▸ hCalPl) hImg hs7_pc
  obtain ⟨s8, hs8_eq⟩ := cpuStep_opaque s7 (iBeqz 10#13 5#5)
  have hv8 : StateAgrees e.canRead m8 s8 := hs8_eq ▸ hv8'
  have hs8_mem : s8.mem = sCalEnd.mem := by
    rw [hs8_eq]; dsimp only [cpuStep, iBeqz]; split <;> exact hs7_mem
  have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by
    rw [hs8_eq]; dsimp only [cpuStep, iBeqz]; split <;> rfl
  have hPresS8 : ∀ r ∈ [2, 3, 4, 8, 18, 19, 20, 21, 22, 23, 27],
      s8.reg (BitVec.ofNat 5 r) = sL.reg (BitVec.ofNat 5 r) := fun r hr => by
    have hmem : r ∈ lp64dPreservedRegs ∧
        BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧
        BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    have h1 := (hs8_reg (BitVec.ofNat 5 r)).trans ((hs7_reg _ hmem.2.1).trans (hsCalEnd_pr r hmem.1))
    have h2 : s6.reg (BitVec.ofNat 5 r) = sL.reg (BitVec.ofNat 5 r) :=
      hs6_reg _ hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2.1 hmem.2.2.2.2.2
    exact h1.trans h2
  have hS2_8 : s8.reg 18#5 = addr a.epoch := (hPresS8 18 (by decide)).trans hS2L
  have hS3_8 : s8.reg 19#5 = addr a.out := (hPresS8 19 (by decide)).trans hS3L
  have hS4_8 : s8.reg 20#5 = addr (validatorAddr m a idx) := (hPresS8 20 (by decide)).trans hS4L
  have hS5_8 : s8.reg 21#5 = BitVec.ofNat 64 (rem + 1) := (hPresS8 21 (by decide)).trans hS5L
  have hS6_8 : s8.reg 22#5 = BitVec.ofNat 64 idx := (hPresS8 22 (by decide)).trans hS6L
  have hS7_8 : s8.reg 23#5 = addr (a.out + 24 + 8 * cnt) := (hPresS8 23 (by decide)).trans hS7L
  have hSp_8 : s8.reg 2#5 = sp1 := (hPresS8 2 (by decide)).trans hSpL
  have hCalls5 : calls e [mkEvent sL (iBeqz 40#13 21#5), mkEvent s1 (iCmv 10#5 20#5),
      mkEvent s2 (iCmv 11#5 18#5), mkEvent s3 (iCmv 12#5 2#5),
      mkEvent s4 (iAuipcRa hi20), mkEvent s5 (iJalrCall lo12)] = ["lantern_is_active_validator"] := by
    have htm : (s5.reg 1#5 + lo12.signExtend 64) &&& ~~~(1 : Addr) = calleeBase := by
      rw [hTgtEq, mask1_eq_of_even _ (by omega : calleeBase.toNat % 2 = 0)]
    change [e.calleeName ((s5.reg 1#5 + lo12.signExtend 64) &&& ~~~(1 : Addr))] = _
    rw [htm, hCName]
  by_cases hAct : active
  · -- Active: beqz t0 not taken -> sd s6, 0(s7) -> c.addi s7, 8 -> tail
    have hActBit1 : actBit = 1#64 := by simp [actBit, hAct]
    have ht0Ne : ¬(s7.reg 5#5 = s7.reg 0#5) := by
      rw [hs7_t0, hActBit1, show s7.reg 0#5 = 0#64 from rfl]; decide
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 24) := by
      rw [hs8_eq]; dsimp only [cpuStep, iBeqz]
      simp only [ht0Ne, ↓reduceIte]
      simp [cpuAdvance_pc, instBytes, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hSlotEq : s8.reg 23#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.out + 24 + 8 * cnt) := by
      rw [hS7_8, show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
    -- +24 (4B): sd s6, 0(s7)
    obtain ⟨m9, hsL8, hb9, hv9'⟩ := step_store_base m8 s8 e.base (loopOff a.preset + 24) (by omega)
      (presetText_le_fetchText a.preset) (by omega) 0x016bb023#32
      (by rw [hLb.2 24 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
      (by decide) 0#12 22#5 23#5 (dec_sd_s6_0_s7 m8 hb8.bare) hb8 hv8 (hs8_mem ▸ hCalPl) hImg hs8_pc
      (hSlotEq ▸ hSlotWin) (by rw [hSlotEq, addr_toNat_eq_of_fits (by decide) hSlotFit]; exact hSlotAl)
    obtain ⟨s9, hs9_eq⟩ := cpuStep_opaque s8 (iSd 0#12 22#5 23#5)
    have hv9 : StateAgrees e.canRead m9 s9 := hs9_eq ▸ hv9'
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 28) := by
      rw [hs9_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs9_mem : s9.mem = store64Mem sCalEnd.mem (addr (a.out + 24 + 8 * cnt)) (BitVec.ofNat 64 idx) := by
      rw [hs9_eq]; change store64Mem s8.mem (s8.reg 23#5 + (0#12 : BitVec 12).signExtend 64) (s8.reg 22#5) = _
      rw [hs8_mem, hSlotEq, hS6_8]
    have hs9_reg (r : Reg) : s9.reg r = s8.reg r := by rw [hs9_eq]; rfl
    have hPl9 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
        (linkedByte a.preset hi20 lo12) e.base s9.mem := by
      rw [hs9_mem]
      exact codePlaced_store64Mem_writable e m a hi20 lo12 sCalEnd.mem hAdm hFix.1 (hs8_mem ▸ hCalPl)
        hSlotFit (fun p hp => by
          show Within a.out (listSize m a.out) p; unfold Fits at hOutFitFull; unfold Within at hp ⊢; omega)
        (BitVec.ofNat 64 idx)
    -- +28 (2B): c.addi s7, 8
    obtain ⟨m10, hsL9, hb10, hv10'⟩ := step_c_addi m9 s9 e.base (loopOff a.preset + 28) (by omega)
      (by omega) (presetText_le_fetchText a.preset) (by omega) 0x0ba1#16
      (by rw [hLb.1 28 (by omega) (by decide) (by omega) (by omega) (by omega)]; decide)
      (by decide) 8#6 23#5 (dec_caddi_s7_8 m9 hb9.bare) hb9 hv9 hPl9 hImg hs9_pc
    obtain ⟨s10, hs10_eq⟩ := cpuStep_opaque s9 (iCaddi 8#6 23#5)
    have hv10 : StateAgrees e.canRead m10 s10 := hs10_eq ▸ hv10'
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 30) := by
      rw [hs10_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs10_s7 : s10.reg 23#5 = addr (a.out + 24 + 8 * (cnt + 1)) := by
      rw [hs10_eq]; change (cpuPut (cpuAdvance s9 2) 23#5 (s9.reg 23#5 + (8#6 : BitVec 6).signExtend 64)).reg 23#5 = _
      rw [cpuPut_reg_eq (by decide), hs9_reg 23#5, hS7_8, show (8#6 : BitVec 6).signExtend 64 = 8#64 by decide]
      dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hs10_reg (r : Reg) (hr23 : r ≠ 23#5) : s10.reg r = s8.reg r := by
      rw [hs10_eq]; change (cpuPut (cpuAdvance s9 2) 23#5 _).reg r = _
      rw [cpuPut_reg_ne hr23, cpuAdvance_reg, hs9_reg r]
    have hs10_mem : s10.mem = s9.mem := by rw [hs10_eq]; rfl
    obtain ⟨mN, sN, evsT, hbN, hvN, hsN_pc, hsN_s4, hsN_s5, hsN_s6, hsN_reg, hsN_mem, hLenT,
        hSpT, hTgtT, hdbFT, hdbTT, hWalkT⟩ :=
      eval_loop_tail e m a hi20 lo12 hFix hAdm idx rem m10 s10 hb10 hv10 hs10_pc
        ((hs10_reg 2#5 (by decide)).trans hSp_8) ((hs10_reg 20#5 (by decide)).trans hS4_8)
        ((hs10_reg 21#5 (by decide)).trans hS5_8) ((hs10_reg 22#5 (by decide)).trans hS6_8) (hs10_mem ▸ hPl9)
    have hsN_mem' : sN.mem = store64Mem sCalEnd.mem (addr (a.out + 24 + 8 * cnt)) (BitVec.ofNat 64 idx) :=
      hsN_mem.trans (hs10_mem.trans hs9_mem)
    have hCnt'Eq : cnt' = cnt + 1 := by simp [cnt', hAct]
    let evsPre := [mkEvent sL (iBeqz 40#13 21#5), mkEvent s1 (iCmv 10#5 20#5),
      mkEvent s2 (iCmv 11#5 18#5), mkEvent s3 (iCmv 12#5 2#5),
      mkEvent s4 (iAuipcRa hi20), mkEvent s5 (iJalrCall lo12)]
    let evsMid := [mkEvent sCalEnd (iCldsp 0#6 5#5), mkEvent s7 (iBeqz 10#13 5#5),
      mkEvent s8 (iSd 0#12 22#5 23#5), mkEvent s9 (iCaddi 8#6 23#5)]
    let evsIter := evsPre ++ evsC ++ evsMid ++ evsT
    have hSdAcc : dataAccessesAt s8 (iSd 0#12 22#5 23#5) =
        [{ write := true, address := addr (a.out + 24 + 8 * cnt), bytes := 8 }] := by
      simp [dataAccessesAt, iSd, hS7_8]
    have hdbFI : dataBytes e false evsIter = (iterReads m a idx).filter (pubFilter e) := by
      dsimp only [evsIter, evsPre, evsMid]
      simp only [dataBytes_append, hdbFC, hdbFT, List.append_nil]
      have h1 : dataBytes e false [mkEvent sL (iBeqz 40#13 21#5), mkEvent s1 (iCmv 10#5 20#5),
          mkEvent s2 (iCmv 11#5 18#5), mkEvent s3 (iCmv 12#5 2#5),
          mkEvent s4 (iAuipcRa hi20), mkEvent s5 (iJalrCall lo12)] = [] :=
        dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt sL _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s1 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s2 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s3 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s4 _ = [] by rfl))
          (dataBytes_single_empty (show dataAccessesAt s5 _ = [] by rfl))))))
      have h2 : dataBytes e false [mkEvent sCalEnd (iCldsp 0#6 5#5), mkEvent s7 (iBeqz 10#13 5#5),
          mkEvent s8 (iSd 0#12 22#5 23#5), mkEvent s9 (iCaddi 8#6 23#5)] = [] :=
        dataBytes_cons_nil (dataBytes_single_stack hLdspAcc hSpStk)
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s7 _ = [] by rfl))
          (dataBytes_cons_nil (by rw [dataBytes_single_addr8 hSdAcc]; rfl)
          (dataBytes_single_empty (show dataAccessesAt s9 _ = [] by rfl))))
      rw [h1, h2]; simp [iterReads, List.append_assoc]
    have hdbTI : dataBytes e true evsIter =
        (if active then (addr8 (a.out + 24 + 8 * cnt)).filter (pubFilter e) else []) := by
      dsimp only [evsIter, evsPre, evsMid]
      simp only [dataBytes_append, hdbTC, hdbTT, List.append_nil]
      have h1 : dataBytes e true [mkEvent sL (iBeqz 40#13 21#5), mkEvent s1 (iCmv 10#5 20#5),
          mkEvent s2 (iCmv 11#5 18#5), mkEvent s3 (iCmv 12#5 2#5),
          mkEvent s4 (iAuipcRa hi20), mkEvent s5 (iJalrCall lo12)] = [] :=
        dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt sL _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s1 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s2 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s3 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s4 _ = [] by rfl))
          (dataBytes_single_empty (show dataAccessesAt s5 _ = [] by rfl))))))
      have h2 : dataBytes e true [mkEvent sCalEnd (iCldsp 0#6 5#5), mkEvent s7 (iBeqz 10#13 5#5),
          mkEvent s8 (iSd 0#12 22#5 23#5), mkEvent s9 (iCaddi 8#6 23#5)] =
          (addr8 (a.out + 24 + 8 * cnt)).filter (pubFilter e) :=
        dataBytes_cons_drop (dataBytes_single_stack hLdspAcc hSpStk)
          (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s7 _ = [] by rfl))
          (dataBytes_cons_keep (by rw [dataBytes_single_addr8 hSdAcc]; rfl)
          (dataBytes_single_empty (show dataAccessesAt s9 _ = [] by rfl))))
      rw [h1, h2]; simp [hAct]
    refine ⟨mN, sN, evsIter, hbN, hvN, hsN_pc,
      (hsN_reg 2#5 (by decide) (by decide) (by decide)).trans ((hs10_reg 2#5 (by decide)).trans hSp_8),
      (hsN_reg 18#5 (by decide) (by decide) (by decide)).trans ((hs10_reg 18#5 (by decide)).trans hS2_8),
      (hsN_reg 19#5 (by decide) (by decide) (by decide)).trans ((hs10_reg 19#5 (by decide)).trans hS3_8),
      hsN_s4, hsN_s5, hsN_s6,
      by rw [hCnt'Eq]; exact (hsN_reg 23#5 (by decide) (by decide) (by decide)).trans hs10_s7,
      (hsN_reg 8#5 (by decide) (by decide) (by decide)).trans ((hs10_reg 8#5 (by decide)).trans
        ((hPresS8 8 (by decide)).trans hS8L)),
      (hsN_reg 27#5 (by decide) (by decide) (by decide)).trans ((hs10_reg 27#5 (by decide)).trans
        ((hPresS8 27 (by decide)).trans hS27L)),
      ⟨(hsN_reg 3#5 (by decide) (by decide) (by decide)).trans ((hs10_reg 3#5 (by decide)).trans
        ((hPresS8 3 (by decide)).trans hGpTpL.1)),
       (hsN_reg 4#5 (by decide) (by decide) (by decide)).trans ((hs10_reg 4#5 (by decide)).trans
        ((hPresS8 4 (by decide)).trans hGpTpL.2))⟩,
      by rw [hsN_mem']; exact savedRegs_pres_write_nat hCalSaved hsp1_hi hSlotFit _ hSlotApartStk,
      by
        rw [hsN_mem']
        refine ⟨hCalSize.1, ?_⟩
        rw [u64At_store64Mem_outside _ _ a.out _ hSlotFit (by unfold Fits at hOutFitFull ⊢; omega) (Or.inr (by omega)), hCalSize.2],
      by
        rw [hsN_mem']; unfold listOffset
        rw [u64At_store64Mem_outside _ _ (a.out + 8) _ hSlotFit (by unfold Fits at hOutFitFull ⊢; omega) (Or.inr (by omega))]
        exact hCalOff,
      ?_, ?_, by rw [hsN_mem]; exact hs10_mem ▸ hPl9, ?_, ?_, ?_, hdbFI, hdbTI, ?_⟩
    · intro i
      rw [hsN_mem']
      have hil : i.val < cnt + 1 := hCnt'Eq ▸ i.isLt
      have hActTrue : isValidatorActive a.preset m a.state a.epoch idx = true := hAct
      have hsucc : collectActive a.preset m a.state a.epoch 0 (idx + 1) =
          collectActive a.preset m a.state a.epoch 0 idx ++ [idx] := by
        rw [collectActive_succ, hActTrue]
        rfl
      have hfi : Fits (a.out + 24 + 8 * i.val) 8 := by unfold Fits at hOutFitFull ⊢; omega
      have hilt : i.val < (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length := by
        rw [hsucc, List.length_append, ← hCntEq]
        change i.val < cnt + 1
        exact hil
      rw [List.get_eq_getElem]
      by_cases hi_lt : i.val < cnt
      · have hne : a.out + 24 + 8 * cnt + 8 ≤ a.out + 24 + 8 * i.val ∨
            a.out + 24 + 8 * i.val + 8 ≤ a.out + 24 + 8 * cnt := Or.inr (by omega)
        have hprev := hCalEntries ⟨i.val, hi_lt⟩
        rw [List.get_eq_getElem] at hprev
        have hprior : i.val < (collectActive a.preset m a.state a.epoch 0 idx).length := hCntEq ▸ hi_lt
        have hElem := congrArg (fun l : List Nat => l[i.val]?) hsucc
        rw [List.getElem?_append_left hprior, List.getElem?_eq_getElem hilt,
          List.getElem?_eq_getElem hprior] at hElem
        have he := Option.some.inj hElem
        refine ⟨he ▸ hprev.1, ?_⟩
        rw [u64At_store64Mem_outside _ _ _ _ hSlotFit hfi hne, he]
        exact hprev.2
      · have hi_eq : i.val = cnt := by omega
        have hidx64 : idx < 2 ^ 64 := by omega
        have hholds := holdsU64_of_store64Mem sCalEnd.mem hSlotFit idx hidx64
        have hElem := congrArg (fun l : List Nat => l[i.val]?) hsucc
        have hge : (collectActive a.preset m a.state a.epoch 0 idx).length ≤ i.val := by omega
        have hzero : i.val - cnt = 0 := by omega
        rw [List.getElem?_append_right hge, ← hCntEq, hzero, List.getElem?_eq_getElem hilt] at hElem
        have he : (collectActive a.preset m a.state a.epoch 0 (idx + 1))[i.val] = idx :=
          Option.some.inj hElem
        refine ⟨?_, ?_⟩
        · change (collectActive a.preset m a.state a.epoch 0 (idx + 1))[i.val] < 2 ^ 64
          rw [he]
          exact hholds.1
        · calc
            _ = u64At (store64Mem sCalEnd.mem (addr (a.out + 24 + 8 * cnt)) (BitVec.ofNat 64 idx))
                (a.out + 24 + 8 * cnt) := congrArg (fun k => u64At _ (a.out + 24 + 8 * k)) hi_eq
            _ = idx := hholds.2
            _ = _ := he.symm
    · intro p hns hnw
      rw [hCnt'Eq] at hnw
      rw [hsN_mem', store64Mem_outside_nat _ (a.out + 24 + 8 * cnt) _ hSlotFit p (fun hw => by
        apply hnw; unfold writtenOutput; unfold Within at hw ⊢; omega)]
      exact hCalOutMem p hns (fun hw => hnw (by unfold writtenOutput Within at hw ⊢; omega))
    · have hP : evsPre.length = 6 := rfl
      have hM : evsMid.length = 4 := rfl
      dsimp only [evsIter]
      rw [List.length_append, List.length_append, List.length_append, hP, hLenC, hM, hLenT]
      simp only [hAct, ↓reduceIte]; omega
    · intro ev hev
      have hsp112 : (e.cpu.reg 2 - sp1).toNat ≤ 112 := by
        have hle : sp1 ≤ e.cpu.reg 2 := BitVec.le_def.mpr (by rw [hsp2, hsp1_nat]; omega)
        rw [BitVec.toNat_sub_of_le hle, hsp2, hsp1_nat]; omega
      simp only [evsIter, evsPre, evsMid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (((rfl | rfl | rfl | rfl | rfl | rfl) | hC) | (rfl | rfl | rfl | rfl)) | hT
      · dsimp only [mkEvent]; rw [hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs1_reg 2#5, hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs2_reg 2#5 (by decide), hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs3_reg 2#5 (by decide) (by decide), hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs4_reg 2#5 (by decide) (by decide) (by decide), hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs5_reg 2#5 (by decide) (by decide) (by decide) (by decide), hSpL]; exact hsp112
      · rw [hSpC ev hC]; exact hsp112
      · dsimp only [mkEvent]; rw [hCalSp]; exact hsp112
      · dsimp only [mkEvent]; rw [hs7_reg 2#5 (by decide), hCalSp]; exact hsp112
      · dsimp only [mkEvent]; rw [hSp_8]; exact hsp112
      · dsimp only [mkEvent]; rw [hs9_reg 2#5, hSp_8]; exact hsp112
      · rw [hSpT ev hT]; exact hsp112
    · dsimp only [evsIter]
      simp only [calls, List.filterMap_append]
      have hCC : evsC.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtC ev hev]
      have hCM : evsMid.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rfl
      have hCT : evsT.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtT ev hev]
      have hCP : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_is_active_validator"] := hCalls5
      rw [hCP, hCC, hCM, hCT]; simp
    · intro mAfter sAfter evAfter hAfter
      dsimp only [evsIter, evsPre, evsMid]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine .step (fun _ => rfl) hsL0 hs1_eq hv1
        (.step (fun _ => rfl) hsL1 hs2_eq hv2
        (.step (fun _ => rfl) hsL2 hs3_eq hv3
        (.step (fun _ => rfl) hsL3 hs4_eq hv4
        (.step (fun _ => rfl) hsL4 hs5_eq hv5
        (.step (fun _ => rfl) hsL5 hs6_eq hv6 (hWalkC ?_))))))
      refine .step (fun _ => rfl) hsL6 hs7_eq hv7
        (.step (fun _ => rfl) hsL7 hs8_eq hv8
        (.step (fun _ => rfl) hsL8 hs9_eq hv9
        (.step (fun _ => rfl) hsL9 hs10_eq hv10 (hWalkT hAfter))))
  · -- Inactive: beqz t0 taken -> jump directly to +30 -> tail
    have hActBit0 : actBit = 0#64 := by simp [actBit, hAct]
    have ht0Eq : s7.reg 5#5 = s7.reg 0#5 := by
      rw [hs7_t0, hActBit0]; rfl
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (loopOff a.preset + 30) := by
      rw [hs8_eq]; dsimp only [cpuStep, iBeqz]
      simp only [ht0Eq, ↓reduceIte]
      simp [hs7_pc, show (10#13 : BitVec 13).signExtend 64 = 10#64 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨mN, sN, evsT, hbN, hvN, hsN_pc, hsN_s4, hsN_s5, hsN_s6, hsN_reg, hsN_mem, hLenT,
        hSpT, hTgtT, hdbFT, hdbTT, hWalkT⟩ :=
      eval_loop_tail e m a hi20 lo12 hFix hAdm idx rem m8 s8 hb8 hv8 hs8_pc
        hSp_8 hS4_8 hS5_8 hS6_8 (hs8_mem ▸ hCalPl)
    have hsN_mem' : sN.mem = sCalEnd.mem := hsN_mem.trans hs8_mem
    have hCnt'Eq : cnt' = cnt := by simp [cnt', hAct]
    let evsPre := [mkEvent sL (iBeqz 40#13 21#5), mkEvent s1 (iCmv 10#5 20#5),
      mkEvent s2 (iCmv 11#5 18#5), mkEvent s3 (iCmv 12#5 2#5),
      mkEvent s4 (iAuipcRa hi20), mkEvent s5 (iJalrCall lo12)]
    let evsMid := [mkEvent sCalEnd (iCldsp 0#6 5#5), mkEvent s7 (iBeqz 10#13 5#5)]
    let evsIter := evsPre ++ evsC ++ evsMid ++ evsT
    have hdbFI : dataBytes e false evsIter = (iterReads m a idx).filter (pubFilter e) := by
      dsimp only [evsIter, evsPre, evsMid]
      simp only [dataBytes_append, hdbFC, hdbFT, List.append_nil]
      have h1 : dataBytes e false [mkEvent sL (iBeqz 40#13 21#5), mkEvent s1 (iCmv 10#5 20#5),
          mkEvent s2 (iCmv 11#5 18#5), mkEvent s3 (iCmv 12#5 2#5),
          mkEvent s4 (iAuipcRa hi20), mkEvent s5 (iJalrCall lo12)] = [] :=
        dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt sL _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s1 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s2 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s3 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s4 _ = [] by rfl))
          (dataBytes_single_empty (show dataAccessesAt s5 _ = [] by rfl))))))
      have h2 : dataBytes e false [mkEvent sCalEnd (iCldsp 0#6 5#5), mkEvent s7 (iBeqz 10#13 5#5)] = [] :=
        dataBytes_cons_nil (dataBytes_single_stack hLdspAcc hSpStk)
          (dataBytes_single_empty (show dataAccessesAt s7 _ = [] by rfl))
      rw [h1, h2]; simp [iterReads, List.append_assoc]
    have hdbTI : dataBytes e true evsIter =
        (if active then (addr8 (a.out + 24 + 8 * cnt)).filter (pubFilter e) else []) := by
      dsimp only [evsIter, evsPre, evsMid]
      simp only [dataBytes_append, hdbTC, hdbTT, List.append_nil]
      have h1 : dataBytes e true [mkEvent sL (iBeqz 40#13 21#5), mkEvent s1 (iCmv 10#5 20#5),
          mkEvent s2 (iCmv 11#5 18#5), mkEvent s3 (iCmv 12#5 2#5),
          mkEvent s4 (iAuipcRa hi20), mkEvent s5 (iJalrCall lo12)] = [] :=
        dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt sL _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s1 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s2 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s3 _ = [] by rfl))
          (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s4 _ = [] by rfl))
          (dataBytes_single_empty (show dataAccessesAt s5 _ = [] by rfl))))))
      have h2 : dataBytes e true [mkEvent sCalEnd (iCldsp 0#6 5#5), mkEvent s7 (iBeqz 10#13 5#5)] = [] :=
        dataBytes_cons_nil (dataBytes_single_stack hLdspAcc hSpStk)
          (dataBytes_single_empty (show dataAccessesAt s7 _ = [] by rfl))
      rw [h1, h2]; simp [hAct]
    refine ⟨mN, sN, evsIter, hbN, hvN, hsN_pc,
      (hsN_reg 2#5 (by decide) (by decide) (by decide)).trans hSp_8,
      (hsN_reg 18#5 (by decide) (by decide) (by decide)).trans hS2_8,
      (hsN_reg 19#5 (by decide) (by decide) (by decide)).trans hS3_8,
      hsN_s4, hsN_s5, hsN_s6,
      by rw [hCnt'Eq]; exact (hsN_reg 23#5 (by decide) (by decide) (by decide)).trans hS7_8,
      (hsN_reg 8#5 (by decide) (by decide) (by decide)).trans ((hPresS8 8 (by decide)).trans hS8L),
      (hsN_reg 27#5 (by decide) (by decide) (by decide)).trans ((hPresS8 27 (by decide)).trans hS27L),
      ⟨(hsN_reg 3#5 (by decide) (by decide) (by decide)).trans ((hPresS8 3 (by decide)).trans hGpTpL.1),
       (hsN_reg 4#5 (by decide) (by decide) (by decide)).trans ((hPresS8 4 (by decide)).trans hGpTpL.2)⟩,
      hsN_mem' ▸ hCalSaved, hsN_mem' ▸ hCalSize, hsN_mem' ▸ hCalOff, ?_,
      ?_, hsN_mem' ▸ hCalPl, ?_, ?_, ?_, hdbFI, hdbTI, ?_⟩
    · intro i
      rw [hsN_mem']
      have hActFalse : isValidatorActive a.preset m a.state a.epoch idx = false :=
        Bool.eq_false_iff.mpr hAct
      have hsucc : collectActive a.preset m a.state a.epoch 0 (idx + 1) =
          collectActive a.preset m a.state a.epoch 0 idx := by
        simp only [collectActive_succ, hActFalse, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hil : i.val < cnt := hCnt'Eq ▸ i.isLt
      have hprior : i.val < (collectActive a.preset m a.state a.epoch 0 idx).length := hCntEq ▸ hil
      have hilt : i.val < (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length := hsucc ▸ hprior
      have hElem := congrArg (fun l : List Nat => l[i.val]?) hsucc
      rw [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem hprior] at hElem
      have he := Option.some.inj hElem
      rw [List.get_eq_getElem, he]
      exact hCalEntries ⟨i.val, hil⟩
    · intro p hs hw
      rw [hCnt'Eq] at hw
      rw [hsN_mem']
      exact hCalOutMem p hs hw
    · dsimp only [evsIter, evsPre, evsMid]
      simp only [List.length_append, hLenC, hLenT, show active = false from Bool.eq_false_iff.mpr hAct,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_cons, List.length_nil]
      omega
    · intro ev hev
      have hsp112 : (e.cpu.reg 2 - sp1).toNat ≤ 112 := by
        have hle : sp1 ≤ e.cpu.reg 2 := BitVec.le_def.mpr (by rw [hsp2, hsp1_nat]; omega)
        rw [BitVec.toNat_sub_of_le hle, hsp2, hsp1_nat]; omega
      simp only [evsIter, evsPre, evsMid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (((rfl | rfl | rfl | rfl | rfl | rfl) | hC) | (rfl | rfl)) | hT
      · dsimp only [mkEvent]; rw [hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs1_reg 2#5, hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs2_reg 2#5 (by decide), hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs3_reg 2#5 (by decide) (by decide), hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs4_reg 2#5 (by decide) (by decide) (by decide), hSpL]; exact hsp112
      · dsimp only [mkEvent]; rw [hs5_reg 2#5 (by decide) (by decide) (by decide) (by decide), hSpL]; exact hsp112
      · rw [hSpC ev hC]; exact hsp112
      · dsimp only [mkEvent]; rw [hCalSp]; exact hsp112
      · dsimp only [mkEvent]; rw [hs7_reg 2#5 (by decide), hCalSp]; exact hsp112
      · rw [hSpT ev hT]; exact hsp112
    · dsimp only [evsIter]
      simp only [calls, List.filterMap_append]
      have hCC : evsC.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtC ev hev]
      have hCM : evsMid.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rfl
      have hCT : evsT.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtT ev hev]
      have hCP : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_is_active_validator"] := hCalls5
      rw [hCP, hCC, hCM, hCT]; simp
    · intro mAfter sAfter evAfter hAfter
      dsimp only [evsIter, evsPre, evsMid]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine .step (fun _ => rfl) hsL0 hs1_eq hv1
        (.step (fun _ => rfl) hsL1 hs2_eq hv2
        (.step (fun _ => rfl) hsL2 hs3_eq hv3
        (.step (fun _ => rfl) hsL3 hs4_eq hv4
        (.step (fun _ => rfl) hsL4 hs5_eq hv5
        (.step (fun _ => rfl) hsL5 hs6_eq hv6 (hWalkC ?_))))))
      exact .step (fun _ => rfl) hsL6 hs7_eq hv7
        (.step (fun _ => rfl) hsL7 hs8_eq hv8 (hWalkT hAfter))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12) (calleeBase : Addr)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSuff : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    (hCName : e.calleeName calleeBase = "lantern_is_active_validator")
    (hTgtCalc : ((e.base + BitVec.ofNat 64 (relocOff a.preset)) + (hi20 +++ 0#12).signExtend 64) +
      lo12.signExtend 64 = calleeBase)
    (hCWin : RAMWindow calleeBase calleeTextBytes) (hC4 : calleeBase.toNat % 4 = 0)
    (hCCan : ∀ j < calleeTextBytes, e.canRead (calleeBase + BitVec.ofNat 64 j) 1 = true)
    (hCProps : ∀ q, Within calleeBase.toNat calleeTextBytes q →
      e.canRead q 1 = true ∧ ¬stack e q ∧ ¬image e q ∧ ¬e.canWrite q 1 = true)
    (hCBytes : ∀ i < calleeTextBytes, e.cpu.mem (calleeBase + BitVec.ofNat 64 i) = calleeByte i) :
    ∀ (rem idx cnt : Nat)
      (_hTot : idx + rem = validatorsCount m a)
      (hCntEq : cnt = (collectActive a.preset m a.state a.epoch 0 idx).length)
      (mL : SailMachine) (sL : CPU),
      ScalarBoard mL → StateAgrees e.canRead mL sL →
      sL.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) →
      sL.reg 2#5 = e.cpu.reg 2#5 - 112#64 →
      sL.reg 18#5 = addr a.epoch → sL.reg 19#5 = addr a.out →
      sL.reg 20#5 = addr (validatorAddr m a idx) →
      sL.reg 21#5 = BitVec.ofNat 64 rem →
      sL.reg 22#5 = BitVec.ofNat 64 idx →
      sL.reg 23#5 = addr (a.out + 24 + 8 * cnt) →
      sL.reg 8#5 = e.cpu.reg 8#5 → sL.reg 27#5 = e.cpu.reg 27#5 →
      (sL.reg 3#5 = e.cpu.reg 3#5 ∧ sL.reg 4#5 = e.cpu.reg 4#5) →
      SavedRegs sL.mem (e.cpu.reg 2#5 - 112#64) e.cpu →
      HoldsU64 sL.mem a.out (listSize m a.out) →
      listOffset sL.mem a.out = 24 →
      (∀ i : Fin cnt,
        HoldsU64 sL.mem (a.out + 24 + 8 * i.val)
          ((collectActive a.preset m a.state a.epoch 0 idx).get ⟨i.val, hCntEq ▸ i.isLt⟩)) →
      (∀ p, ¬stack e p → ¬writtenOutput a cnt p → sL.mem p = e.cpu.mem p) →
      CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
        (linkedByte a.preset hi20 lo12) e.base sL.mem →
      ∃ mE sE evsLoop,
        ScalarBoard mE ∧ StateAgrees e.canRead mE sE ∧
        sE.pc = e.base + BitVec.ofNat 64 (loopOff a.preset) ∧
        sE.reg 2#5 = e.cpu.reg 2#5 - 112#64 ∧
        sE.reg 18#5 = addr a.epoch ∧ sE.reg 19#5 = addr a.out ∧
        sE.reg 21#5 = 0#64 ∧
        sE.reg 23#5 = addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length) ∧
        sE.reg 8#5 = e.cpu.reg 8#5 ∧ sE.reg 27#5 = e.cpu.reg 27#5 ∧
        (sE.reg 3#5 = e.cpu.reg 3#5 ∧ sE.reg 4#5 = e.cpu.reg 4#5) ∧
        SavedRegs sE.mem (e.cpu.reg 2#5 - 112#64) e.cpu ∧
        HoldsU64 sE.mem a.out (listSize m a.out) ∧
        listOffset sE.mem a.out = 24 ∧
        (∀ i : Fin (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length,
          HoldsU64 sE.mem (a.out + 24 + 8 * i.val)
            ((collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).get i)) ∧
        (∀ p, ¬stack e p → ¬writtenOutput a (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length p → sE.mem p = e.cpu.mem p) ∧
        CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
          (linkedByte a.preset hi20 lo12) e.base sE.mem ∧
        evsLoop.length + 19 = loopSteps m a idx rem ∧
        (∀ ev ∈ evsLoop, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
        calls e evsLoop = List.replicate rem "lantern_is_active_validator" ∧
        dataBytes e false evsLoop = (loopReads m a idx rem).filter (pubFilter e) ∧
        dataBytes e true evsLoop = (loopWrites m a idx rem cnt).filter (pubFilter e) ∧
        ∀ {mAfter sAfter evAfter},
          SailDWalk e.canRead 0 mE sE mAfter sAfter evAfter →
          SailDWalk e.canRead 0 mL sL mAfter sAfter (evsLoop ++ evAfter)
  | 0, idx, cnt, hTot, hCntEq, mL, sL, hbL, hvL, hPcL, hSpL, hS2L, hS3L, _, hS5L, _,
      hS7L, hS8L, hS27L, hGpTpL, hSaved, hSize, hOff, hEntries, hOutMem, hPlL => by
    have hidxEq : idx = validatorsCount m a := by omega
    subst hidxEq
    refine ⟨mL, sL, [], hbL, hvL, hPcL, hSpL, hS2L, hS3L, hS5L, by rw [← hCntEq]; exact hS7L,
      hS8L, hS27L, hGpTpL, hSaved, hSize, hOff, fun i => hEntries ⟨i.val, by omega⟩, (fun p hs hw => by
        apply hOutMem p hs
        simpa only [← hCntEq] using hw), hPlL,
      by simp [loopSteps], fun _ h => False.elim (List.not_mem_nil h), rfl, by simp [loopReads, dataBytes],
      by simp [loopWrites, dataBytes], fun h => h⟩
  | rem + 1, idx, cnt, hTot, hCntEq, mL, sL, hbL, hvL, hPcL, hSpL, hS2L, hS3L, hS4L, hS5L, hS6L,
      hS7L, hS8L, hS27L, hGpTpL, hSaved, hSize, hOff, hEntries, hOutMem, hPlL => by
    obtain ⟨mN, sN, evsIter, hbN, hvN, hPcN, hSpN, hS2N, hS3N, hS4N, hS5N, hS6N, hS7N,
        hS8N, hS27N, hGpTpN, hSavedN, hSizeN, hOffN, hEntriesN, hOutMemN, hPlN,
        hLenI, hSpI, hClsI, hdbFI, hdbTI, hWalkI⟩ :=
      eval_loop_step e m a hi20 lo12 calleeBase hEnt hFix hAdm hSuff hCName hTgtCalc hCWin hC4 hCCan
        hCProps hCBytes idx rem cnt hTot hCntEq mL sL hbL hvL hPcL hSpL hS2L hS3L hS4L hS5L hS6L
        hS7L hS8L hS27L hGpTpL hSaved hSize hOff hEntries hOutMem hPlL
    let active := isValidatorActive a.preset m a.state a.epoch idx
    let cnt' := if active then cnt + 1 else cnt
    have hCnt'Eq : cnt' = (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length := by
      rw [collectActive_succ, List.length_append, ← hCntEq]
      dsimp only [cnt', active]; split <;> simp <;> omega
    obtain ⟨mE, sE, evsRest, hbE, hvE, hPcE, hSpE, hS2E, hS3E, hS5E, hS7E, hS8E, hS27E, hGpTpE,
        hSavedE, hSizeE, hOffE, hEntriesE, hOutMemE, hPlE, hLenR, hSpR, hClsR, hdbFR, hdbTR, hWalkR⟩ :=
      eval_loop e m a hi20 lo12 calleeBase hEnt hFix hAdm hSuff hCName hTgtCalc hCWin hC4 hCCan
        hCProps hCBytes rem (idx + 1) cnt' (by omega) hCnt'Eq mN sN hbN hvN hPcN hSpN hS2N hS3N
        hS4N hS5N hS6N hS7N hS8N hS27N hGpTpN hSavedN hSizeN hOffN (fun i => hEntriesN i)
        hOutMemN hPlN
    refine ⟨mE, sE, evsIter ++ evsRest, hbE, hvE, hPcE, hSpE, hS2E, hS3E, hS5E, hS7E, hS8E, hS27E, hGpTpE,
      hSavedE, hSizeE, hOffE, hEntriesE, hOutMemE, hPlE, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, loopSteps]; rw [hLenI]; omega
    · intro ev hev; simp only [List.mem_append] at hev
      rcases hev with h1 | h2
      · exact hSpI ev h1
      · exact hSpR ev h2
    · simp only [calls, List.filterMap_append]; rw [← calls, ← calls, hClsI, hClsR]
      simp [List.replicate_succ]
    · rw [dataBytes_append, hdbFI, hdbFR]; simp [loopReads, List.filter_append]
    · rw [dataBytes_append, hdbTI, hdbTR]; dsimp only [loopWrites, active, cnt']
      split <;> simp [List.filter_append]
    · intro mAfter sAfter evAfter h
      simpa only [List.append_assoc] using hWalkI (hWalkR h)

private theorem eval_loop_exit (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi20 : BitVec 20) (lo12 : BitVec 12)
    (hEnt : entryFootprint m a) (hFix : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hSuff : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    (mE : SailMachine) (sE : CPU)
    (hbE : ScalarBoard mE) (hvE : StateAgrees e.canRead mE sE)
    (hPcE : sE.pc = e.base + BitVec.ofNat 64 (loopOff a.preset))
    (hSpE : sE.reg 2#5 = e.cpu.reg 2#5 - 112#64)
    (hS3E : sE.reg 19#5 = addr a.out)
    (hS5E : sE.reg 21#5 = 0#64)
    (hS7E : sE.reg 23#5 = addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length))
    (hS8E : sE.reg 8#5 = e.cpu.reg 8#5) (hS27E : sE.reg 27#5 = e.cpu.reg 27#5)
    (hGpTpE : sE.reg 3#5 = e.cpu.reg 3#5 ∧ sE.reg 4#5 = e.cpu.reg 4#5)
    (hSaved : SavedRegs sE.mem (e.cpu.reg 2#5 - 112#64) e.cpu)
    (hSize : HoldsU64 sE.mem a.out (listSize m a.out))
    (hOff : listOffset sE.mem a.out = 24)
    (hEntries : ∀ i : Fin (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length,
      HoldsU64 sE.mem (a.out + 24 + 8 * i.val)
        ((collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).get i))
    (hOutMem : ∀ p, ¬stack e p → ¬writtenOutput a (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length p → sE.mem p = e.cpu.mem p)
    (hPlE : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base sE.mem) :
    ∃ mEnd sEnd evsExit,
      SailDWalk e.canRead 0 mE sE mEnd sEnd evsExit ∧
      sEnd.pc = e.cpu.reg 1#5 ∧
      sEnd.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sEnd.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsU64 sEnd.mem a.out (listSize m a.out) ∧
      listOffset sEnd.mem a.out = 24 ∧
      listCount sEnd.mem a.out = (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length ∧
      (∀ i : Fin (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length,
        HoldsU64 sEnd.mem (a.out + 24 + 8 * i.val)
          ((collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).get i)) ∧
      (∀ p, ¬stack e p → ¬writtenOutput a (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length p → sEnd.mem p = e.cpu.mem p) ∧
      evsExit.length = 19 ∧
      (∀ ev ∈ evsExit, (e.cpu.reg 2 - ev.sp).toNat ≤ 112) ∧
      (∀ ev ∈ evsExit, ev.target = none) ∧
      dataBytes e false evsExit = [] ∧
      dataBytes e true evsExit = (addr8 (a.out + 16)).filter (pubFilter e) := by
  have hCR := hFix.2.2.2.2.2.1
  have hImg : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hFix.2.2.2.2.1 ▸ hAdm.imageRead
  have hb112 : e.bound = 112 := hAdm.stackBound
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    have hram := hAdm.stackRAM; change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by
    have hram := hAdm.stackRAM; rw [hsp2] at hram; omega
  have hsp1_nat : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hsp1_hi : (e.cpu.reg 2#5 - 112#64).toNat + 112 ≤ 2 ^ 64 := by omega
  have hLoopLen : loopOff a.preset + 4 ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp [loopOff, pre2Off, presetTextBytes] <;> decide
  have hFetchLen : loopOff a.preset + 4 ≤ fetchTextBytes a.preset := by
    cases a.preset <;> dsimp [loopOff, pre2Off, fetchTextBytes] <;> decide
  have hModLoop : loopOff a.preset % 2 = 0 := by
    cases a.preset <;> dsimp [loopOff, pre2Off] <;> decide
  have hPreLen : pre2Off a.preset + 86 ≤ presetTextBytes a.preset := by
    cases a.preset <;> dsimp [pre2Off, presetTextBytes] <;> decide
  have hLePreset := presetText_le_fetchText a.preset
  have hPreFetch : pre2Off a.preset + 88 ≤ fetchTextBytes a.preset := by
    cases a.preset <;> dsimp [pre2Off, fetchTextBytes, presetTextBytes] <;> decide
  have hModPre : pre2Off a.preset % 2 = 0 := by
    cases a.preset <;> dsimp [pre2Off] <;> decide
  have hB_eq (k : Nat) (hk : k + 4 ≤ 18) :
      ((linkedByte a.preset hi20 lo12 (pre2Off a.preset + 68 + k + 3) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + 68 + k + 2)) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + 68 + k + 1)) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + 68 + k) =
      ((BitVec.ofNat 8 (((tailListB[k + 3]?).getD default).toNat) +++
        BitVec.ofNat 8 (((tailListB[k + 2]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((tailListB[k + 1]?).getD default).toNat)) +++
        BitVec.ofNat 8 (((tailListB[k]?).getD default).toNat) := by
    rw [show pre2Off a.preset + 68 + k + 3 = pre2Off a.preset + (68 + k + 3) from by omega,
      show pre2Off a.preset + 68 + k + 2 = pre2Off a.preset + (68 + k + 2) from by omega,
      show pre2Off a.preset + 68 + k + 1 = pre2Off a.preset + (68 + k + 1) from by omega,
      show pre2Off a.preset + 68 + k = pre2Off a.preset + (68 + k) from by omega,
      linkedByte_tail_unreloc a.preset hi20 lo12 (68 + k + 3) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 (68 + k + 2) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 (68 + k + 1) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 (68 + k) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailB_eq_at (68 + k + 3) (by omega),
      bytes0_tailB_eq_at (68 + k + 2) (by omega),
      bytes0_tailB_eq_at (68 + k + 1) (by omega),
      bytes0_tailB_eq_at (68 + k) (by omega),
      show (68 + k + 3) - 68 = k + 3 from by omega,
      show (68 + k + 2) - 68 = k + 2 from by omega,
      show (68 + k + 1) - 68 = k + 1 from by omega,
      show (68 + k) - 68 = k from by omega]
  have hB2_eq (k : Nat) (hk : k + 2 ≤ 18) :
      linkedByte a.preset hi20 lo12 (pre2Off a.preset + 68 + k + 1) +++
        linkedByte a.preset hi20 lo12 (pre2Off a.preset + 68 + k) =
      BitVec.ofNat 8 (((tailListB[k + 1]?).getD default).toNat) +++
        BitVec.ofNat 8 (((tailListB[k]?).getD default).toNat) := by
    rw [show pre2Off a.preset + 68 + k + 1 = pre2Off a.preset + (68 + k + 1) from by omega,
      show pre2Off a.preset + 68 + k = pre2Off a.preset + (68 + k) from by omega,
      linkedByte_tail_unreloc a.preset hi20 lo12 (68 + k + 1) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      linkedByte_tail_unreloc a.preset hi20 lo12 (68 + k) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),
      bytes0_tailB_eq_at (68 + k + 1) (by omega),
      bytes0_tailB_eq_at (68 + k) (by omega),
      show (68 + k + 1) - 68 = k + 1 from by omega,
      show (68 + k) - 68 = k from by omega]
  let cntTotal := (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length
  have hCntTotalLe : cntTotal ≤ validatorsCount m a := by
    simpa [cntTotal] using collectActive_length_le a.preset m a.state a.epoch 0 (validatorsCount m a)
  have hValCntLt : validatorsCount m a < 2 ^ 57 := validatorsCount_lt_pow57 hEnt
  have hOutFitFull : Fits a.out (listSize m a.out) := hEnt.2.2.2.2.2.2.2.2.2.1
  have hOutAl : a.out % 8 = 0 := hEnt.2.2.2.2.2.2.2.1
  have hOut16Fit : Fits (a.out + 16) 8 := by unfold Fits at hOutFitFull ⊢; omega
  have hOut16Al : (a.out + 16) % 8 = 0 := by omega
  have hOut16ApartStk : a.out + 16 + 8 ≤ (e.cpu.reg 2#5 - 112#64).toNat ∨
      (e.cpu.reg 2#5 - 112#64).toNat + 112 ≤ a.out + 16 := by
    by_cases h1 : a.out + 16 + 8 ≤ (e.cpu.reg 2#5 - 112#64).toNat
    · exact Or.inl h1
    · by_cases h2 : (e.cpu.reg 2#5 - 112#64).toNat + 112 ≤ a.out + 16
      · exact Or.inr h2
      · exfalso
        by_cases hle : (e.cpu.reg 2#5 - 112#64).toNat ≤ a.out + 16
        · have hw : Within a.out (listSize m a.out) (addr (a.out + 16)) := by
            unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOut16Fit; omega)]; omega
          have hs : stack e (addr (a.out + 16)) := by
            unfold stack; rw [hb112, hsp2]; unfold addr
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOut16Fit; omega)]; omega
          exact (hAdm.stackApart _ hs).2.2 hw
        · have hw : Within a.out (listSize m a.out) (e.cpu.reg 2#5 - 112#64) := by unfold Within; omega
          have hs : stack e (e.cpu.reg 2#5 - 112#64) := by unfold stack; rw [hb112, hsp2]; omega
          exact (hAdm.stackApart _ hs).2.2 hw
  have hOut16Win : RAMWindow (addr (a.out + 16)) 8 := by
    refine ramWindow_of_perm8 e hCR hOut16Fit (fun j hj => ?_)
    have hw : Within a.out (listSize m a.out) (addr (a.out + 16) + BitVec.ofNat 64 j) := by
      have hw1 := within_of_add hOut16Fit hj; unfold Within at hw1 ⊢; omega
    exact (hAdm.writePerm _ hw).1
  -- 0 (loopOff + 0, 4B): beqz s5, +40 (taken -> pre2Off + 68)
  obtain ⟨m1, he0, hb1, hv1'⟩ := step_beqz mE sE e.base (loopOff a.preset) (by omega)
    hLePreset hModLoop 0x020a8463#32 (linkedByte_beqz_exit a.preset hi20 lo12) (by decide)
    40#13 21#5 (by decide) (dec_beqz_40_s5 mE hbE.bare) hbE hvE hPlE hImg hPcE
  obtain ⟨s1, hs1_eq⟩ := cpuStep_opaque sE (iBeqz 40#13 21#5)
  have hv1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hv1'
  have hs5Zero : sE.reg 21#5 = sE.reg 0#5 := hS5E
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 68) := by
    rw [hs1_eq]; dsimp only [cpuStep, iBeqz]
    simp only [hs5Zero, ↓reduceIte]
    simp [hPcE, show (40#13 : BitVec 13).signExtend 64 = 40#64 by decide,
      loopOff, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_reg (r : Reg) : s1.reg r = sE.reg r := by
    rw [hs1_eq]; dsimp only [cpuStep, iBeqz]; simp only [hs5Zero, ↓reduceIte]; rfl
  have hs1_mem : s1.mem = sE.mem := by
    rw [hs1_eq]; dsimp only [cpuStep, iBeqz]; simp only [hs5Zero, ↓reduceIte]
  -- +68 (4B): addi t0, s3, 24
  obtain ⟨m2, he1, hb2, hv2'⟩ := step_addi m1 s1 e.base (pre2Off a.preset + 68) (by omega)
    hLePreset (by omega) 0x01898293#32 (by rw [hB_eq 0 (by decide)]; decide) (by decide)
    0x18#12 19#5 5#5 (dec_addi_t0_s3_24 m1 hb1.bare) hb1 hv1 (hs1_mem ▸ hPlE) hImg hs1_pc
  obtain ⟨s2, hs2_eq⟩ := cpuStep_opaque s1 (iAddi 0x18#12 19#5 5#5)
  have hv2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hv2'
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 72) := by
    rw [hs2_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_t0 : s2.reg 5#5 = addr (a.out + 24) := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 4) 5#5 (s1.reg 19#5 + (0x18#12 : BitVec 12).signExtend 64)).reg 5#5 = _
    rw [cpuPut_reg_eq (by decide), hs1_reg 19#5, hS3E, show (0x18#12 : BitVec 12).signExtend 64 = 24#64 by decide]
    dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
  have hs2_reg (r : Reg) (hr5 : r ≠ 5#5) : s2.reg r = sE.reg r := by
    rw [hs2_eq]; change (cpuPut (cpuAdvance s1 4) 5#5 _).reg r = _; rw [cpuPut_reg_ne hr5, cpuAdvance_reg, hs1_reg r]
  have hs2_mem : s2.mem = sE.mem := by rw [hs2_eq]; exact hs1_mem
  -- +72 (4B): sub t0, s7, t0
  obtain ⟨m3, he2, hb3, hv3'⟩ := step_sub m2 s2 e.base (pre2Off a.preset + 72) (by omega)
    hLePreset (by omega) 0x405b82b3#32 (by rw [hB_eq 4 (by decide)]; decide) (by decide)
    5#5 23#5 5#5 (dec_sub_t0_s7_t0 m2 hb2.bare) hb2 hv2 (hs2_mem ▸ hPlE) hImg hs2_pc
  obtain ⟨s3, hs3_eq⟩ := cpuStep_opaque s2 (iSub 5#5 23#5 5#5)
  have hv3 : StateAgrees e.canRead m3 s3 := hs3_eq ▸ hv3'
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 76) := by
    rw [hs3_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 (8 * cntTotal) := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 4) 5#5 (s2.reg 23#5 - s2.reg 5#5)).reg 5#5 = _
    rw [cpuPut_reg_eq (by decide), hs2_reg 23#5 (by decide), hS7E, hs2_t0]
    change (BitVec.ofNat 64 (a.out + 24 + 8 * cntTotal) - BitVec.ofNat 64 (a.out + 24)) = _
    rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (a.out + 24)), BitVec.add_sub_cancel]
  have hs3_reg (r : Reg) (hr5 : r ≠ 5#5) : s3.reg r = sE.reg r := by
    rw [hs3_eq]; change (cpuPut (cpuAdvance s2 4) 5#5 _).reg r = _; rw [cpuPut_reg_ne hr5, cpuAdvance_reg, hs2_reg r hr5]
  have hs3_mem : s3.mem = sE.mem := by rw [hs3_eq]; exact hs2_mem
  -- +76 (4B): srli t0, t0, 3
  obtain ⟨m4, he3, hb4, hv4'⟩ := step_srli3 m3 s3 e.base (pre2Off a.preset + 76) (by omega)
    hLePreset (by omega) 0x0032d293#32 (by rw [hB_eq 8 (by decide)]; decide) (by decide)
    5#5 5#5 (dec_srli3_t0 m3 hb3.bare) hb3 hv3 (hs3_mem ▸ hPlE) hImg hs3_pc
  obtain ⟨s4, hs4_eq⟩ := cpuStep_opaque s3 (iSrli3 5#5 5#5)
  have hv4 : StateAgrees e.canRead m4 s4 := hs4_eq ▸ hv4'
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 80) := by
    rw [hs4_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_t0 : s4.reg 5#5 = BitVec.ofNat 64 cntTotal := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 4) 5#5 (s3.reg 5#5 >>> (3#6 : BitVec 6).toNat)).reg 5#5 = _
    rw [cpuPut_reg_eq (by decide), hs3_t0]
    apply BitVec.eq_of_toNat_eq
    have hlt3 : 8 * cntTotal < 2 ^ 64 := by omega
    have hltc : cntTotal < 2 ^ 64 := by omega
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hltc]
  have hs4_reg (r : Reg) (hr5 : r ≠ 5#5) : s4.reg r = sE.reg r := by
    rw [hs4_eq]; change (cpuPut (cpuAdvance s3 4) 5#5 _).reg r = _; rw [cpuPut_reg_ne hr5, cpuAdvance_reg, hs3_reg r hr5]
  have hs4_mem : s4.mem = sE.mem := by rw [hs4_eq]; exact hs3_mem
  have hs4_out16 : s4.reg 19#5 + (16#12 : BitVec 12).signExtend 64 = addr (a.out + 16) := by
    rw [hs4_reg 19#5 (by decide), hS3E, show (16#12 : BitVec 12).signExtend 64 = 16#64 by decide]
    dsimp only [addr, Lantern.Reference.addr]; rw [← BitVec.ofNat_add]
  -- +80 (4B): sd t0, 16(s3)
  obtain ⟨m5, he4, hb5, hv5'⟩ := step_store_base m4 s4 e.base (pre2Off a.preset + 80) (by omega)
    hLePreset (by omega) 0x0059b823#32 (by rw [hB_eq 12 (by decide)]; decide) (by decide)
    16#12 5#5 19#5 (dec_sd_t0_16_s3 m4 hb4.bare) hb4 hv4 (hs4_mem ▸ hPlE) hImg hs4_pc
    (hs4_out16 ▸ hOut16Win) (by rw [hs4_out16, addr_toNat_eq_of_fits (by decide) hOut16Fit]; exact hOut16Al)
  obtain ⟨s5, hs5_eq⟩ := cpuStep_opaque s4 (iSd 16#12 5#5 19#5)
  have hv5 : StateAgrees e.canRead m5 s5 := hs5_eq ▸ hv5'
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 84) := by
    rw [hs5_eq]; simp [cpuStep, cpuAdvance_pc, instBytes, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_mem : s5.mem = store64Mem sE.mem (addr (a.out + 16)) (BitVec.ofNat 64 cntTotal) := by
    rw [hs5_eq]; change store64Mem s4.mem (s4.reg 19#5 + (16#12 : BitVec 12).signExtend 64) (s4.reg 5#5) = _
    rw [hs4_mem, hs4_out16, hs4_t0]
  have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by rw [hs5_eq]; rfl
  have hPl5 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base s5.mem := by
    rw [hs5_mem]
    exact codePlaced_store64Mem_writable e m a hi20 lo12 sE.mem hAdm hFix.1 hPlE hOut16Fit
      (fun p hp => by
        show Within a.out (listSize m a.out) p
        have h24 : 24 ≤ listSize m a.out := by omega
        unfold Within at hp ⊢; omega)
      (BitVec.ofNat 64 cntTotal)
  -- +84 (2B): c.li a0, 0
  obtain ⟨m6, he5, hb6, hv6'⟩ := step_c_li m5 s5 e.base (pre2Off a.preset + 84) (by omega)
    (by omega) (presetText_le_fetchText a.preset) (by omega) 0x4501#16 (by rw [hB2_eq 16 (by decide)]; decide)
    (by decide) 0#6 10#5 (dec_cli_a0_0 m5 hb5.bare) hb5 hv5 hPl5 hImg hs5_pc
  obtain ⟨s6, hs6_eq⟩ := cpuStep_opaque s5 (iCli 0#6 10#5)
  have hv6 : StateAgrees e.canRead m6 s6 := hs6_eq ▸ hv6'
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 86) := by
    rw [hs6_eq]; simp [cpuStep, cpuAdvance_pc, cpuPut_pc, instBytes, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_10 : s6.reg 10#5 = 0#64 := by
    rw [hs6_eq]; change (cpuPut (cpuAdvance s5 2) 10#5 ((0#6 : BitVec 6).signExtend 64)).reg 10#5 = _
    rw [cpuPut_reg_eq (by decide)]; decide
  have hs6_reg (r : Reg) (hr5 : r ≠ 5#5) (hr10 : r ≠ 10#5) : s6.reg r = sE.reg r := by
    rw [hs6_eq]; change (cpuPut (cpuAdvance s5 2) 10#5 _).reg r = _
    rw [cpuPut_reg_ne hr10, cpuAdvance_reg, hs5_reg r]; exact hs4_reg r hr5
  have hs6_mem : s6.mem = store64Mem sE.mem (addr (a.out + 16)) (BitVec.ofNat 64 cntTotal) := by
    rw [hs6_eq]; exact hs5_mem
  have hs6_saved : SavedRegs s6.mem (e.cpu.reg 2#5 - 112#64) e.cpu := by
    rw [hs6_mem]; exact savedRegs_pres_write_nat hSaved hsp1_hi hOut16Fit _ hOut16ApartStk
  obtain ⟨mEnd, sEnd, evEpi, hWalkEpi, hsEnd_pc, hsEnd_10, hsEnd_pr, hsEnd_mem,
      hLenEpi, hTgtEpi, hSpEpi, hdbFEpi, hdbTEpi⟩ :=
    eval_epil_restore e m a hi20 lo12 hEnt hFix hAdm (pre2Off a.preset + 86) (Or.inl rfl)
      m6 s6 hb6 hv6 hs6_pc (hs6_reg 2#5 (by decide) (by decide) ▸ hSpE)
      ((hs6_reg 8#5 (by decide) (by decide)).trans hS8E)
      ((hs6_reg 27#5 (by decide) (by decide)).trans hS27E)
      ⟨(hs6_reg 3#5 (by decide) (by decide)).trans hGpTpE.1,
       (hs6_reg 4#5 (by decide) (by decide)).trans hGpTpE.2⟩
      hs6_saved ((show s6.mem = s5.mem by rw [hs6_eq]; rfl) ▸ hPl5)
  have hsEnd_10' : sEnd.reg 10#5 = 0#64 := hsEnd_10.trans hs6_10
  let evsHead : List Event :=
    [mkEvent sE (iBeqz 40#13 21#5), mkEvent s1 (iAddi 0x18#12 19#5 5#5),
     mkEvent s2 (iSub 5#5 23#5 5#5), mkEvent s3 (iSrli3 5#5 5#5),
     mkEvent s4 (iSd 16#12 5#5 19#5), mkEvent s5 (iCli 0#6 10#5)]
  let evsExit := evsHead ++ evEpi
  have hSd16Acc : dataAccessesAt s4 (iSd 16#12 5#5 19#5) =
      [{ write := true, address := addr (a.out + 16), bytes := 8 }] := by
    have h16 : s4.reg 19#5 + 16#64 = addr (a.out + 16) := by simpa using hs4_out16
    simp [dataAccessesAt, iSd, h16]
  have hdbFH : dataBytes e false evsHead = [] := by
    dsimp only [evsHead]
    exact dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt sE _ = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s1 _ = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s2 _ = [] by rfl))
      (dataBytes_cons_nil (dataBytes_single_empty (show dataAccessesAt s3 _ = [] by rfl))
      (dataBytes_cons_nil (by rw [dataBytes_single_addr8 hSd16Acc]; rfl)
      (dataBytes_single_empty (show dataAccessesAt s5 _ = [] by rfl))))))
  have hdbTH : dataBytes e true evsHead = (addr8 (a.out + 16)).filter (pubFilter e) := by
    dsimp only [evsHead]
    exact dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt sE _ = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s1 _ = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s2 _ = [] by rfl))
      (dataBytes_cons_drop (dataBytes_single_empty (show dataAccessesAt s3 _ = [] by rfl))
      (dataBytes_cons_keep (by rw [dataBytes_single_addr8 hSd16Acc]; rfl)
      (dataBytes_single_empty (show dataAccessesAt s5 _ = [] by rfl))))))
  have hsEnd_mem' : sEnd.mem = store64Mem sE.mem (addr (a.out + 16)) (BitVec.ofNat 64 cntTotal) :=
    hsEnd_mem.trans hs6_mem
  refine ⟨mEnd, sEnd, evsExit, ?_, hsEnd_pc, hsEnd_10', hsEnd_pr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [evsExit, evsHead]
    exact .step (fun _ => rfl) he0 hs1_eq hv1
      (.step (fun _ => rfl) he1 hs2_eq hv2
      (.step (fun _ => rfl) he2 hs3_eq hv3
      (.step (fun _ => rfl) he3 hs4_eq hv4
      (.step (fun _ => rfl) he4 hs5_eq hv5
      (.step (fun _ => rfl) he5 hs6_eq hv6 hWalkEpi)))))
  · rw [hsEnd_mem']
    refine ⟨hSize.1, ?_⟩
    rw [u64At_store64Mem_outside _ (a.out + 16) a.out _ hOut16Fit
      (by unfold Fits at hOutFitFull ⊢; omega) (Or.inr (by omega)), hSize.2]
  · rw [hsEnd_mem']; unfold listOffset
    rw [u64At_store64Mem_outside _ (a.out + 16) (a.out + 8) _ hOut16Fit
      (by unfold Fits at hOutFitFull ⊢; omega) (Or.inr (by omega))]
    exact hOff
  · rw [hsEnd_mem']; unfold listCount
    exact (holdsU64_of_store64Mem sE.mem hOut16Fit cntTotal (by omega)).2
  · intro i; rw [hsEnd_mem']
    have hfi : Fits (a.out + 24 + 8 * i.val) 8 := by unfold Fits at hOutFitFull ⊢; omega
    refine ⟨(hEntries i).1, ?_⟩
    rw [u64At_store64Mem_outside _ (a.out + 16) _ _ hOut16Fit hfi (Or.inl (by omega))]
    exact (hEntries i).2
  · intro p hns hnw
    rw [hsEnd_mem', store64Mem_outside_nat _ (a.out + 16) _ hOut16Fit p (fun hw => by
      apply hnw; unfold writtenOutput; unfold Within at hw ⊢; omega)]
    exact hOutMem p hns hnw
  · dsimp only [evsExit]; rw [List.length_append, hLenEpi]; rfl
  · intro ev hev
    have hsp112 : (e.cpu.reg 2 - (e.cpu.reg 2#5 - 112#64)).toNat ≤ 112 := by
      have hle : e.cpu.reg 2#5 - 112#64 ≤ e.cpu.reg 2 := BitVec.le_def.mpr (by rw [hsp2, hsp1_nat]; omega)
      rw [BitVec.toNat_sub_of_le hle, hsp2, hsp1_nat]; omega
    simp only [evsExit, evsHead, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hEp
    · dsimp only [mkEvent]; rw [hSpE]; exact hsp112
    · dsimp only [mkEvent]; rw [hs1_reg 2#5, hSpE]; exact hsp112
    · dsimp only [mkEvent]; rw [hs2_reg 2#5 (by decide), hSpE]; exact hsp112
    · dsimp only [mkEvent]; rw [hs3_reg 2#5 (by decide), hSpE]; exact hsp112
    · dsimp only [mkEvent]; rw [hs4_reg 2#5 (by decide), hSpE]; exact hsp112
    · dsimp only [mkEvent]; rw [hs5_reg 2#5, hs4_reg 2#5 (by decide), hSpE]; exact hsp112
    · exact hSpEpi ev hEp
  · intro ev hev
    simp only [evsExit, evsHead, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hEp <;> first | rfl | exact hTgtEpi ev hEp
  · dsimp only [evsExit]; rw [dataBytes_append, hdbFH, hdbFEpi]; rfl
  · dsimp only [evsExit]; rw [dataBytes_append, hdbTH, hdbTEpi, List.append_nil]

/-! ### Top-Level Execution, `equal`, `publicTrace` & `nonVacuity` -/

private theorem foldl_max_le (l : List Event) (sp0 : Addr) (b acc : Nat) (ha : acc ≤ b)
    (hl : ∀ ev ∈ l, (sp0 - ev.sp).toNat ≤ b) :
    (l.map fun ev => (sp0 - ev.sp).toNat).foldl max acc ≤ b := by
  induction l generalizing acc with
  | nil => exact ha
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨ha, hl hd (by simp)⟩
    · intro ev hev; exact hl ev (List.mem_cons_of_mem _ hev)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : entryFootprint m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hFix : HasCalleePreset e a.preset) :
    ∃ mFinal sFinal evs,
      SailDWalk e.canRead 0 e.sail e.cpu mFinal sFinal evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e sFinal evs) ∧
      Returned e ⟨mFinal, sFinal⟩ ∧
      (project e sFinal evs).reads = expectedReads e m a ∧
      (project e sFinal evs).writes = expectedWrites e m a ∧
      (project e sFinal evs).calls = expectedCalls m a ∧
      (project e sFinal evs).steps = expectedSteps m a := by
  obtain ⟨calleeBase, hi20, lo12, hPlEq, hCName, hTgtCalc, hCWin, hC4, hCCan, hCProps, hCBytes⟩ :=
    hFix.2.2.2.2.2.2.2
  have hPl0 : CodePlaced (presetTextBytes a.preset) (fetchTextBytes a.preset)
      (linkedByte a.preset hi20 lo12) e.base e.cpu.mem := hPlEq ▸ hAdm.placed
  obtain ⟨m15, s15, evsP1, hb15, hv15, hPc15, hSp15, hS1_15, hS2_15, hS3_15, hS8_15, hS27_15,
      hGpTp_15, hSaved15, hOutMem15, hPl15, hLenP1, hTgtP1, hSpP1, hdbFP1, hdbTP1, hWalkP1⟩ :=
    eval_prol e m a hi20 lo12 hEnt hFix hAdm hPl0
  obtain ⟨m23, s23, evsP2, hb23, hv23, hPc23, hSp23, hS1_23, hS2_23, hS3_23, hS4_23, hS5_23,
      hS8_23, hS27_23, hGpTp_23, hSaved23, hOutMem23, hPl23, hLenP2, hTgtP2, hSpP2, hdbFP2, hdbTP2, hWalkP2⟩ :=
    eval_preset e m a hi20 lo12 hEnt hFix hAdm m15 s15 hb15 hv15 hPc15 hSp15 hS1_15 hS2_15 hS3_15
      hS8_15 hS27_15 hGpTp_15 hSaved15 hOutMem15 hPl15
  let evsPre := evsP1 ++ evsP2
  have hLenPre : evsPre.length = 23 := by simp [evsPre, hLenP1, hLenP2]
  have hTgtPre : ∀ ev ∈ evsPre, ev.target = none := fun ev hev => by
    simp only [evsPre, List.mem_append] at hev
    rcases hev with h1 | h2
    · exact hTgtP1 ev h1
    · exact hTgtP2 ev h2
  have hSpPre : ∀ ev ∈ evsPre, (e.cpu.reg 2 - ev.sp).toNat ≤ 112 := fun ev hev => by
    simp only [evsPre, List.mem_append] at hev
    rcases hev with h1 | h2
    · exact hSpP1 ev h1
    · have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
      have hram := hAdm.stackRAM
      have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
        change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
      have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by rw [hsp2] at hram; omega
      have hsp1_nat : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
      have hle : e.cpu.reg 2#5 - 112#64 ≤ e.cpu.reg 2 := BitVec.le_def.mpr (by rw [hsp2, hsp1_nat]; omega)
      rw [hSpP2 ev h2, BitVec.toNat_sub_of_le hle, hsp2, hsp1_nat]; omega
  have hdbFPre : dataBytes e false evsPre =
      (addr8 (a.state + validatorsCountOffset a.preset) ++
        addr8 (a.state + validatorsOffset a.preset)).filter (pubFilter e) := by
    dsimp only [evsPre]
    rw [dataBytes_append, hdbFP1, hdbFP2, List.nil_append]
  have hdbTPre : dataBytes e true evsPre = [] := by
    dsimp only [evsPre]
    rw [dataBytes_append, hdbTP1, hdbTP2, List.nil_append]
  have hWalkPre : ∀ {m' s' evs'},
      SailDWalk e.canRead 0 m23 s23 m' s' evs' →
      SailDWalk e.canRead 0 e.sail e.cpu m' s' (evsPre ++ evs') := fun h => by
    dsimp only [evsPre]; rw [List.append_assoc]; exact hWalkP1 (hWalkP2 h)
  have hsp2 : e.cpu.reg 2 = e.cpu.reg 2#5 := rfl
  have hram := hAdm.stackRAM
  have hlo : 112 ≤ (e.cpu.reg 2#5).toNat := by
    change _ + 112 ≤ _ ∧ _ at hram; rw [hsp2] at hram; omega
  have hhi : (e.cpu.reg 2#5).toNat ≤ 2 ^ 64 := by rw [hsp2] at hram; omega
  have hsp1_nat : (e.cpu.reg 2#5 - 112#64).toNat = (e.cpu.reg 2#5).toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hsp112 : (e.cpu.reg 2 - (e.cpu.reg 2#5 - 112#64)).toNat ≤ 112 := by
    have hle : e.cpu.reg 2#5 - 112#64 ≤ e.cpu.reg 2 := BitVec.le_def.mpr (by rw [hsp2, hsp1_nat]; omega)
    rw [BitVec.toNat_sub_of_le hle, hsp2, hsp1_nat]; omega
  obtain ⟨m28, s28, evsTH, hb28, hv28, hPc28, hSp28, hS1_28, hS2_28, hS3_28, hS4_28, hS5_28,
      hS8_28, hS27_28, hGpTp_28, hSaved28, hOutMem28, hPl28, hLenTH, hTgtTH, hSpTH, hdbFTH, hdbTTH, hWalkTH⟩ :=
    eval_tail_head e m a hi20 lo12 hEnt hFix hAdm m23 s23 hb23 hv23 hPc23 hSp23 hS1_23 hS2_23 hS3_23
      hS4_23 hS5_23 hS8_23 hS27_23 hGpTp_23 hSaved23 hOutMem23 hPl23
  have hFitOut : Fits a.out (listSize m a.out) := hEnt.2.2.2.2.2.2.2.2.2.1
  have h8Out : 8 ≤ listSize m a.out := hEnt.2.2.2.2.2.2.2.2.1
  have hFitS : Fits a.state (beaconStateMinBytes a.preset) := hEnt.2.1
  have hFitE : Fits a.epoch 8 := hEnt.2.2.2.2.2.2.1
  by_cases hSmall : listSize m a.out < 24 + 8 * validatorsCount m a
  · have hSmallDec : decide (listSize m a.out < 24 + 8 * validatorsCount m a) = true := decide_eq_true hSmall
    have hPc28' : s28.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 112) := by
      rw [hPc28]; simp [hSmallDec]
    obtain ⟨mEnd, sEnd, evsTS, hWalkTS, hsEnd_pc, hsEnd_10, hsEnd_pr, hsEnd_mem,
        hLenTS, hTgtTS, hSpTS, hdbFTS, hdbTTS⟩ :=
      eval_tooSmall e m a hi20 lo12 hEnt hFix hAdm m28 s28 hb28 hv28 hPc28' hSp28
        hS8_28 hS27_28 hGpTp_28 hSaved28 hPl28
    let evs := evsPre ++ evsTH ++ evsTS
    have hWalk : SailDWalk e.canRead 0 e.sail e.cpu mEnd sEnd evs := by
      dsimp only [evs]; simp only [List.append_assoc]; exact hWalkPre (hWalkTH hWalkTS)
    have hNonStk : ∀ p, ¬stack e p → sEnd.mem p = m p := fun p hns => by
      rw [hsEnd_mem, hOutMem28 p hns, hAdm.memory p]
    have hRes : spec.result m a (sEnd.reg 10#5).toNat sEnd.mem := by
      rw [show (sEnd.reg 10#5).toNat = Status.BUFFER_TOO_SMALL by rw [hsEnd_10]; rfl]
      refine (result_tooSmall hSmall).mpr ⟨rfl, ?_⟩
      intro p hp _
      exact hNonStk p (fun hStack => (hAdm.stackApart p hStack).2.2 hp)
    have hRds : (project e sEnd evs).reads = expectedReads e m a := by
      change dataBytes e false evs = expectedReads e m a
      dsimp only [evs, expectedReads]
      rw [dataBytes_append, dataBytes_append, hdbFPre, hdbFTH, hdbFTS, List.append_nil]
      simp only [hSmall, ↓reduceIte, List.filter_append, List.append_assoc]
    have hWrs : (project e sEnd evs).writes = expectedWrites e m a := by
      change dataBytes e true evs = expectedWrites e m a
      dsimp only [evs, expectedWrites]
      rw [dataBytes_append, dataBytes_append, hdbTPre, hdbTTH, hdbTTS]
      simp only [hSmall, ↓reduceIte]; rfl
    have hCls : (project e sEnd evs).calls = expectedCalls m a := by
      change calls e evs = expectedCalls m a
      dsimp only [evs, expectedCalls, calls]
      simp only [List.filterMap_append, hSmall, ↓reduceIte]
      have hc1 : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtPre ev hev]
      have hc2 : evsTH.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtTH ev hev]
      have hc3 : evsTS.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtTS ev hev]
      rw [hc1, hc2, hc3]; rfl
    have hStp : (project e sEnd evs).steps = expectedSteps m a := by
      change evs.length = expectedSteps m a
      dsimp only [evs, expectedSteps]
      simp only [List.length_append, hLenPre, hLenTH, hLenTS, hSmall, ↓reduceIte]
    have hStk : (project e sEnd evs).stack ≤ spec.stackBound .riscv64 m a := by
      change stackUse e evs ≤ 112; unfold stackUse
      apply foldl_max_le _ _ 112 0 (by decide)
      intro ev hev; simp only [evs, List.mem_append] at hev
      rcases hev with (h1 | h2) | h3
      · exact hSpPre ev h1
      · rw [hSpTH ev h2]; exact hsp112
      · exact hSpTS ev h3
    have hRunWrs : ∀ p ∈ (project e sEnd evs).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := fun p hp => by
      rw [hWrs] at hp; simp [expectedWrites, hSmall] at hp
    have hRunRds : ∀ p ∈ (project e sEnd evs).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := fun p hp => by
      rw [hRds] at hp
      simp only [expectedReads, hSmall, ↓reduceIte, List.mem_filter, List.mem_append, addr8,
        List.mem_map, List.mem_range] at hp
      rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
      · left; left
        have hvco_lt : validatorsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
          cases a.preset <;> dsimp [validatorsCountOffset, beaconStateMinBytes] <;> decide
        have hf : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hFitS ⊢; omega
        have hw := within_of_add hf hj
        unfold Within at hw ⊢; omega
      · left; left
        have hvo_lt : validatorsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
          cases a.preset <;> dsimp [validatorsOffset, beaconStateMinBytes] <;> decide
        have hf : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hFitS ⊢; omega
        have hw := within_of_add hf hj
        unfold Within at hw ⊢; omega
      · left; right; right; right
        have hf : Fits a.out 8 := by unfold Fits at hFitOut ⊢; omega
        exact within_of_add hf hj
    have hMatch : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sEnd evs) :=
      { result := hRes
        writes := hRunWrs
        reads := hRunRds
        unchanged := fun p hnw _ hns => by change sEnd.mem p = m p; exact hNonStk p hns
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hCls] at hc; simp [expectedCalls, hSmall] at hc
        stack := hStk
        steps := hStp ▸ (expectedSteps_le m a)
        effects := rfl }
    have hRet : Returned e ⟨mEnd, sEnd⟩ := ⟨hsEnd_pc, fun r hr => hsEnd_pr r hr⟩
    exact ⟨mEnd, sEnd, evs, hWalk, hMatch, hRet, hRds, hWrs, hCls, hStp⟩
  · have hSuff : 24 + 8 * validatorsCount m a ≤ listSize m a.out := by omega
    have hSmallDec : decide (listSize m a.out < 24 + 8 * validatorsCount m a) = false := decide_eq_false hSmall
    have hPc28' : s28.pc = e.base + BitVec.ofNat 64 (pre2Off a.preset + 16) := by
      rw [hPc28]; simp [hSmallDec]
    obtain ⟨m32, s32, evsSet, hb32, hv32, hPc32, hSp32, hS2_32, hS3_32, hS4_32, hS5_32, hS6_32, hS7_32,
        hS8_32, hS27_32, hGpTp_32, hSaved32, hSize32, hOff32, hOutMem32, hPl32,
        hLenSet, hTgtSet, hSpSet, hdbFSet, hdbTSet, hWalkSet⟩ :=
      eval_setup e m a hi20 lo12 hEnt hFix hAdm hSuff m28 s28 hb28 hv28 hPc28' hSp28
        hS2_28 hS3_28 hS4_28 hS5_28 hS8_28 hS27_28 hGpTp_28 hSaved28 hOutMem28 hPl28
    have hZeroEntries : ∀ i : Fin 0, HoldsU64 s32.mem (a.out + 24 + 8 * i.val)
        ((collectActive a.preset m a.state a.epoch 0 0).get ⟨i.val, by have := i.isLt; simp [collectActive]; omega⟩) :=
      fun i => Fin.elim0 i
    obtain ⟨mE, sE, evsLoop, hbE, hvE, hPcE, hSpE, _hS2E, hS3E, hS5E, hS7E, hS8E, hS27E, hGpTpE,
        hSavedE, hSizeE, hOffE, hEntriesE, hOutMemE, hPlE, hLenLoop, hSpLoop, hClsLoop, hdbFLoop, hdbTLoop, hWalkLoop⟩ :=
      eval_loop e m a hi20 lo12 calleeBase hEnt hFix hAdm hSuff hCName hTgtCalc hCWin hC4 hCCan
        hCProps hCBytes (validatorsCount m a) 0 0 (by omega) (by simp [collectActive]) m32 s32
        hb32 hv32 hPc32 hSp32 hS2_32 hS3_32 hS4_32 hS5_32 hS6_32 (by simpa using hS7_32)
        hS8_32 hS27_32 hGpTp_32 hSaved32 hSize32 hOff32 hZeroEntries hOutMem32 hPl32
    obtain ⟨mEnd, sEnd, evsExit, hWalkExit, hsEnd_pc, hsEnd_10, hsEnd_pr, hsEnd_size, hsEnd_off,
        hsEnd_cnt, hsEnd_entries, hsEnd_outMem, hLenExit, hSpExit, hTgtExit, hdbFExit, hdbTExit⟩ :=
      eval_loop_exit e m a hi20 lo12 hEnt hFix hAdm hSuff mE sE hbE hvE hPcE hSpE hS3E hS5E hS7E
        hS8E hS27E hGpTpE hSavedE hSizeE hOffE hEntriesE hOutMemE hPlE
    let evs := evsPre ++ evsTH ++ evsSet ++ evsLoop ++ evsExit
    have hWalk : SailDWalk e.canRead 0 e.sail e.cpu mEnd sEnd evs := by
      dsimp only [evs]; simp only [List.append_assoc]
      exact hWalkPre (hWalkTH (hWalkSet (hWalkLoop hWalkExit)))
    have hNonOutNonStk : ∀ p, ¬stack e p → ¬spec.writable m a p → sEnd.mem p = m p := fun p hns hnw => by
      rw [hsEnd_outMem p hns (fun hw =>
        hnw (writtenOutput_within (Nat.le_trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left 8 (collectActive_length_le a.preset m a.state a.epoch 0
            (validatorsCount m a))) 24) hSuff) hw)), hAdm.memory p]
    have hRes : spec.result m a (sEnd.reg 10#5).toNat sEnd.mem := by
      rw [show (sEnd.reg 10#5).toNat = Status.OK by rw [hsEnd_10]; rfl]
      have hRefLen := ref_length_eq_collectActive a.preset m a.state a.epoch
      refine (result_ok hSuff).mpr ⟨rfl, hsEnd_size, hsEnd_off, ?_, ?_, fun i => ?_⟩
      · rw [hsEnd_cnt, hRefLen]; rfl
      · intro p hp hUnwritten
        rw [hRefLen] at hUnwritten
        rw [hsEnd_outMem p (fun hStack => (hAdm.stackApart p hStack).2.2 hp) hUnwritten, hAdm.memory p]
      · have hilt : i.val < (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length := by
          dsimp only [validatorsCount]
          rw [← hRefLen]; exact i.isLt
        change HoldsU64 sEnd.mem (a.out + 24 + 8 * i.val) (ref a.preset m a.state a.epoch)[i.val].toNat
        rw [ref_getElem_toNat a.preset m a.state a.epoch i.val i.isLt]
        have hce := hsEnd_entries ⟨i.val, hilt⟩
        rwa [List.get_eq_getElem] at hce
    have hRds : (project e sEnd evs).reads = expectedReads e m a := by
      change dataBytes e false evs = expectedReads e m a
      dsimp only [evs, expectedReads]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hdbFPre, hdbFTH, hdbFSet, hdbFLoop, hdbFExit, List.append_nil]
      simp only [hSmall, ↓reduceIte, List.append_assoc, List.filter_append, List.nil_append]
    have hWrs : (project e sEnd evs).writes = expectedWrites e m a := by
      change dataBytes e true evs = expectedWrites e m a
      dsimp only [evs, expectedWrites]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hdbTPre, hdbTTH, hdbTSet, hdbTLoop, hdbTExit, List.nil_append, List.nil_append]
      simp only [hSmall, ↓reduceIte, List.filter_append, List.append_assoc]
    have hCls : (project e sEnd evs).calls = expectedCalls m a := by
      change calls e evs = expectedCalls m a
      dsimp only [evs, expectedCalls, calls]
      simp only [List.filterMap_append, hSmall, ↓reduceIte]
      have hc1 : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtPre ev hev]
      have hc2 : evsTH.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtTH ev hev]
      have hc3 : evsSet.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtSet ev hev]
      have hc4 : evsExit.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro ev hev; simp [hTgtExit ev hev]
      have hcL : evsLoop.filterMap (fun ev => ev.target.map e.calleeName) =
          List.replicate (validatorsCount m a) "lantern_is_active_validator" := hClsLoop
      rw [hc1, hc2, hc3, hcL, hc4]; simp
    have hStp : (project e sEnd evs).steps = expectedSteps m a := by
      change evs.length = expectedSteps m a
      dsimp only [evs, expectedSteps]
      simp only [hSmall, ↓reduceIte, List.length_append, hLenPre, hLenTH, hLenSet, hLenExit]
      omega
    have hStk : (project e sEnd evs).stack ≤ spec.stackBound .riscv64 m a := by
      change stackUse e evs ≤ 112; unfold stackUse
      apply foldl_max_le _ _ 112 0 (by decide)
      intro ev hev; simp only [evs, List.mem_append] at hev
      rcases hev with (((h1 | h2) | h3) | h4) | h5
      · exact hSpPre ev h1
      · rw [hSpTH ev h2]; exact hsp112
      · rw [hSpSet ev h3]; exact hsp112
      · exact hSpLoop ev h4
      · exact hSpExit ev h5
    have hRunWrs : ∀ p ∈ (project e sEnd evs).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := fun p hp => by
      rw [hWrs] at hp; dsimp only [expectedWrites] at hp; simp only [hSmall, ↓reduceIte] at hp
      simp only [List.mem_filter, List.mem_append] at hp
      rcases hp with ⟨(h8 | hLp) | h16, _⟩
      · left
        simp only [addr8, List.mem_map, List.mem_range] at h8
        rcases h8 with ⟨j, hj, rfl⟩
        have hf : Fits (a.out + 8) 8 := by unfold Fits at hFitOut ⊢; omega
        have hw := within_of_add hf hj
        show Within a.out (listSize m a.out) _; unfold Within at hw ⊢; omega
      · left
        have hmem : ∀ idx rem cur, idx + rem = validatorsCount m a →
            cur = (collectActive a.preset m a.state a.epoch 0 idx).length →
            p ∈ loopWrites m a idx rem cur → spec.writable m a p := by
          intro idx rem cur htot hcur hpw
          induction rem generalizing idx cur with
          | zero => simp [loopWrites] at hpw
          | succ rem ih =>
            simp only [loopWrites] at hpw
            split at hpw
            · simp only [List.mem_append] at hpw
              rcases hpw with hcurW | htailW
              · simp only [addr8, List.mem_map, List.mem_range] at hcurW
                rcases hcurW with ⟨j, hj, rfl⟩
                have hcle := collectActive_length_le a.preset m a.state a.epoch 0 idx
                have hf : Fits (a.out + 24 + 8 * cur) 8 := by unfold Fits at hFitOut ⊢; omega
                have hw := within_of_add hf hj
                show Within a.out (listSize m a.out) _; unfold Within at hw ⊢; omega
              · apply ih (idx + 1) (cur + 1) (by omega) _ htailW
                rw [collectActive_succ, List.length_append, ← hcur]; rename_i hact
                simp [hact]
            · apply ih (idx + 1) cur (by omega) _ hpw
              rw [collectActive_succ, List.length_append, ← hcur]; rename_i hact
              simp [hact]
        exact hmem 0 (validatorsCount m a) 0 (by omega) (by simp [collectActive]) hLp
      · left
        simp only [addr8, List.mem_map, List.mem_range] at h16
        rcases h16 with ⟨j, hj, rfl⟩
        have hf : Fits (a.out + 16) 8 := by unfold Fits at hFitOut ⊢; omega
        have hw := within_of_add hf hj
        show Within a.out (listSize m a.out) _; unfold Within at hw ⊢; omega
    have hRunRds : ∀ p ∈ (project e sEnd evs).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := fun p hp => by
      rw [hRds] at hp; dsimp only [expectedReads] at hp; simp only [hSmall, ↓reduceIte] at hp
      simp only [List.mem_filter, List.mem_append] at hp
      rcases hp with ⟨((hvco | hvo) | hout) | hLp, _⟩
      · left; left
        simp only [addr8, List.mem_map, List.mem_range] at hvco
        rcases hvco with ⟨j, hj, rfl⟩
        have hvco_lt : validatorsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
          cases a.preset <;> dsimp [validatorsCountOffset, beaconStateMinBytes] <;> decide
        have hf : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hFitS ⊢; omega
        have hw := within_of_add hf hj; unfold Within at hw ⊢; omega
      · left; left
        simp only [addr8, List.mem_map, List.mem_range] at hvo
        rcases hvo with ⟨j, hj, rfl⟩
        have hvo_lt : validatorsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
          cases a.preset <;> dsimp [validatorsOffset, beaconStateMinBytes] <;> decide
        have hf : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hFitS ⊢; omega
        have hw := within_of_add hf hj; unfold Within at hw ⊢; omega
      · left; right; right; right
        simp only [addr8, List.mem_map, List.mem_range] at hout
        rcases hout with ⟨j, hj, rfl⟩
        have hf : Fits a.out 8 := by unfold Fits at hFitOut ⊢; omega
        exact within_of_add hf hj
      · left
        have hmem : ∀ idx rem, idx + rem = validatorsCount m a →
            p ∈ loopReads m a idx rem →
            Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p ∨
              Within a.epoch 8 p := by
          intro idx rem htot hpr
          induction rem generalizing idx with
          | zero => simp [loopReads] at hpr
          | succ rem ih =>
            simp only [loopReads, iterReads, List.mem_append] at hpr
            rcases hpr with ((hEp | h104) | h112) | htl
            · right
              simp only [addr8, List.mem_map, List.mem_range] at hEp
              rcases hEp with ⟨j, hj, rfl⟩
              exact within_of_add hFitE hj
            · left
              simp only [addr8, List.mem_map, List.mem_range] at h104
              rcases h104 with ⟨j, hj, rfl⟩
              have hvf := validatorAddr_fits hEnt (by omega : idx < validatorsCount m a)
              have hf : Fits (validatorAddr m a idx + 104) 8 := by unfold Fits at hvf ⊢; omega
              have hw := within_of_add hf hj
              exact within_validator_of_lt (by omega : idx < validatorsCount m a) (by unfold Within at hw ⊢; omega)
            · left
              simp only [addr8, List.mem_map, List.mem_range] at h112
              rcases h112 with ⟨j, hj, rfl⟩
              have hvf := validatorAddr_fits hEnt (by omega : idx < validatorsCount m a)
              have hf : Fits (validatorAddr m a idx + 112) 8 := by unfold Fits at hvf ⊢; omega
              have hw := within_of_add hf hj
              exact within_validator_of_lt (by omega : idx < validatorsCount m a) (by unfold Within at hw ⊢; omega)
            · exact ih (idx + 1) (by omega) htl
        rcases hmem 0 (validatorsCount m a) (by omega) hLp with hV | hEp
        · exact Or.inr (Or.inl hV)
        · exact Or.inr (Or.inr (Or.inl hEp))
    have hMatch : spec.Guarantees .riscv64 stepBound (stack e) m a (project e sEnd evs) :=
      { result := hRes
        writes := hRunWrs
        reads := hRunRds
        unchanged := fun p hnw _ hns => by change sEnd.mem p = m p; exact hNonOutNonStk p hns hnw
        rollback := fun hne => False.elim (hne (by change (sEnd.reg 10#5).toNat = 0; rw [hsEnd_10]; rfl))
        noFailedEffects := fun hne => False.elim (hne (by change (sEnd.reg 10#5).toNat = 0; rw [hsEnd_10]; rfl))
        calls := fun c hc => by
          rw [hCls] at hc; dsimp only [expectedCalls] at hc; simp only [hSmall, ↓reduceIte] at hc
          rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; simp [spec, GetActiveValidatorIndices.spec]
        stack := hStk
        steps := hStp ▸ (expectedSteps_le m a)
        effects := rfl }
    have hRet : Returned e ⟨mEnd, sEnd⟩ := ⟨hsEnd_pc, fun r hr => hsEnd_pr r hr⟩
    exact ⟨mEnd, sEnd, evs, hWalk, hMatch, hRet, hRds, hWrs, hCls, hStp⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ⟨hEnt, _⟩ ⟨hAdm, hFix, _⟩
  obtain ⟨mEnd, sEnd, evs, hWalk, hMatch, hRet, _⟩ := eval_fn e m a hEnt hAdm hFix
  have hExecEq : e.execRun = SailDWalk e.canRead 0 := hFix.2.2.2.2.2.2.1
  refine ⟨⟨⟨mEnd, sEnd⟩, project e sEnd evs, ⟨evs, hExecEq ▸ hWalk, rfl⟩⟩, ?_⟩
  rintro ⟨m', s'⟩ run ⟨evs', hWalk', rfl⟩
  rw [hExecEq] at hWalk'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hWalk hWalk'
  exact ⟨hMatch, hRet⟩


/-- Every borrowed state byte is preserved, including fields outside the execution footprint. -/
theorem statePreserved {e m a f run} (hEntry : spec.entry m a)
    (hAdm : machine.admissible e m a) (hRun : machine.exec e f run) :
    ∀ p, Within a.state (stateExtent m a) p → run.after p = m p := by
  intro p hp
  have hGuarantees := ((equal e m a hEntry hAdm).2 f run hRun).1
  exact hGuarantees.unchanged p (entry_out_apart_state hEntry hp) (fun h => h)
    (fun hStack => hAdm.2.2 p hStack hp)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ⟨hEnt1, _⟩ ⟨hEnt2, _⟩ ⟨hAdm1, hFix1, _⟩ ⟨hAdm2, hFix2, _⟩ hpub hsame hex1 hex2
  obtain ⟨mf1, sf1, evs1', hW1', _, _, hRds1, hWrs1, hCls1, hStp1⟩ := eval_fn e₁ m₁ a hEnt1 hAdm1 hFix1
  obtain ⟨mf2, sf2, evs2', hW2', _, _, hRds2, hWrs2, hCls2, hStp2⟩ := eval_fn e₂ m₂ a hEnt2 hAdm2 hFix2
  rcases hex1 with ⟨evs1, hW1, rfl⟩
  rcases hex2 with ⟨evs2, hW2, rfl⟩
  rw [hFix1.2.2.2.2.2.2.1] at hW1
  rw [hFix2.2.2.2.2.2.2.1] at hW2
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hW1' hW1
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hW2' hW2
  have hAgreeAll : ∀ p, publicByte m₁ a p → m₁ p = m₂ p :=
    fun p hp => hsame p (public_readable hp) (fun h => h hp)
  have hFitS1 := hEnt1.2.1
  have hFitE1 := hEnt1.2.2.2.2.2.2.1
  have h8Out1 := hEnt1.2.2.2.2.2.2.2.2.1
  have hFitOut1 := hEnt1.2.2.2.2.2.2.2.2.2.1
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    have hvco_lt : validatorsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
      cases a.preset <;> dsimp [validatorsCountOffset, beaconStateMinBytes] <;> decide
    dsimp only [validatorsCount, validatorsCountAt]
    refine u64At_eq_of_mem_agree m₂ m₁ (a.state + validatorsCountOffset a.preset)
      (by unfold Fits at hFitS1 ⊢; omega) (fun p hw => ?_)
    exact hAgreeAll _ (Or.inl (by have hoff : validatorsCountOffset a.preset = validatorsOffset a.preset + 8 := rfl; unfold Within at hw ⊢; omega))
  have hvo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    have hvo_lt : validatorsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
      cases a.preset <;> dsimp [validatorsOffset, beaconStateMinBytes] <;> decide
    dsimp only [validatorsPartOffset, validatorsPartOffsetAt]
    refine u64At_eq_of_mem_agree m₂ m₁ (a.state + validatorsOffset a.preset)
      (by unfold Fits at hFitS1 ⊢; omega) (fun p hw => ?_)
    exact hAgreeAll _ (Or.inl (by unfold Within at hw ⊢; omega))
  have hls_eq : listSize m₁ a.out = listSize m₂ a.out := by
    dsimp only [listSize]
    refine u64At_eq_of_mem_agree m₂ m₁ a.out
      (by unfold Fits at hFitOut1 ⊢; omega) (fun p hw => ?_)
    exact hAgreeAll _ (Or.inr (Or.inr (Or.inl hw)))
  have hEp_eq : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    refine u64At_eq_of_mem_agree m₂ m₁ a.epoch hFitE1 (fun p hw => ?_)
    exact hAgreeAll _ (Or.inr (Or.inl hw))
  have hva_eq : ∀ i, validatorAddr m₁ a i = validatorAddr m₂ a i := fun i => by
    have hvo' : validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state := hvo_eq
    simp [validatorAddr, validatorAddrAt, hvo']
  have h104_eq : ∀ i, i < validatorsCount m₁ a →
      u64At m₁ (validatorAddr m₁ a i + 104) = u64At m₂ (validatorAddr m₂ a i + 104) := fun i hi => by
    rw [← hva_eq i]
    refine u64At_eq_of_mem_agree m₂ m₁ (validatorAddr m₁ a i + 104)
      (by have hvf := validatorAddr_fits hEnt1 hi; unfold Fits at hvf ⊢; omega) (fun p hw => ?_)
    exact hAgreeAll _ (Or.inr (Or.inr (Or.inr ⟨i, hi, by unfold Within at hw ⊢; omega⟩)))
  have h112_eq : ∀ i, i < validatorsCount m₁ a →
      u64At m₁ (validatorAddr m₁ a i + 112) = u64At m₂ (validatorAddr m₂ a i + 112) := fun i hi => by
    rw [← hva_eq i]
    refine u64At_eq_of_mem_agree m₂ m₁ (validatorAddr m₁ a i + 112)
      (by have hvf := validatorAddr_fits hEnt1 hi; unfold Fits at hvf ⊢; omega) (fun p hw => ?_)
    exact hAgreeAll _ (Or.inr (Or.inr (Or.inr ⟨i, hi, by unfold Within at hw ⊢; omega⟩)))
  have hact_eq : ∀ i, i < validatorsCount m₁ a →
      isValidatorActive a.preset m₁ a.state a.epoch i =
      isValidatorActive a.preset m₂ a.state a.epoch i := fun i hi => by
    simp only [isValidatorActive, Lantern.Reference.IsActiveValidator.activeBool_eq]
    have h1 := h104_eq i hi
    have h2 := h112_eq i hi
    dsimp only [validatorAddr] at h1 h2
    rw [hEp_eq, h1, h2]
  have hLoopRds : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopReads m₁ a idx rem = loopReads m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro idx _; simp [loopReads]
    | succ rem ih =>
      intro idx htot; simp only [loopReads, iterReads, hva_eq idx]
      rw [ih (idx + 1) (by omega)]
  have hLoopWrs : ∀ rem idx cur, idx + rem = validatorsCount m₁ a →
      loopWrites m₁ a idx rem cur = loopWrites m₂ a idx rem cur := by
    intro rem; induction rem with
    | zero => intro idx cur _; simp [loopWrites]
    | succ rem ih =>
      intro idx cur htot; simp only [loopWrites, hact_eq idx (by omega)]
      split <;> simp [ih (idx + 1) _ (by omega)]
  have hLoopStp : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro idx _; simp [loopSteps]
    | succ rem ih =>
      intro idx htot; simp only [loopSteps, hEp_eq, h104_eq idx (by omega), hact_eq idx (by omega)]
      rw [ih (idx + 1) (by omega)]
  have hpf : ∀ p, pubFilter e₁ p = pubFilter e₂ p := fun p => by
    have hb : e₁.base = e₂.base := hpub.1
    have ht : e₁.textBytes = e₂.textBytes := hpub.2.1
    have hbd : e₁.bound = e₂.bound := hpub.2.2.2.1
    have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hpub.2.2.2.2.2.2.1
    simp only [pubFilter, stack, image, hb, ht, hbd, hsp]
  have hfiltEq : ∀ l : List Address, l.filter (pubFilter e₁) = l.filter (pubFilter e₂) := fun l => by
    congr 1; funext p; exact hpf p
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hRds1, hRds2]
    dsimp only [expectedReads]; rw [hls_eq, ← hvc_eq, hLoopRds (validatorsCount m₁ a) 0 (by omega)]
    exact hfiltEq _
  · rw [hWrs1, hWrs2]
    dsimp only [expectedWrites]; rw [hls_eq, ← hvc_eq, hLoopWrs (validatorsCount m₁ a) 0 0 (by omega)]
    by_cases hS : listSize m₂ a.out < 24 + 8 * validatorsCount m₁ a
    · simp only [hS, ↓reduceIte]
    · simp only [hS, ↓reduceIte]; exact hfiltEq _
  · rw [hCls1, hCls2]; dsimp only [expectedCalls]; rw [hls_eq, hvc_eq]
  · rw [hStp1, hStp2]; dsimp only [expectedSteps]; rw [hls_eq, ← hvc_eq, hLoopStp (validatorsCount m₁ a) 0 (by omega)]

/-! ### Non-Vacuity Witness -/

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wCalleeBase : Addr := 0x80002000#64
private def wHi20 : BitVec 20 := 1#20
private def wLo12 : BitVec 12 := 0xfa4#12
private def wSp : Addr := 0x80008000#64
private def wRa : Addr := 0x80004000#64
private def wArgs : Args := ⟨.minimal, 0x80010000, 0x80020000, 0x80030000⟩

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  if n = 1 then
    decide (
      (0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c4) ∨
      (0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002018) ∨
      (0x80007f90 ≤ p.toNat ∧ p.toNat < 0x80008000) ∨
      (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80012000) ∨
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) ∨
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030018))
  else false

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  if n = 1 then
    decide (
      (0x80007f90 ≤ p.toNat ∧ p.toNat < 0x80008000) ∨
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030018))
  else false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c2 then
    linkedByte .minimal wHi20 wLo12 (p.toNat - 0x80001000)
  else if 0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002018 then
    calleeByte (p.toNat - 0x80002000)
  else if p.toNat = 0x80010001 then
    0x20#8
  else if p.toNat = 0x80011129 then
    0x20#8
  else if p.toNat = 0x80030000 then
    0x18#8
  else 0#8

private def insertBytes (f : Nat → BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertBytes f m base n).insert (base + n) (f n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertBytes_get (f : Nat → BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat) :
    (insertBytes f m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (f (k - base)) else m[k]? := by
  induction n generalizing k with
  | zero => simp [insertBytes]; intro hk; omega
  | succ n ih =>
    simp only [insertBytes, Std.ExtHashMap.getElem?_insert, ih]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have hbeq : (base + n == k) = true := beq_iff_eq.mpr hk
      simp [hbeq, h1, show k - base = n by omega]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      have hbeq : (base + n == k) = false := beq_false_of_ne hk
      simp [hbeq, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat) :
    (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]? := by
  induction n generalizing k with
  | zero => simp [insertZeros]; intro hk; omega
  | succ n ih =>
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, ih]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have hbeq : (base + n == k) = true := beq_iff_eq.mpr hk
      simp [hbeq, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      have hbeq : (base + n == k) = false := beq_false_of_ne hk
      simp [hbeq, hiff]

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  let m0 := insertBytes (fun i => linkedByte .minimal wHi20 wLo12 i) ∅ 0x80001000 194
  let m1 := insertZeros m0 (0x80001000 + 194) 2
  let m2 := insertBytes calleeByte m1 0x80002000 24
  let m3 := insertZeros m2 0x80007f90 112
  let m4 := insertZeros m3 0x80010000 0x2000
  let m5 := insertZeros m4 0x80020000 8
  let m6 := insertZeros m5 0x80030000 24
  ((m6.insert 0x80010001 0x20#8).insert 0x80011129 0x20#8).insert 0x80030000 0x18#8

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wCanRead, ↓reduceIte, decide_eq_true_eq] at hp
  simp only [wInitMem, Std.ExtHashMap.getElem?_insert, insertZeros_get, insertBytes_get]
  by_cases hSize : p.toNat = 0x80010001
  · simp [wRefMem, hSize]
  · have hbfSize : (0x80010001 == p.toNat) = false := beq_false_of_ne (Ne.symm hSize)
    by_cases hOut0 : p.toNat = 0x80030000
    · simp [wRefMem, hOut0]
    · have hbf : (0x80030000 == p.toNat) = false := beq_false_of_ne (Ne.symm hOut0)
      by_cases hVal1 : p.toNat = 0x80011129
      · simp [wRefMem, hVal1]
      · have hbf1 : (0x80011129 == p.toNat) = false := beq_false_of_ne (Ne.symm hVal1)
        simp only [hbf, hbf1, hbfSize, Bool.false_eq_true, ↓reduceIte]
        dsimp only [wRefMem]
        simp only [hVal1, hOut0, hSize, ↓reduceIte]
        rcases hp with h0 | h1 | h2 | h3 | h4 | h5
        · by_cases hc : p.toNat < 0x800010c2
          · have hn5 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030018) := by omega
            have hn4 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) := by omega
            have hn3 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80012000) := by omega
            have hn2 : ¬(0x80007f90 ≤ p.toNat ∧ p.toNat < 0x80008000) := by omega
            have hn1 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002018) := by omega
            have hnc : ¬(0x80001000 + 194 ≤ p.toNat ∧ p.toNat < 0x80001000 + 194 + 2) := by omega
            have hcc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 194 := by omega
            simp [hn5, hn4, hn3, hn2, hn1, hnc, hcc]
          · have hn5 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030018) := by omega
            have hn4 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) := by omega
            have hn3 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80012000) := by omega
            have hn2 : ¬(0x80007f90 ≤ p.toNat ∧ p.toNat < 0x80008000) := by omega
            have hn1 : ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002018) := by omega
            have hcc : 0x80001000 + 194 ≤ p.toNat ∧ p.toNat < 0x80001000 + 194 + 2 := by omega
            have hnc : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c2) := by omega
            simp [hn5, hn4, hn3, hn2, hn1, hcc, hnc]
        · simp only [show ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030018) by omega,
            show ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) by omega,
            show ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80012000) by omega,
            show ¬(0x80007f90 ≤ p.toNat ∧ p.toNat < 0x80008000) by omega,
            h1.1, h1.2, and_self, ↓reduceIte,
            show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c2) by omega]
        · simp only [show ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030018) by omega,
            show ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) by omega,
            show ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80012000) by omega,
            h2.1, h2.2, and_self, ↓reduceIte,
            show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c2) by omega,
            show ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002018) by omega]
        · simp only [show ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030018) by omega,
            show ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008) by omega,
            h3.1, h3.2, and_self, ↓reduceIte,
            show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c2) by omega,
            show ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002018) by omega]
        · simp only [show ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030018) by omega,
            h4.1, h4.2, and_self, ↓reduceIte,
            show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c2) by omega,
            show ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002018) by omega]
        · simp only [h5.1, h5.2, and_self, ↓reduceIte,
            show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c2) by omega,
            show ¬(0x80002000 ≤ p.toNat ∧ p.toNat < 0x80002018) by omega]

private def wRegs : Reg → Addr
  | 1#5  => wRa
  | 2#5  => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.epoch
  | 12#5 => addr wArgs.out
  | _    => 0#64

private def wCpu : CPU := { pc := wBase, regs := wRegs, mem := wRefMem }
private def wSail : SailMachine := scalarStateInit wCpu.pc wCpu.reg wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCpu
    base := wBase
    textBytes := fetchTextBytes .minimal
    entryOffset := 0
    bound := 112
    calleeName := fun p => if p = wCalleeBase then "lantern_is_active_validator" else ""
    view := StateAgrees wCanRead wSail wCpu
    board := ScalarBoard wSail
    placed := CodePlaced (presetTextBytes .minimal) (fetchTextBytes .minimal)
      (linkedByte .minimal wHi20 wLo12) wBase wCpu.mem
    imageRead := ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailDWalk wCanRead 0 }

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hvo : validatorsPartOffset Witness.wRefMem Witness.wArgs = 0x2000 := by
    unfold validatorsPartOffset validatorsPartOffsetAt u64At readLE byteAt
    simp [Witness.wRefMem, Witness.wArgs, validatorsOffset]; decide
  have hvc : validatorsCount Witness.wRefMem Witness.wArgs = 0 := by
    unfold validatorsCount validatorsCountAt u64At readLE byteAt
    simp [Witness.wRefMem, Witness.wArgs, validatorsCountOffset]; decide
  have hls : listSize Witness.wRefMem Witness.wArgs.out = 24 := by
    unfold listSize u64At readLE byteAt
    simp [Witness.wRefMem, Witness.wArgs]; decide
  have hEnt : entryFootprint Witness.wRefMem Witness.wArgs := by
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hvo]
    · rw [hvo]; decide
    · rw [hvo, hvc]; unfold Fits; decide
    · rw [hls]; decide
    · rw [hls]; unfold Fits; decide
    · rw [hls]; exact Or.inr (by decide)
    · rw [hls, hvo, hvc]; exact Or.inr (by decide)
    · rw [hls]; exact Or.inr (by decide)
  have hPl : CodePlaced (presetTextBytes .minimal) (fetchTextBytes .minimal)
      (linkedByte .minimal Witness.wHi20 Witness.wLo12) Witness.wBase Witness.wCpu.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi' : i < 194 := hi
    change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = linkedByte .minimal Witness.wHi20 Witness.wLo12 i
    have hnat : (Witness.wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [Witness.wBase, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 0x80001000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hmem : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x800010c2 := by omega
    simp [Witness.wRefMem, hnat, hmem]
  have hAdm : Admissible (argsList Witness.wArgs) (spec.stackBound .riscv64 Witness.wRefMem Witness.wArgs)
      (spec.readable Witness.wRefMem Witness.wArgs) (spec.writable Witness.wRefMem Witness.wArgs)
      Witness.wEnv Witness.wRefMem :=
    { board := scalarStateInit_board Witness.wCpu.pc Witness.wCpu.reg Witness.wInitMem
      view := ⟨scalarStateInit_regsAgree Witness.wCpu Witness.wInitMem,
        fun p hp => Witness.wInitMem_get p hp⟩
      placed := hPl
      imageRead := fun q hq => by
        change 0x80001000 ≤ q.toNat ∧ q.toNat < 0x80001000 + 196 at hq
        change Witness.wCanRead q 1 = true
        simp only [Witness.wCanRead, ↓reduceIte, decide_eq_true_eq]
        exact Or.inl ⟨hq.1, by omega⟩
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
      argFit := fun x hx => by
        simp only [argsList, GetActiveValidatorIndices.argsList, Witness.wArgs, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        change 0x80008000 - 112 ≤ p.toNat ∧ p.toNat < 0x80008000 at hp
        refine ⟨?_, ?_, ?_⟩
        · change ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c4); omega
        · intro hr
          change GetActiveValidatorIndices.readable Witness.wRefMem Witness.wArgs p at hr
          unfold GetActiveValidatorIndices.readable at hr
          rcases hr with hw | hw | hw | hw
          · change 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80011be8 at hw; omega
          · rw [hvo, hvc] at hw; unfold Within at hw; omega
          · change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008 at hw; omega
          · change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008 at hw; omega
        · intro hw
          change Within Witness.wArgs.out (listSize Witness.wRefMem Witness.wArgs.out) p at hw
          rw [hls] at hw; change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 24 at hw; omega
      dataApart := fun p hw him => by
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x800010c4 at him
        change Within Witness.wArgs.out (listSize Witness.wRefMem Witness.wArgs.out) p at hw
        rw [hls] at hw; change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 24 at hw; omega
      stackPerm := fun p hp => by
        change 0x80008000 - 112 ≤ p.toNat ∧ p.toNat < 0x80008000 at hp
        change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
        simp only [Witness.wCanRead, Witness.wCanWrite, ↓reduceIte, decide_eq_true_eq]
        exact ⟨Or.inr (Or.inr (Or.inl hp)), Or.inl hp⟩
      readPerm := fun p hp => by
        change GetActiveValidatorIndices.readable Witness.wRefMem Witness.wArgs p at hp
        unfold GetActiveValidatorIndices.readable at hp
        change Witness.wCanRead p 1 = true
        simp only [Witness.wCanRead, ↓reduceIte, decide_eq_true_eq]
        rcases hp with hw | hw | hw | hw
        · change 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80011be8 at hw
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw.1, by omega⟩)))
        · rw [hvo, hvc] at hw; unfold Within at hw; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))
        · change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030008 at hw
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw.1, by omega⟩))))
      writePerm := fun p hw => by
        change Within Witness.wArgs.out (listSize Witness.wRefMem Witness.wArgs.out) p at hw
        rw [hls] at hw; change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030024 - 12 at hw
        change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
        simp only [Witness.wCanRead, Witness.wCanWrite, ↓reduceIte, decide_eq_true_eq]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw.1, by omega⟩)))), Or.inr ⟨hw.1, by omega⟩⟩ }
  have hFix : HasCalleePreset Witness.wEnv Witness.wArgs.preset := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => by
      change Witness.wCanRead q 1 = true at hq
      simp only [Witness.wCanRead, ↓reduceIte, decide_eq_true_eq] at hq
      rcases hq with h | h | h | h | h | h <;> exact ⟨by omega, by omega⟩, rfl,
      Witness.wCalleeBase, Witness.wHi20, Witness.wLo12, rfl, rfl, by decide,
      ⟨by decide, by decide⟩, by decide, fun j hj => by
        have hj' : j < 24 := hj
        change Witness.wCanRead (Witness.wCalleeBase + BitVec.ofNat 64 j) 1 = true
        have hnat : (Witness.wCalleeBase + BitVec.ofNat 64 j).toNat = 0x80002000 + j := by
          rw [Witness.wCalleeBase, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 0x80002000 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 0x80002000 + j < 2 ^ 64)]
        simp only [Witness.wCanRead, ↓reduceIte, decide_eq_true_eq, hnat]
        exact Or.inr (Or.inl ⟨by omega, by omega⟩),
      fun q hq => by
        change 0x80002000 ≤ q.toNat ∧ q.toNat < 0x80002018 at hq
        refine ⟨?_, ?_, ?_, ?_⟩
        · change Witness.wCanRead q 1 = true
          simp only [Witness.wCanRead, ↓reduceIte, decide_eq_true_eq]
          exact Or.inr (Or.inl hq)
        · change ¬(0x80008000 - 112 ≤ q.toNat ∧ q.toNat < 0x80008000); omega
        · change ¬(0x80001000 ≤ q.toNat ∧ q.toNat < 0x800010c4); omega
        · change ¬(Witness.wCanWrite q 1 = true)
          simp only [Witness.wCanWrite, ↓reduceIte, decide_eq_true_eq]; omega,
      fun i hi => by
        have hi' : i < 24 := hi
        have hnat : (Witness.wCalleeBase + BitVec.ofNat 64 i).toNat = 0x80002000 + i := by
          rw [Witness.wCalleeBase, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 0x80002000 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 0x80002000 + i < 2 ^ 64)]
        change Witness.wRefMem (Witness.wCalleeBase + BitVec.ofNat 64 i) = calleeByte i
        have h1 : ¬(0x80001000 ≤ 0x80002000 + i ∧ 0x80002000 + i < 0x800010c2) := by omega
        have h2 : 0x80002000 ≤ 0x80002000 + i ∧ 0x80002000 + i < 0x80002018 := by omega
        simp [Witness.wRefMem, hnat, h1, h2]⟩
  have hExtent : stateExtent Witness.wRefMem Witness.wArgs = 0x2000 := by
    simp only [stateExtent, u64At, readLE, byteAt, Witness.wArgs]
    simp [Witness.wRefMem]; decide
  have hApart : StackApartState (stack Witness.wEnv) Witness.wRefMem Witness.wArgs := by
    intro p hp hs
    change Within 0x80007f90 112 p at hp
    unfold Within at hp hs
    rw [hExtent] at hs
    dsimp only [Witness.wArgs] at hs
    omega
  refine ⟨Witness.wEnv, Witness.wRefMem, Witness.wArgs, ?_, hAdm, hFix, hApart⟩
  refine ⟨hEnt, ?_, ?_, ?_⟩
  · rw [hExtent]; unfold Fits Witness.wArgs; decide
  · rw [hExtent, hvo, hvc]; decide
  · rw [hExtent, hls]; exact Or.inr (by decide)

end Lantern.RISCV64.lantern_get_active_validator_indices
