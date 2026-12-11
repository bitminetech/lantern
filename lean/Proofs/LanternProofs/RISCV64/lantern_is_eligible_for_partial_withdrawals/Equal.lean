import LanternReference.IsEligibleForPartialWithdrawals
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_eligible_for_partial_withdrawalsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_is_eligible_for_partial_withdrawals` (`fork` object, 38 bytes, 1 image, 6 variants,
presets `mainnet`/`minimal`, forks `electra`..`gloas`, all 3 OSes `linux`/`windows`/`macos`)
over `LeanRV64D` (`stepScalar`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_is_eligible_for_partial_withdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_eligible_for_partial_withdrawals
open Lantern.Reference
open Lantern.Reference.IsEligibleForPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.IsEligibleForPartialWithdrawals.spec
abbrev argsList := Lantern.Reference.IsEligibleForPartialWithdrawals.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

/-! ## Code Images & Relocation Resolution -/

/-- Fetch-aligned text span for Sail's 4-byte `Ext_Ziccif` fetch (`0x24` = 36 is 4B-aligned). -/
def fetchTextBytes : Nat := 40

/-- Linked image byte at `i`, resolving:
    - `+0x14` (`R_RISCV_RVC_JUMP` to `.local+0x1e`): `0xe689` (`0x89, 0xe6`), `c.bnez a3, +10`
    - `+0x16` (`R_RISCV_BRANCH` to `.local+0x1e`): `0x01076463` (`0x63, 0x64, 0x07, 0x01`), `bltu a4, a6, +8`. -/
def linkedByte (i : Nat) : BitVec 8 :=
  if i = 0x14 then 0x89#8
  else if i = 0x15 then 0xe6#8
  else if i = 0x17 then 0x64#8
  else BitVec.ofNat 8 bytes0[i]!.toNat

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lh_00 : lHalf 0x00 = 0x7934#16 := by decide
private theorem lh_02 : lHalf 0x02 = 0x6938#16 := by decide
private theorem lh_04 : lHalf 0x04 = 0x619c#16 := by decide
private theorem lw_06 : lWord 0x06 = 0x001dd837#32 := by decide
private theorem lw_0a : lWord 0x0a = 0xd6580813#32 := by decide
private theorem lh_0e : lHalf 0x0e = 0x083a#16 := by decide
private theorem lh_10 : lHalf 0x10 = 0x4281#16 := by decide
private theorem lh_12 : lHalf 0x12 = 0x0685#16 := by decide
private theorem lh_14 : lHalf 0x14 = 0xe689#16 := by decide
private theorem lw_16 : lWord 0x16 = 0x01076463#32 := by decide
private theorem lw_1a : lWord 0x1a = 0x00f832b3#32 := by decide
private theorem lw_1e : lWord 0x1e = 0x00563023#32 := by decide
private theorem lh_22 : lHalf 0x22 = 0x4501#16 := by decide
private theorem lh_24 : lHalf 0x24 = 0x8082#16 := by decide

/-! ## Decoded Instructions -/

private abbrev i00 : instruction := .Make_instruction_C (.C_LD (14#5, .Cregidx 2#3, .Cregidx 5#3))
private abbrev i02 : instruction := .Make_instruction_C (.C_LD (10#5, .Cregidx 2#3, .Cregidx 6#3))
private abbrev i04 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 7#3))
private abbrev i06 : instruction := .Make_instruction_U (.UTYPE (0x001dd#20, .Regidx 16#5, .LUI))
private abbrev i0a : instruction := .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 16#5, .Regidx 16#5, .ADDI))
private abbrev i0e : instruction := .Make_instruction_C (.C_SLLI (14#6, .Regidx 16#5))
private abbrev i10 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 5#5))
private abbrev i12 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 13#5))
private abbrev i14 : instruction := .Make_instruction_C (.C_BNEZ (5#8, .Cregidx 5#3))
private abbrev i16 : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 16#5, .Regidx 14#5, .BLTU))
private abbrev i1a : instruction := .Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 16#5, .Regidx 5#5, .SLTU))
private abbrev i1e : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8))
private abbrev i22 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i24 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x7934#16).run m = .ok i00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6938#16).run m = .ok i02 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i02
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_04 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x619c#16).run m = .ok i04 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i04
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x001dd837#32).run m = .ok i06 m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xd6580813#32).run m = .ok i0a m := by
  unfold ext_decode encdec_backwards i0a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x083a#16).run m = .ok i0e m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0e
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4281#16).run m = .ok i10 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i10
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x0685#16).run m = .ok i12 m := by
  have hne : (regidx.Regidx 13#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards i12
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare, hne]

private theorem dec_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe689#16).run m = .ok i14 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i14
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x01076463#32).run m = .ok i16 m := by
  unfold ext_decode encdec_backwards i16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00f832b3#32).run m = .ok i1a m := by
  unfold ext_decode encdec_backwards i1a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00563023#32).run m = .ok i1e m := by
  unfold ext_decode encdec_backwards i1e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_22 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i22 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i22
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i24 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i24
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m b.bare]

/-! ## Contract Machine Setup -/

def CodePlaced (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base fetchTextBytes ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (14#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      [⟨false, s.reg 10#5 + 112#64, 8⟩]
  | .Make_instruction_C (.C_LD (10#5, .Cregidx 2#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 10#5 + 80#64, 8⟩]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      [⟨true, s.reg 12#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (14#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 112#64))
  | .Make_instruction_C (.C_LD (10#5, .Cregidx 2#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 10#5 + 80#64))
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_U (.UTYPE (0x001dd#20, .Regidx 16#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 16#5 0x1dd000#64
  | .Make_instruction_I (.ITYPE (0xd65#12, .Regidx 16#5, .Regidx 16#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 16#5 (s.reg 16#5 + (0xd65#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_SLLI (14#6, .Regidx 16#5)) =>
      cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 <<< 14)
  | .Make_instruction_C (.C_LI (0#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5#5 0#64
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 1#64)
  | .Make_instruction_C (.C_BNEZ (5#8, .Cregidx 5#3)) =>
      { s with pc := if s.reg 13#5 ≠ 0#64 then s.pc + 10#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_B (.BTYPE (8#13, .Regidx 16#5, .Regidx 14#5, .BLTU)) =>
      { s with pc := if (s.reg 14#5).toNat < (s.reg 16#5).toNat then s.pc + 8#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 16#5, .Regidx 5#5, .SLTU)) =>
      cpuPut (cpuAdvance s 4) 5#5 (if (s.reg 16#5).toNat < (s.reg 15#5).toNat then 1#64 else 0#64)
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 112#64)) := rfl
private theorem cpuStep_i02 (s : CPU) :
    cpuStep s i02 = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 10#5 + 80#64)) := rfl
private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_i06 (s : CPU) :
    cpuStep s i06 = cpuPut (cpuAdvance s 4) 16#5 0x1dd000#64 := rfl
private theorem cpuStep_i0a (s : CPU) :
    cpuStep s i0a = cpuPut (cpuAdvance s 4) 16#5 (s.reg 16#5 + (0xd65#12 : BitVec 12).signExtend 64) := rfl
private theorem cpuStep_i0e (s : CPU) :
    cpuStep s i0e = cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 <<< 14) := rfl
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = cpuPut (cpuAdvance s 2) 5#5 0#64 := rfl
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 1#64) := rfl
private theorem cpuStep_i14 (s : CPU) :
    cpuStep s i14 = { s with pc := if s.reg 13#5 ≠ 0#64 then s.pc + 10#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 =
      { s with pc := if (s.reg 14#5).toNat < (s.reg 16#5).toNat then s.pc + 8#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_i1a (s : CPU) :
    cpuStep s i1a =
      cpuPut (cpuAdvance s 4) 5#5 (if (s.reg 16#5).toNat < (s.reg 15#5).toNat then 1#64 else 0#64) := rfl
private theorem cpuStep_i1e (s : CPU) :
    cpuStep s i1e = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) } := rfl
private theorem cpuStep_i22 (s : CPU) :
    cpuStep s i22 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_i24 (s : CPU) :
    cpuStep s i24 = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Address, Arithmetic, and Memory Helpers -/

private theorem ramWindow_8_of_pointwise {canRead : Addr → Nat → Bool}
    (hram : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (a : Nat) (hfit : Fits a 8)
    (hall : ∀ j < 8, canRead (addr a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow (addr a) 8 := by
  have h0 := hram _ (hall 0 (by omega))
  have h7 := hram _ (hall 7 (by omega))
  rw [BitVec.add_zero] at h0
  have ha7 : (addr a + BitVec.ofNat 64 7).toNat = (addr a).toNat + 7 := by
    rw [addr_add_nat a 7 (by unfold Fits at hfit; omega)]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a + 7 < 2 ^ 64)]
  have h72 := h7.2
  rw [ha7] at h72
  exact ⟨h0.1, by omega⟩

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

private theorem code_readValue_2 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 2 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]; rfl

private theorem code_readValue_4 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 4 ≤ bytes0.size) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord off := by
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

private theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    rw [hadd]
    exact h (j + 1) (by omega)

private theorem code_canReadSpan {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hwin : RAMWindow base fetchTextBytes)
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadd]
  have hno := hwin.noWrap
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  have hoj : off + j < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoj, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_mod2_zero {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base fetchTextBytes) (hoff : off < fetchTextBytes) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (hmod : off % 4 = 2)
    (hwin : RAMWindow base fetchTextBytes) (hoff : off < fetchTextBytes) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, hnat]
  have hm : (base.toNat + off) % 4 ≠ 0 := by omega
  exact decide_eq_false (by omega)

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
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

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem fits_exit_epoch (a : Args) (hfit : Fits a.validator 128) :
    Fits (a.validator + 112) 8 := by
  unfold Fits at hfit ⊢; omega

private theorem fits_eff_balance (a : Args) (hfit : Fits a.validator 128) :
    Fits (a.validator + 80) 8 := by
  unfold Fits at hfit ⊢; omega

private theorem within_exit_epoch (a : Args) (hfit : Fits a.validator 128) (j : Nat) (hj : j < 8) :
    Within a.validator 128 (addr (a.validator + 112) + BitVec.ofNat 64 j) := by
  have hfit' := fits_exit_epoch a hfit
  have hadd := addr_add_nat (a.validator + 112) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.validator + 112 + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_eff_balance (a : Args) (hfit : Fits a.validator 128) (j : Nat) (hj : j < 8) :
    Within a.validator 128 (addr (a.validator + 80) + BitVec.ofNat 64 j) := by
  have hfit' := fits_eff_balance a hfit
  have hadd := addr_add_nat (a.validator + 80) j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.validator + 80 + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_balance (a : Args) (hfit : Fits a.balance 8) (j : Nat) (hj : j < 8) :
    Within a.balance 8 (addr a.balance + BitVec.ofNat 64 j) := by
  have hadd := addr_add_nat a.balance j (by unfold Fits at hfit; omega)
  rw [hadd]
  have hlt : a.balance + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_out (a : Args) (hfit : Fits a.out 8) (j : Nat) (hj : j < 8) :
    Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
  have hadd := addr_add_nat a.out j (by unfold Fits at hfit; omega)
  rw [hadd]
  have hlt : a.out + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem u64At_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  have hread : ∀ n ≤ 8, ∀ off,
      (∀ j < n, m1 (addr (a + off + j)) = m2 (addr (a + off + j))) →
      readLE m1 (a + off) n = readLE m2 (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      rw [Nat.add_zero] at h0
      have hb : byteAt m1 (a + off) = byteAt m2 (a + off) := by
        change (⟨m1 (addr (a + off))⟩ : UInt8) = ⟨m2 (addr (a + off))⟩
        rw [h0]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have h' := hsub (j + 1) (by omega)
        rwa [show a + off + (j + 1) = a + (off + 1) + j by omega] at h')
      have hre : ∀ o, readLE m1 (a + off + 1) o = readLE m1 (a + (off + 1)) o := fun o => by
        rw [show a + off + 1 = a + (off + 1) by omega]
      have hre2 : ∀ o, readLE m2 (a + off + 1) o = readLE m2 (a + (off + 1)) o := fun o => by
        rw [show a + off + 1 = a + (off + 1) by omega]
      simp only [readLE, hb, hre, hre2, hrest]
  exact hread 8 (Nat.le_refl 8) 0 (fun j hj => by simpa using h j hj)

private theorem u64_add1_eq_zero_iff (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x + 1#64 = 0#64 ↔ x = 2 ^ 64 - 1 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, show (1 : Nat) % 2 ^ 64 = 1 from rfl, BitVec.toNat_zero] at ht
    omega
  · intro h
    subst h
    decide

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  funext p
  simp only [pubFilter]
  have hr2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, hpub.2.2.2.1, hr2]
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by
    simp [Contract.image, hpub.1, hpub.2.1]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

private theorem lp64d_preserved_ne {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧
    BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧
    BitVec.ofNat 5 r ≠ 16#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

/-! ## Single-Instruction Step Theorems -/

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (ha10 : s.reg 10#5 = addr a.validator)
    (hfit : Fits (a.validator + 112) 8) (hal : (a.validator + 112) % 8 = 0)
    (hwin : RAMWindow (addr (a.validator + 112)) 8)
    (hspan : canReadSpan canRead (addr (a.validator + 112)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i00) := by
  have hread2 : readValue s.mem s.pc 2 = 0x7934#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_00
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_L (.LOAD (112#12, .Regidx 10#5, .Regidx 13#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i00).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h112 : (112#12 : BitVec 12).signExtend 64 = 112#64 := by decide
  have hadd : s.reg 10#5 + (112#12 : BitVec 12).signExtend 64 = addr (a.validator + 112) := by
    rw [ha10, h112]
    exact addr_add_nat a.validator 112 (by unfold Fits at hfit; omega)
  have hal_a : (s.reg 10#5 + (112#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.validator + 112 < 2 ^ 64), hal]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 10#5 + 112#64))) := by
    have he := execute_LOAD8_RAM next s 10#5 13#5 112#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hadd ▸ hwin) hal_a (hadd ▸ hspan)
    simpa [exp, h112] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i00 exp 13#5 (read64Mem s.mem (s.reg 10#5 + 112#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x7934#16 hread2 (by decide) i00 (dec_00 m hboard) hret, hb', hag'⟩

private theorem step_02 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2)
    (ha10 : s.reg 10#5 = addr a.validator)
    (hfit : Fits (a.validator + 80) 8) (hal : (a.validator + 80) % 8 = 0)
    (hwin : RAMWindow (addr (a.validator + 80)) 8)
    (hspan : canReadSpan canRead (addr (a.validator + 80)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some i02) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i02) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6938#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_02
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal' => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal'; cases hal'
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal' => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal'; cases hal'
  let exp : instruction := .Make_instruction_L (.LOAD (80#12, .Regidx 10#5, .Regidx 14#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i02).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h80 : (80#12 : BitVec 12).signExtend 64 = 80#64 := by decide
  have hadd : s.reg 10#5 + (80#12 : BitVec 12).signExtend 64 = addr (a.validator + 80) := by
    rw [ha10, h80]
    exact addr_add_nat a.validator 80 (by unfold Fits at hfit; omega)
  have hal_a : (s.reg 10#5 + (80#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.validator + 80 < 2 ^ 64), hal]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (read64Mem s.mem (s.reg 10#5 + 80#64))) := by
    have he := execute_LOAD8_RAM next s 10#5 14#5 80#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hadd ▸ hwin) hal_a (hadd ▸ hspan)
    simpa [exp, h80] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i02 exp 14#5 (read64Mem s.mem (s.reg 10#5 + 80#64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6938#16 hread2 (by decide) i02 (dec_02 m hboard) hret, hb', hag'⟩

private theorem step_04 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4)
    (ha11 : s.reg 11#5 = addr a.balance)
    (hfit : Fits a.balance 8) (hal : a.balance % 8 = 0)
    (hwin : RAMWindow (addr a.balance) 8)
    (hspan : canReadSpan canRead (addr a.balance) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i04) := by
  have hread2 : readValue s.mem s.pc 2 = 0x619c#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_04
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 15#5, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i04).run next = .ok (.ExecuteAs exp) next := by
    simp [executeSupported, executeScalar, exp, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := by decide
  have hadd : s.reg 11#5 + (0#12 : BitVec 12).signExtend 64 = addr a.balance := by
    rw [ha11, h0, BitVec.add_zero]
  have hal_a : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.balance < 2 ^ 64), hal]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (read64Mem s.mem (s.reg 11#5))) := by
    have he := execute_LOAD8_RAM next s 11#5 15#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hadd ▸ hwin) hal_a (hadd ▸ hspan)
    simpa [exp, h0] using he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i04 exp 15#5 (read64Mem s.mem (s.reg 11#5)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x619c#16 hread2 (by decide) i04 (dec_04 m hboard) hret, hb', hag'⟩

private theorem step_06 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some i06) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i06) := by
  have hread4 : readValue s.mem s.pc 4 = 0x001dd837#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans lw_06
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported i06).run next = .ok (.Retire_Success ()) (writeGpr next 16#5 0x1dd000#64) := by
    simpa [i06, show ((0x001dd#20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 = 0x1dd000#64 from by decide] using
      exec_UTYPE_LUI next 0x001dd#20 16#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 i06 16#5 0x1dd000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x001dd837#32 hread4 hnrvc i06 (dec_06 m hboard) hret, hb', hag'⟩

private theorem step_0a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 10) :
    ∃ m', stepScalar.run m = .ok (some i0a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0a) := by
  have hread4 : readValue s.mem s.pc 4 = 0xd6580813#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans lw_0a
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported i0a).run next =
      .ok (.Retire_Success ()) (writeGpr next 16#5 (s.reg 16#5 + (0xd65#12 : BitVec 12).signExtend 64)) :=
    exec_ITYPE next s (hagree.regs.next pc') 0xd65#12 16#5 16#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr m s hagree hboard 4 i0a 16#5 (s.reg 16#5 + (0xd65#12 : BitVec 12).signExtend 64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0xd6580813#32 hread4 hnrvc i0a (dec_0a m hboard) hret, hb', hag'⟩

private theorem step_0e {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 14) :
    ∃ m', stepScalar.run m = .ok (some i0e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i0e) := by
  have hread2 : readValue s.mem s.pc 2 = 0x083a#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_0e
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (14#6, .Regidx 16#5, .Regidx 16#5, .SLLI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i0e).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 16#5 (s.reg 16#5 <<< 14)) := by
    simpa [exp] using exec_SHIFTIOP next s (hagree.regs.next pc') 14#6 16#5 16#5 .SLLI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i0e exp 16#5 (s.reg 16#5 <<< 14) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x083a#16 hread2 (by decide) i0e (dec_0e m hboard) hret, hb', hag'⟩

private theorem step_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 16) :
    ∃ m', stepScalar.run m = .ok (some i10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i10) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4281#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_10
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 5#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i10).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 5#5 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 5#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i10 exp 5#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4281#16 hread2 (by decide) i10 (dec_10 m hboard) hret, hb', hag'⟩

private theorem step_12 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 18) :
    ∃ m', stepScalar.run m = .ok (some i12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i12) := by
  have hread2 : readValue s.mem s.pc 2 = 0x0685#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_12
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_I (.ITYPE ((1#6).signExtend 12, .Regidx 13#5, .Regidx 13#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i12).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 13#5 (s.reg 13#5 + 1#64)) := by
    simpa [exp, show ((1#6 : BitVec 6).signExtend 12).signExtend 64 = (1#64 : Addr) from by decide] using
      exec_ITYPE next s (hagree.regs.next pc') ((1#6).signExtend 12) 13#5 13#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i12 exp 13#5 (s.reg 13#5 + 1#64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x0685#16 hread2 (by decide) i12 (dec_12 m hboard) hret, hb', hag'⟩

private theorem step_14 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m', stepScalar.run m = .ok (some i14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i14) := by
  have hread2 : readValue s.mem s.pc 2 = 0xe689#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_14
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let imm9 : BitVec 9 := 5#8 +++ 0#1
  let imm13 : BitVec 13 := imm9.signExtend 13
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, zreg, .Regidx 13#5, .BNE))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i14).run next = .ok (.ExecuteAs exp) next := rfl
  have himm_eq : imm13.signExtend 64 = 10#64 := by decide
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 13#5 ≠ 0#64) = true then setNextPC next (s.pc + 10#64) else next) := by
    have he := run_BTYPE_BNE next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 13#5 0#5 imm13 himm2 hmod2
    have h0 : s.reg 0#5 = 0#64 := rfl
    dsimp only [exp, zreg]; rw [h0, himm_eq] at he
    by_cases hc : s.reg 13#5 ≠ 0#64
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch_expanded m s hagree hboard 2 i14 exp (decide (s.reg 13#5 ≠ 0#64)) (s.pc + 10#64) hexp hexec
  have hstep := stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0xe689#16 hread2 (by decide) i14 (dec_14 m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 13#5 ≠ 0#64) = true then s.pc + 10#64 else pc' } = cpuStep s i14 := by
    dsimp only [cpuStep, i14, pc']
    by_cases hc : s.reg 13#5 ≠ 0#64 <;> simp [hc]
  rw [hcpu] at hag'
  exact ⟨m', hstep, hb', hag'⟩

private theorem step_16 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 22) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i16) := by
  have hread4 : readValue s.mem s.pc 4 = 0x01076463#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans lw_16
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have himm_eq : (8#13 : BitVec 13).signExtend 64 = 8#64 := by decide
  have himm2 : ((8#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec : (executeSupported i16).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 14#5).toNat < (s.reg 16#5).toNat) = true then setNextPC next (s.pc + 8#64) else next) := by
    have he := run_BTYPE_BLTU next s (hagree.regs.next pc')
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc')) 14#5 16#5 8#13 himm2 hmod2
    rw [himm_eq] at he
    by_cases hc : (s.reg 14#5).toNat < (s.reg 16#5).toNat
    · rw [ite_eq_left (by simp [hc])]; rw [ite_eq_left hc] at he; exact he
    · rw [ite_eq_right (by simp [hc])]; rw [ite_eq_right hc] at he; exact he
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_branch m s hagree hboard 4 i16 (decide ((s.reg 14#5).toNat < (s.reg 16#5).toNat)) (s.pc + 8#64) hexec
  have hstep := stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x01076463#32 hread4 hnrvc i16 (dec_16 m hboard) hret
  have hcpu : { s with pc := if decide ((s.reg 14#5).toNat < (s.reg 16#5).toNat) = true then s.pc + 8#64 else pc' } =
      cpuStep s i16 := by
    dsimp only [cpuStep, i16, pc']
    by_cases hc : (s.reg 14#5).toNat < (s.reg 16#5).toNat <;> simp [hc]
  rw [hcpu] at hag'
  exact ⟨m', hstep, hb', hag'⟩

private theorem step_1a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 26) :
    ∃ m', stepScalar.run m = .ok (some i1a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1a) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00f832b3#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans lw_1a
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by decide)
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  let v : Addr := if (s.reg 16#5).toNat < (s.reg 15#5).toNat then 1#64 else 0#64
  have hexec : (executeSupported i1a).run next = .ok (.Retire_Success ()) (writeGpr next 5#5 v) := by
    simpa [i1a, v] using exec_RTYPE next s (hagree.regs.next pc') 15#5 16#5 5#5 .SLTU
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 i1a 5#5 v hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00f832b3#32 hread4 hnrvc i1a (dec_1a m hboard) hret, hb', hag'⟩

private theorem step_1e {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 30)
    (ha12 : s.reg 12#5 = addr a.out)
    (hfit : Fits a.out 8) (hal : a.out % 8 = 0)
    (hwin : RAMWindow (addr a.out) 8) :
    ∃ m', stepScalar.run m = .ok (some i1e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1e) := by
  have hread4 : readValue s.mem s.pc 4 = 0x00563023#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans lw_1e
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by decide)]; decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by decide)
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have ha_eq : s.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
    rw [h0, BitVec.add_zero, ha12]
  have hal_a : (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha_eq]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.out < 2 ^ 64), hal]
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8 m s hagree hboard 5#5 12#5 0#12 (ha_eq ▸ hwin) hal_a
  simp only [h0, BitVec.add_zero] at hag'
  change StateAgrees canRead m' (cpuStep s i1e) at hag'
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00563023#32 hread4 hnrvc i1e (dec_1e m hboard) hret, hb', hag'⟩

private theorem step_22 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 34) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i22) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_22
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
      rw [hpc]; exact pc_align4_false hpl.2.1 (by decide) hpl.1 (by decide)
    rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported i22).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i22 exp 10#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) i22 (dec_22 m hboard) hret, hb', hag'⟩

private theorem step_24 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 36)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i24) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans lh_24
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported i24).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 i24
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) i24 (dec_24 m hboard) hret, hb', hag'⟩

private theorem dataBytes_append (e : Env) (w : Bool) (l₁ l₂ : List Event) :
    dataBytes e w (l₁ ++ l₂) = dataBytes e w l₁ ++ dataBytes e w l₂ := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (l₁ l₂ : List Event) :
    calls e (l₁ ++ l₂) = calls e l₁ ++ calls e l₂ := by
  simp [calls, List.filterMap_append]

private theorem holdsU64_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    HoldsU64 (store64Mem m (addr a) v) a v.toNat :=
  ⟨v.isLt, u64At_store64Mem m a v hfit⟩

/-! ## Store + Return Tail Execution (`sd t0, 0(a2)` → `c.li a0, 0` → `c.jr ra`) -/

private theorem tail_exec {canRead : Addr → Nat → Bool}
    (mMid : SailMachine) (sMid : CPU) (e : Env) (a : Args)
    (hb : ScalarBoard mMid) (hv : StateAgrees canRead mMid sMid)
    (hpl : CodePlaced e.base sMid.mem)
    (him : ∀ q, Within e.base.toNat fetchTextBytes q → canRead q 1 = true)
    (hpc : sMid.pc = e.base + BitVec.ofNat 64 30)
    (h12 : sMid.reg 12#5 = addr a.out)
    (hsp : sMid.reg 2#5 = e.cpu.reg 2#5)
    (h1 : sMid.reg 1#5 = e.cpu.reg 1#5)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (hpr : ∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hOutFit : Fits a.out 8) (hOutAl : a.out % 8 = 0)
    (hOutWin : RAMWindow (addr a.out) 8)
    (hOutNoImg : ∀ i < bytes0.size, ¬Within a.out 8 (e.base + BitVec.ofNat 64 i))
    (hMemIn : sMid.mem = e.cpu.mem) :
    ∃ fSail fCpu evs,
      SailWalk canRead mMid sMid fSail fCpu evs ∧
      evs.length = 3 ∧
      fCpu.reg 10#5 = 0#64 ∧
      fCpu.mem = store64Mem e.cpu.mem (addr a.out) (sMid.reg 5#5) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat = 0) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e evs = [] := by
  obtain ⟨m1, hs0, hb1, hv1⟩ :=
    step_1e mMid sMid e.base a hb hv hpl him hpc h12 hOutFit hOutAl hOutWin
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep sMid i1e := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 34 := by
    rw [hs1_def, cpuStep_i1e]; dsimp only [cpuAdvance]; rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = store64Mem e.cpu.mem (addr a.out) (sMid.reg 5#5) := by
    rw [hs1_def, cpuStep_i1e, h12, hMemIn]
  have hs1_pl : CodePlaced e.base s1.mem := by
    refine ⟨hpl.1, hpl.2.1, fun i hi => ?_⟩
    rw [hs1_mem]
    have hEq := store64Mem_outside e.cpu.mem a.out (sMid.reg 5#5) hOutFit
      (e.base + BitVec.ofNat 64 i) (hOutNoImg i hi)
    rw [hEq, ← hMemIn]
    exact hpl.2.2 i hi
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_def, cpuStep_i1e]; exact h1
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_def, cpuStep_i1e]; exact hsp
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_def, cpuStep_i1e]; exact hpr r hr
  obtain ⟨m2, hs1, hb2, hv2⟩ := step_22 m1 s1 e.base hb1 hv1 hs1_pl him hs1_pc
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 i22 := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 36 := by
    rw [hs2_def, cpuStep_i22, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_def, cpuStep_i22, cpuPut_mem, cpuAdvance_mem]
  have hs2_pl : CodePlaced e.base s2.mem := by rw [hs2_mem]; exact hs1_pl
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_def, cpuStep_i22, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_def, cpuStep_i22, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
  have hs2_10 : s2.reg 10#5 = 0#64 := by rw [hs2_def, cpuStep_i22, cpuPut_reg_eq _ (by decide)]
  have hs2_ra_even : (s2.reg 1#5).toNat % 2 = 0 := by rw [hs2_1]; exact hra_even
  obtain ⟨m3, hs2, _hb3, hv3⟩ := step_24 m2 s2 e.base hb2 hv2 hs2_pl him hs2_pc hs2_ra_even
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 i24 := ⟨_, rfl⟩
  rw [← hs3_def] at hv3
  let ev0 : Event := ⟨sMid.pc, sMid.reg 2#5, dataAccessesAt sMid i1e, none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i22, none⟩
  let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i24, none⟩
  have hwalk : SailWalk canRead mMid sMid m3 s3 [ev0, ev1, ev2] :=
    .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 (.last rfl hs2 hs3_def hv3))
  have hs3_pc : s3.pc = e.cpu.reg 1#5 := by
    rw [hs3_def, cpuStep_i24]; change s2.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5; rw [hs2_1]; exact mask1_eq_of_even _ hra_even
  have hs3_mem : s3.mem = store64Mem e.cpu.mem (addr a.out) (sMid.reg 5#5) := by
    rw [hs3_def, cpuStep_i24]; exact hs2_mem ▸ hs1_mem
  have hs3_10 : s3.reg 10#5 = 0#64 := by
    rw [hs3_def, cpuStep_i24]; exact hs2_10
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have ⟨h0, _, h10, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs3_def, cpuStep_i24]
    change s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
    rw [hs2_def, cpuStep_i22, cpuPut_reg_ne _ h0 h10, cpuAdvance_reg]
    exact hs1_pr r hr
  have hret : Returned e ⟨m3, s3⟩ := ⟨hs3_pc, fun r hr => hs3_pr r hr⟩
  have hsp0 : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0 := by rw [BitVec.sub_self]; decide
  have hsp_all : ∀ ev ∈ [ev0, ev1, ev2], (e.cpu.reg 2#5 - ev.sp).toNat = 0 := by
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · dsimp [ev0]; rw [hsp]; exact hsp0
    · dsimp [ev1]; rw [hs1_2]; exact hsp0
    · dsimp [ev2]; rw [hs2_2]; exact hsp0
  have hev0 : ev0 = ⟨sMid.pc, e.cpu.reg 2#5, [⟨true, addr a.out, 8⟩], none⟩ := by
    simp [ev0, dataAccessesAt, h12, hsp]
  have hev1 : ev1 = ⟨s1.pc, e.cpu.reg 2#5, [], none⟩ := by
    simp [ev1, dataAccessesAt, hs1_2]
  have hev2 : ev2 = ⟨s2.pc, e.cpu.reg 2#5, [], none⟩ := by
    simp [ev2, dataAccessesAt, hs2_2]
  have hrds : dataBytes e false [ev0, ev1, ev2] = [] := by
    simp [dataBytes, hev0, hev1, hev2]
  have hwrs : dataBytes e true [ev0, ev1, ev2] = ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) := by
    simp [dataBytes, hev0, hev1, hev2]; rfl
  have hcls : calls e [ev0, ev1, ev2] = [] := by
    simp [calls, hev0, hev1, hev2]
  exact ⟨m3, s3, [ev0, ev1, ev2], hwalk, rfl, hs3_10, hs3_mem, hret, hsp_all, hrds, hwrs, hcls⟩

/-! ## Prefix Execution (`0x00`..`0x14`) & Full Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (project e fCpu evs).reads =
        (((List.range 8).map fun j => addr (a.validator + 112) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr a.balance + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e fCpu evs).writes = ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).effects = [] ∧
      (project e fCpu evs).steps =
        if u64At m (a.validator + 112) = 2 ^ 64 - 1 then
          (if u64At m (a.validator + 80) < 32000000000 then 13 else 14)
        else 12 := by
  rcases hfix with ⟨htext, hentOff, hview, hboardEq, hplEq, himgREq, hexec⟩
  have hboardAll : ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1 := hboardEq ▸ hadm.board
  have hboard := hboardAll.1
  have hram1 := hboardAll.2
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hentOff, BitVec.add_zero]
  have hMem0 : e.cpu.mem = m := funext hadm.memory
  have hpl' : CodePlaced e.base e.cpu.mem := hplEq ▸ hadm.placed
  have himgR : ∀ q, Within e.base.toNat fetchTextBytes q → e.canRead q 1 = true := himgREq ▸ hadm.imageRead
  have ha0 : e.cpu.reg 10#5 = addr a.validator := by
    have h := hadm.argRegs 0 (by simp [argsList, IsEligibleForPartialWithdrawals.argsList])
    simpa [argsList, IsEligibleForPartialWithdrawals.argsList] using h
  have ha1 : e.cpu.reg 11#5 = addr a.balance := by
    have h := hadm.argRegs 1 (by simp [argsList, IsEligibleForPartialWithdrawals.argsList])
    simpa [argsList, IsEligibleForPartialWithdrawals.argsList] using h
  have ha2 : e.cpu.reg 12#5 = addr a.out := by
    have h := hadm.argRegs 2 (by simp [argsList, IsEligibleForPartialWithdrawals.argsList])
    simpa [argsList, IsEligibleForPartialWithdrawals.argsList] using h
  have hra_even : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  rcases hent with ⟨_hfk, hValAl, hValFit, hBalAl, hBalFit, hOutAl, hOutFit, hDisjVal, hDisjBal⟩
  have hExitFit : Fits (a.validator + 112) 8 := fits_exit_epoch a hValFit
  have hEffFit : Fits (a.validator + 80) 8 := fits_eff_balance a hValFit
  have hExitAl : (a.validator + 112) % 8 = 0 := by omega
  have hEffAl : (a.validator + 80) % 8 = 0 := by omega
  have hExitCan : ∀ j < 8, e.canRead (addr (a.validator + 112) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_exit_epoch a hValFit j hj))
  have hEffCan : ∀ j < 8, e.canRead (addr (a.validator + 80) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inl (within_eff_balance a hValFit j hj))
  have hBalCan : ∀ j < 8, e.canRead (addr a.balance + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hadm.readPerm _ (Or.inr (within_balance a hBalFit j hj))
  have hOutCan : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hadm.writePerm _ (within_out a hOutFit j hj)).1
  have hExitWin : RAMWindow (addr (a.validator + 112)) 8 :=
    ramWindow_8_of_pointwise hram1 (a.validator + 112) hExitFit hExitCan
  have hEffWin : RAMWindow (addr (a.validator + 80)) 8 :=
    ramWindow_8_of_pointwise hram1 (a.validator + 80) hEffFit hEffCan
  have hBalWin : RAMWindow (addr a.balance) 8 :=
    ramWindow_8_of_pointwise hram1 a.balance hBalFit hBalCan
  have hOutWin : RAMWindow (addr a.out) 8 :=
    ramWindow_8_of_pointwise hram1 a.out hOutFit hOutCan
  have hExitSpan : canReadSpan e.canRead (addr (a.validator + 112)) 8 = true :=
    canReadSpan_of_all _ 8 hExitCan
  have hEffSpan : canReadSpan e.canRead (addr (a.validator + 80)) 8 = true :=
    canReadSpan_of_all _ 8 hEffCan
  have hBalSpan : canReadSpan e.canRead (addr a.balance) 8 = true :=
    canReadSpan_of_all _ 8 hBalCan
  have hOutNoImg : ∀ i < bytes0.size, ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    have hnw := hadm.dataApart _ hw
    apply hnw
    unfold Contract.image Within
    have hbsize : bytes0.size = 38 := by decide
    have hft : fetchTextBytes = 40 := rfl
    have hno := hpl'.1.noWrap
    rw [hft] at hno
    have hi64 : i < 2 ^ 64 := by omega
    have hsum : e.base.toNat + i < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
    exact ⟨Nat.le_add_right _ _, by rw [htext]; omega⟩
  have hAgree : StateAgrees e.canRead e.sail e.cpu := hview ▸ hadm.view
  -- Step 0: 0x00 c.ld a3, 0x70(a0)
  obtain ⟨m1, hs0, hb1, hv1⟩ :=
    step_00 e.sail e.cpu e.base a hboard hAgree hpl' himgR hpc0 ha0 hExitFit hExitAl hExitWin hExitSpan
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_def] at hv1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuStep_i00, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def, cpuStep_i00, cpuPut_mem, cpuAdvance_mem]
  have hs1_pl : CodePlaced e.base s1.mem := by rw [hs1_mem]; exact hpl'
  have hs1_10 : s1.reg 10#5 = addr a.validator := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha0]
  have hs1_11 : s1.reg 11#5 = addr a.balance := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha1]
  have hs1_12 : s1.reg 12#5 = addr a.out := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, ha2]
  have hs1_13 : s1.reg 13#5 = BitVec.ofNat 64 (u64At m (a.validator + 112)) := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_eq _ (by decide), hMem0, ha0,
      addr_add_nat _ 112 (by unfold Fits at hExitFit; omega), read64Mem_eq_ofNat_u64At _ _ hExitFit]
  have hs1_1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
  have hs1_pr : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, h13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs1_def, cpuStep_i00, cpuPut_reg_ne _ h0 h13, cpuAdvance_reg]
  -- Step 1: 0x02 c.ld a4, 0x50(a0)
  obtain ⟨m2, hs1, hb2, hv2⟩ :=
    step_02 m1 s1 e.base a hb1 hv1 hs1_pl himgR hs1_pc hs1_10 hEffFit hEffAl hEffWin hEffSpan
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  rw [← hs2_def] at hv2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def, cpuStep_i02, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_def, cpuStep_i02, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_pl : CodePlaced e.base s2.mem := by rw [hs2_mem]; exact hpl'
  have hs2_11 : s2.reg 11#5 = addr a.balance := by
    rw [hs2_def, cpuStep_i02, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_11]
  have hs2_12 : s2.reg 12#5 = addr a.out := by
    rw [hs2_def, cpuStep_i02, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_12]
  have hs2_13 : s2.reg 13#5 = BitVec.ofNat 64 (u64At m (a.validator + 112)) := by
    rw [hs2_def, cpuStep_i02, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_13]
  have hs2_14 : s2.reg 14#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs2_def, cpuStep_i02, cpuPut_reg_eq _ (by decide), hs1_mem, hMem0, hs1_10,
      addr_add_nat _ 80 (by unfold Fits at hEffFit; omega), read64Mem_eq_ofNat_u64At _ _ hEffFit]
  have hs2_1 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_def, cpuStep_i02, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_1]
  have hs2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_def, cpuStep_i02, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs1_2]
  have hs2_pr : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, h14, _, _⟩ := lp64d_preserved_ne hr
    rw [hs2_def, cpuStep_i02, cpuPut_reg_ne _ h0 h14, cpuAdvance_reg]; exact hs1_pr r hr
  -- Step 2: 0x04 c.ld a5, 0x0(a1)
  obtain ⟨m3, hs2, hb3, hv3⟩ :=
    step_04 m2 s2 e.base a hb2 hv2 hs2_pl himgR hs2_pc hs2_11 hBalFit hBalAl hBalWin hBalSpan
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 i04 := ⟨_, rfl⟩
  rw [← hs3_def] at hv3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_def, cpuStep_i04, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_def, cpuStep_i04, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_pl : CodePlaced e.base s3.mem := by rw [hs3_mem]; exact hpl'
  have hs3_12 : s3.reg 12#5 = addr a.out := by
    rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_12]
  have hs3_13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m (a.validator + 112)) := by
    rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_13]
  have hs3_14 : s3.reg 14#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_14]
  have hs3_15 : s3.reg 15#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hs3_def, cpuStep_i04, cpuPut_reg_eq _ (by decide), hs2_mem, hMem0, hs2_11, read64Mem_eq_ofNat_u64At _ _ hBalFit]
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_1]
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs2_2]
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, h15, _⟩ := lp64d_preserved_ne hr
    rw [hs3_def, cpuStep_i04, cpuPut_reg_ne _ h0 h15, cpuAdvance_reg]; exact hs2_pr r hr
  -- Step 3: 0x06 lui a6, 0x1dd
  obtain ⟨m4, hs3, hb4, hv4⟩ := step_06 m3 s3 e.base hb3 hv3 hs3_pl himgR hs3_pc
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 i06 := ⟨_, rfl⟩
  rw [← hs4_def] at hv4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 10 := by
    rw [hs4_def, cpuStep_i06, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_def, cpuStep_i06, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_pl : CodePlaced e.base s4.mem := by rw [hs4_mem]; exact hpl'
  have hs4_12 : s4.reg 12#5 = addr a.out := by
    rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_12]
  have hs4_13 : s4.reg 13#5 = BitVec.ofNat 64 (u64At m (a.validator + 112)) := by
    rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_13]
  have hs4_14 : s4.reg 14#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_14]
  have hs4_15 : s4.reg 15#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_15]
  have hs4_16 : s4.reg 16#5 = 0x1dd000#64 := by
    rw [hs4_def, cpuStep_i06, cpuPut_reg_eq _ (by decide)]
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_1]
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs3_2]
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, _, h16⟩ := lp64d_preserved_ne hr
    rw [hs4_def, cpuStep_i06, cpuPut_reg_ne _ h0 h16, cpuAdvance_reg]; exact hs3_pr r hr
  -- Step 4: 0x0a addi a6, a6, -0x29b
  obtain ⟨m5, hs4, hb5, hv5⟩ := step_0a m4 s4 e.base hb4 hv4 hs4_pl himgR hs4_pc
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 i0a := ⟨_, rfl⟩
  rw [← hs5_def] at hv5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs5_def, cpuStep_i0a, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_def, cpuStep_i0a, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_pl : CodePlaced e.base s5.mem := by rw [hs5_mem]; exact hpl'
  have hs5_12 : s5.reg 12#5 = addr a.out := by
    rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_12]
  have hs5_13 : s5.reg 13#5 = BitVec.ofNat 64 (u64At m (a.validator + 112)) := by
    rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_13]
  have hs5_14 : s5.reg 14#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_14]
  have hs5_15 : s5.reg 15#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_15]
  have hs5_16 : s5.reg 16#5 = 0x1dd000#64 + (0xd65#12 : BitVec 12).signExtend 64 := by
    rw [hs5_def, cpuStep_i0a, cpuPut_reg_eq _ (by decide), hs4_16]
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_1]
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs4_2]
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, _, h16⟩ := lp64d_preserved_ne hr
    rw [hs5_def, cpuStep_i0a, cpuPut_reg_ne _ h0 h16, cpuAdvance_reg]; exact hs4_pr r hr
  -- Step 5: 0x0e c.slli a6, 14
  obtain ⟨m6, hs5, hb6, hv6⟩ := step_0e m5 s5 e.base hb5 hv5 hs5_pl himgR hs5_pc
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 i0e := ⟨_, rfl⟩
  rw [← hs6_def] at hv6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs6_def, cpuStep_i0e, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_def, cpuStep_i0e, cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hs6_pl : CodePlaced e.base s6.mem := by rw [hs6_mem]; exact hpl'
  have hs6_12 : s6.reg 12#5 = addr a.out := by
    rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_12]
  have hs6_13 : s6.reg 13#5 = BitVec.ofNat 64 (u64At m (a.validator + 112)) := by
    rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_13]
  have hs6_14 : s6.reg 14#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_14]
  have hs6_15 : s6.reg 15#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_15]
  have hs6_16 : s6.reg 16#5 = 32000000000#64 := by
    rw [hs6_def, cpuStep_i0e, cpuPut_reg_eq _ (by decide), hs5_16]; decide
  have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_1]
  have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs5_2]
  have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, _, _, _, h16⟩ := lp64d_preserved_ne hr
    rw [hs6_def, cpuStep_i0e, cpuPut_reg_ne _ h0 h16, cpuAdvance_reg]; exact hs5_pr r hr
  -- Step 6: 0x10 c.li t0, 0
  obtain ⟨m7, hs6, hb7, hv7⟩ := step_10 m6 s6 e.base hb6 hv6 hs6_pl himgR hs6_pc
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = cpuStep s6 i10 := ⟨_, rfl⟩
  rw [← hs7_def] at hv7
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs7_def, cpuStep_i10, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_def, cpuStep_i10, cpuPut_mem, cpuAdvance_mem, hs6_mem]
  have hs7_pl : CodePlaced e.base s7.mem := by rw [hs7_mem]; exact hpl'
  have hs7_5 : s7.reg 5#5 = 0#64 := by rw [hs7_def, cpuStep_i10, cpuPut_reg_eq _ (by decide)]
  have hs7_12 : s7.reg 12#5 = addr a.out := by
    rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_12]
  have hs7_13 : s7.reg 13#5 = BitVec.ofNat 64 (u64At m (a.validator + 112)) := by
    rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_13]
  have hs7_14 : s7.reg 14#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_14]
  have hs7_15 : s7.reg 15#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_15]
  have hs7_16 : s7.reg 16#5 = 32000000000#64 := by
    rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_16]
  have hs7_1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_1]
  have hs7_2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs6_2]
  have hs7_pr : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, h5, _, _, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs7_def, cpuStep_i10, cpuPut_reg_ne _ h0 h5, cpuAdvance_reg]; exact hs6_pr r hr
  -- Step 7: 0x12 c.addi a3, 1
  obtain ⟨m8, hs7, hb8, hv8⟩ := step_12 m7 s7 e.base hb7 hv7 hs7_pl himgR hs7_pc
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = cpuStep s7 i12 := ⟨_, rfl⟩
  rw [← hs8_def] at hv8
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs8_def, cpuStep_i12, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_def, cpuStep_i12, cpuPut_mem, cpuAdvance_mem, hs7_mem]
  have hs8_pl : CodePlaced e.base s8.mem := by rw [hs8_mem]; exact hpl'
  have hs8_5 : s8.reg 5#5 = 0#64 := by
    rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_5]
  have hs8_12 : s8.reg 12#5 = addr a.out := by
    rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_12]
  have hs8_13 : s8.reg 13#5 = BitVec.ofNat 64 (u64At m (a.validator + 112)) + 1#64 := by
    rw [hs8_def, cpuStep_i12, cpuPut_reg_eq _ (by decide), hs7_13]
  have hs8_14 : s8.reg 14#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_14]
  have hs8_15 : s8.reg 15#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_15]
  have hs8_16 : s8.reg 16#5 = 32000000000#64 := by
    rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_16]
  have hs8_1 : s8.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_1]
  have hs8_2 : s8.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs7_2]
  have hs8_pr : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨h0, _, _, h13, _, _, _⟩ := lp64d_preserved_ne hr
    rw [hs8_def, cpuStep_i12, cpuPut_reg_ne _ h0 h13, cpuAdvance_reg]; exact hs7_pr r hr
  -- Step 8: 0x14 c.bnez a3, +10
  obtain ⟨m9, hs8, hb9, hv9⟩ := step_14 m8 s8 e.base hb8 hv8 hs8_pl himgR hs8_pc
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = cpuStep s8 i14 := ⟨_, rfl⟩
  rw [← hs9_def] at hv9
  have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_def, cpuStep_i14]; exact hs8_mem
  have hs9_pl : CodePlaced e.base s9.mem := by rw [hs9_mem]; exact hpl'
  have hs9_5 : s9.reg 5#5 = 0#64 := by rw [hs9_def, cpuStep_i14]; exact hs8_5
  have hs9_12 : s9.reg 12#5 = addr a.out := by rw [hs9_def, cpuStep_i14]; exact hs8_12
  have hs9_14 : s9.reg 14#5 = BitVec.ofNat 64 (u64At m (a.validator + 80)) := by
    rw [hs9_def, cpuStep_i14]; exact hs8_14
  have hs9_15 : s9.reg 15#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    rw [hs9_def, cpuStep_i14]; exact hs8_15
  have hs9_16 : s9.reg 16#5 = 32000000000#64 := by
    rw [hs9_def, cpuStep_i14]; exact hs8_16
  have hs9_1 : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9_def, cpuStep_i14]; exact hs8_1
  have hs9_2 : s9.reg 2#5 = e.cpu.reg 2#5 := by rw [hs9_def, cpuStep_i14]; exact hs8_2
  have hs9_pr : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs9_def, cpuStep_i14]; exact hs8_pr r hr
  let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩
  let ev1 : Event := ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i02, none⟩
  let ev2 : Event := ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i04, none⟩
  let ev3 : Event := ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i06, none⟩
  let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i0a, none⟩
  let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i0e, none⟩
  let ev6 : Event := ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i10, none⟩
  let ev7 : Event := ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i12, none⟩
  let ev8 : Event := ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i14, none⟩
  let pfxEvs : List Event := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8]
  have hPfxSp : ∀ ev ∈ pfxEvs, (e.cpu.reg 2#5 - ev.sp).toNat = 0 := by
    have hsp0 : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0 := by rw [BitVec.sub_self]; decide
    intro ev hev
    simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsp0
    · dsimp [ev1]; rw [hs1_2]; exact hsp0
    · dsimp [ev2]; rw [hs2_2]; exact hsp0
    · dsimp [ev3]; rw [hs3_2]; exact hsp0
    · dsimp [ev4]; rw [hs4_2]; exact hsp0
    · dsimp [ev5]; rw [hs5_2]; exact hsp0
    · dsimp [ev6]; rw [hs6_2]; exact hsp0
    · dsimp [ev7]; rw [hs7_2]; exact hsp0
    · dsimp [ev8]; rw [hs8_2]; exact hsp0
  have hev0_acc : ev0.accesses = [⟨false, addr (a.validator + 112), 8⟩] := by
    simp [ev0, dataAccessesAt, ha0, addr_add_nat a.validator 112 (by unfold Fits at hExitFit; omega)]
  have hev1_acc : ev1.accesses = [⟨false, addr (a.validator + 80), 8⟩] := by
    simp [ev1, dataAccessesAt, hs1_10, addr_add_nat a.validator 80 (by unfold Fits at hEffFit; omega)]
  have hev2_acc : ev2.accesses = [⟨false, addr a.balance, 8⟩] := by
    simp [ev2, dataAccessesAt, hs2_11]
  have hev3_acc : ev3.accesses = [] := by simp [ev3, dataAccessesAt]
  have hev4_acc : ev4.accesses = [] := by simp [ev4, dataAccessesAt]
  have hev5_acc : ev5.accesses = [] := by simp [ev5, dataAccessesAt]
  have hev6_acc : ev6.accesses = [] := by simp [ev6, dataAccessesAt]
  have hev7_acc : ev7.accesses = [] := by simp [ev7, dataAccessesAt]
  have hev8_acc : ev8.accesses = [] := by simp [ev8, dataAccessesAt]
  have hPfxRds : dataBytes e false pfxEvs =
      (((List.range 8).map fun j => addr (a.validator + 112) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr a.balance + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    simp [pfxEvs, dataBytes, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc,
      hev7_acc, hev8_acc, List.filter_append, List.append_assoc]
    rfl
  have hPfxWrs : dataBytes e true pfxEvs = [] := by
    simp [pfxEvs, dataBytes, hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc,
      hev7_acc, hev8_acc]
  have hPfxCls : calls e pfxEvs = [] := by
    simp [pfxEvs, calls, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8]
  have hPfxWalk : ∀ {fSail fCpu tailEvs},
      SailWalk e.canRead m9 s9 fSail fCpu tailEvs →
      SailWalk e.canRead e.sail e.cpu fSail fCpu (pfxEvs ++ tailEvs) := fun htail =>
    .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 (.step rfl hs2 hs3_def hv3
      (.step rfl hs3 hs4_def hv4 (.step rfl hs4 hs5_def hv5 (.step rfl hs5 hs6_def hv6
        (.step rfl hs6 hs7_def hv7 (.step rfl hs7 hs8_def hv8
          (.step rfl hs8 hs9_def hv9 htail))))))))
  have hsp0_le : (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat ≤ 0 := by rw [BitVec.sub_self]; decide
  have hExitAdd : (s8.reg 13#5 = 0#64) ↔ (u64At m (a.validator + 112) = 2 ^ 64 - 1) := by
    rw [hs8_13]; exact u64_add1_eq_zero_iff _ (Lantern.Reference.IsEligibleForPartialWithdrawals.u64At_lt m _)
  have hltEff : u64At m (a.validator + 80) < 2 ^ 64 := Lantern.Reference.IsEligibleForPartialWithdrawals.u64At_lt m _
  have hltBal : u64At m a.balance < 2 ^ 64 := Lantern.Reference.IsEligibleForPartialWithdrawals.u64At_lt m _
  have h32g_toNat : (32000000000#64 : Addr).toNat = 32000000000 := by decide
  by_cases hExit : u64At m (a.validator + 112) = 2 ^ 64 - 1
  · -- Branch: exit_epoch = FAR_FUTURE_EPOCH -> fall through to 0x16
    have hs8_13_eq : s8.reg 13#5 = 0#64 := hExitAdd.mpr hExit
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 22 := by
      rw [hs9_def, cpuStep_i14, ite_eq_right (fun h => h hs8_13_eq)]
      dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    -- Step 9: 0x16 bltu a4, a6, +8
    obtain ⟨m10, hs9, hb10, hv10⟩ := step_16 m9 s9 e.base hb9 hv9 hs9_pl himgR hs9_pc
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = cpuStep s9 i16 := ⟨_, rfl⟩
    rw [← hs10_def] at hv10
    have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_def, cpuStep_i16]; exact hs9_mem
    have hs10_pl : CodePlaced e.base s10.mem := by rw [hs10_mem]; exact hpl'
    have hs10_5 : s10.reg 5#5 = 0#64 := by rw [hs10_def, cpuStep_i16]; exact hs9_5
    have hs10_12 : s10.reg 12#5 = addr a.out := by rw [hs10_def, cpuStep_i16]; exact hs9_12
    have hs10_15 : s10.reg 15#5 = BitVec.ofNat 64 (u64At m a.balance) := by
      rw [hs10_def, cpuStep_i16]; exact hs9_15
    have hs10_16 : s10.reg 16#5 = 32000000000#64 := by rw [hs10_def, cpuStep_i16]; exact hs9_16
    have hs10_1 : s10.reg 1#5 = e.cpu.reg 1#5 := by rw [hs10_def, cpuStep_i16]; exact hs9_1
    have hs10_2 : s10.reg 2#5 = e.cpu.reg 2#5 := by rw [hs10_def, cpuStep_i16]; exact hs9_2
    have hs10_pr : ∀ r ∈ lp64dPreservedRegs, s10.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs10_def, cpuStep_i16]; exact hs9_pr r hr
    let ev9 : Event := ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i16, none⟩
    have hev9_acc : ev9.accesses = [] := by simp [ev9, dataAccessesAt]
    have hCmpEff : ((s9.reg 14#5).toNat < (s9.reg 16#5).toNat) ↔ u64At m (a.validator + 80) < 32000000000 := by
      rw [hs9_14, hs9_16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltEff, h32g_toNat]
    by_cases hEffSmall : u64At m (a.validator + 80) < 32000000000
    · -- Subbranch 2: effective_balance < MIN_ACTIVATION_BALANCE -> jump to 0x1e, write 0 (13 steps)
      have hBltTaken : (s9.reg 14#5).toNat < (s9.reg 16#5).toNat := hCmpEff.mpr hEffSmall
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 30 := by
        rw [hs10_def, cpuStep_i16, ite_eq_left hBltTaken, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      obtain ⟨fSail, fCpu, tailEvs, hTailWalk, hTailLen, hTail10, hTailMem, hTailRet, hTailSp,
          hTailRds, hTailWrs, hTailCls⟩ :=
        tail_exec m10 s10 e a hb10 hv10 hs10_pl himgR hs10_pc hs10_12 hs10_2 hs10_1 hra_even hs10_pr
          hOutFit hOutAl hOutWin hOutNoImg hs10_mem
      let allEvs := pfxEvs ++ [ev9] ++ tailEvs
      have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
        simpa [allEvs, List.append_assoc] using hPfxWalk (.step rfl hs9 hs10_def hv10 hTailWalk)
      have hRds : (project e fCpu allEvs).reads =
          (((List.range 8).map fun j => addr (a.validator + 112) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr a.balance + BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false ((pfxEvs ++ [ev9]) ++ tailEvs) = _
        rw [dataBytes_append, dataBytes_append, hPfxRds, hTailRds, List.append_nil]
        simp [dataBytes, hev9_acc]
      have hWrs : (project e fCpu allEvs).writes = ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true ((pfxEvs ++ [ev9]) ++ tailEvs) = _
        rw [dataBytes_append, dataBytes_append, hPfxWrs, hTailWrs]
        simp [dataBytes, hev9_acc]
      have hCls : (project e fCpu allEvs).calls = [] := by
        change calls e ((pfxEvs ++ [ev9]) ++ tailEvs) = []
        rw [calls_append, calls_append, hPfxCls, hTailCls]
        simp [calls, ev9]
      have hEligFalse : eligibleBool m a = false := by
        rw [eligibleBool_eq]
        have hf : decide (32000000000 ≤ u64At m (a.validator + 80)) = false := decide_eq_false (by omega)
        simp [hf]
      have hOutVal : HoldsU64 fCpu.mem a.out 0 := by
        rw [hTailMem, hMem0, hs10_5]; exact holdsU64_store64Mem m a.out 0#64 hOutFit
      refine ⟨fSail, fCpu, allEvs, hWalk, ?_, hTailRet, hRds, hWrs, hCls, rfl, ?_⟩
      · refine
          { result := ?_
            reads := fun q hq => by
              change q ∈ (project e fCpu allEvs).reads at hq
              rw [hRds] at hq
              have hq' := (List.mem_filter.mp hq).1
              simp only [List.mem_append, List.mem_map, List.mem_range] at hq'
              rcases hq' with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
              · exact Or.inl (Or.inl (within_exit_epoch a hValFit j hj))
              · exact Or.inl (Or.inl (within_eff_balance a hValFit j hj))
              · exact Or.inl (Or.inr (within_balance a hBalFit j hj))
            writes := fun q hq => by
              change q ∈ (project e fCpu allEvs).writes at hq
              rw [hWrs] at hq
              have hq' := (List.mem_filter.mp hq).1
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq'
              exact Or.inl (within_out a hOutFit j (List.mem_range.mp hj))
            unchanged := fun p hnw _ _ => by
              change fCpu.mem p = m p
              rw [hTailMem, hMem0]
              exact store64Mem_outside m a.out (s10.reg 5#5) hOutFit p hnw
            rollback := fun hst _ => absurd (by simp [project, hTail10] : (project e fCpu allEvs).status = 0) hst
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by rw [hCls] at hc; simp at hc
            stack := by
              dsimp only [project, spec, IsEligibleForPartialWithdrawals.spec]
              exact stackUse_le_of_all e allEvs 0 fun ev hev => by
                simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
                rcases hev with (hev | rfl) | hev
                · exact Nat.le_of_eq (hPfxSp ev hev)
                · dsimp [ev9]; rw [hs9_2]; exact hsp0_le
                · exact Nat.le_of_eq (hTailSp ev hev)
            steps := by change allEvs.length ≤ stepBound m a; simp [allEvs, pfxEvs, hTailLen, stepBound]
            effects := rfl }
        refine ⟨by simp [project, hTail10]; rfl, ?_⟩
        simpa [project, hEligFalse] using hOutVal
      · simp [hExit, hEffSmall, allEvs, pfxEvs, hTailLen, project]
    · -- Subbranch 3: effective_balance ≥ MIN_ACTIVATION_BALANCE -> fall through to 0x1a (14 steps)
      have hBltNot : ¬((s9.reg 14#5).toNat < (s9.reg 16#5).toNat) := mt hCmpEff.mp hEffSmall
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 26 := by
        rw [hs10_def, cpuStep_i16, ite_eq_right hBltNot]
        dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      -- Step 10: 0x1a sltu t0, a6, a5
      obtain ⟨m11, hs10, hb11, hv11⟩ := step_1a m10 s10 e.base hb10 hv10 hs10_pl himgR hs10_pc
      obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = cpuStep s10 i1a := ⟨_, rfl⟩
      rw [← hs11_def] at hv11
      have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 30 := by
        rw [hs11_def, cpuStep_i1a, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11_def, cpuStep_i1a, cpuPut_mem, cpuAdvance_mem, hs10_mem]
      have hs11_pl : CodePlaced e.base s11.mem := by rw [hs11_mem]; exact hpl'
      have hs11_12 : s11.reg 12#5 = addr a.out := by
        rw [hs11_def, cpuStep_i1a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_12]
      have hs11_1 : s11.reg 1#5 = e.cpu.reg 1#5 := by
        rw [hs11_def, cpuStep_i1a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_1]
      have hs11_2 : s11.reg 2#5 = e.cpu.reg 2#5 := by
        rw [hs11_def, cpuStep_i1a, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg, hs10_2]
      have hs11_pr : ∀ r ∈ lp64dPreservedRegs, s11.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; have ⟨h0, h5, _, _, _, _, _⟩ := lp64d_preserved_ne hr
        rw [hs11_def, cpuStep_i1a, cpuPut_reg_ne _ h0 h5, cpuAdvance_reg]; exact hs10_pr r hr
      have hs11_5 : s11.reg 5#5 = if 32000000000 < u64At m a.balance then 1#64 else 0#64 := by
        rw [hs11_def, cpuStep_i1a, cpuPut_reg_eq _ (by decide), hs10_16, hs10_15,
          h32g_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltBal]
      let ev10 : Event := ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i1a, none⟩
      have hev10_acc : ev10.accesses = [] := by simp [ev10, dataAccessesAt]
      obtain ⟨fSail, fCpu, tailEvs, hTailWalk, hTailLen, hTail10, hTailMem, hTailRet, hTailSp,
          hTailRds, hTailWrs, hTailCls⟩ :=
        tail_exec m11 s11 e a hb11 hv11 hs11_pl himgR hs11_pc hs11_12 hs11_2 hs11_1 hra_even hs11_pr
          hOutFit hOutAl hOutWin hOutNoImg hs11_mem
      let allEvs := pfxEvs ++ [ev9, ev10] ++ tailEvs
      have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := by
        simpa [allEvs, List.append_assoc] using
          hPfxWalk (.step rfl hs9 hs10_def hv10 (.step rfl hs10 hs11_def hv11 hTailWalk))
      have hRds : (project e fCpu allEvs).reads =
          (((List.range 8).map fun j => addr (a.validator + 112) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr a.balance + BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false ((pfxEvs ++ [ev9, ev10]) ++ tailEvs) = _
        rw [dataBytes_append, dataBytes_append, hPfxRds, hTailRds, List.append_nil]
        simp [dataBytes, hev9_acc, hev10_acc]
      have hWrs : (project e fCpu allEvs).writes = ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true ((pfxEvs ++ [ev9, ev10]) ++ tailEvs) = _
        rw [dataBytes_append, dataBytes_append, hPfxWrs, hTailWrs]
        simp [dataBytes, hev9_acc, hev10_acc]
      have hCls : (project e fCpu allEvs).calls = [] := by
        change calls e ((pfxEvs ++ [ev9, ev10]) ++ tailEvs) = []
        rw [calls_append, calls_append, hPfxCls, hTailCls]
        simp [calls, ev9, ev10]
      have hEligEq : eligibleBool m a = decide (32000000000 < u64At m a.balance) := by
        rw [eligibleBool_eq]
        have h1 : decide (u64At m (a.validator + 112) = 2 ^ 64 - 1) = true := decide_eq_true hExit
        have h2 : decide (32000000000 ≤ u64At m (a.validator + 80)) = true := decide_eq_true (by omega)
        simp [h1, h2]
      have hOutVal : HoldsU64 fCpu.mem a.out (if eligibleBool m a then 1 else 0) := by
        rw [hTailMem, hMem0, hs11_5, hEligEq]
        by_cases hbal : 32000000000 < u64At m a.balance
        · simp only [hbal, ↓reduceIte, decide_true]
          exact holdsU64_store64Mem m a.out 1#64 hOutFit
        · simp only [hbal, ↓reduceIte, decide_false, Bool.false_eq_true]
          exact holdsU64_store64Mem m a.out 0#64 hOutFit
      refine ⟨fSail, fCpu, allEvs, hWalk, ?_, hTailRet, hRds, hWrs, hCls, rfl, ?_⟩
      · refine
          { result := ?_
            reads := fun q hq => by
              change q ∈ (project e fCpu allEvs).reads at hq
              rw [hRds] at hq
              have hq' := (List.mem_filter.mp hq).1
              simp only [List.mem_append, List.mem_map, List.mem_range] at hq'
              rcases hq' with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
              · exact Or.inl (Or.inl (within_exit_epoch a hValFit j hj))
              · exact Or.inl (Or.inl (within_eff_balance a hValFit j hj))
              · exact Or.inl (Or.inr (within_balance a hBalFit j hj))
            writes := fun q hq => by
              change q ∈ (project e fCpu allEvs).writes at hq
              rw [hWrs] at hq
              have hq' := (List.mem_filter.mp hq).1
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq'
              exact Or.inl (within_out a hOutFit j (List.mem_range.mp hj))
            unchanged := fun p hnw _ _ => by
              change fCpu.mem p = m p
              rw [hTailMem, hMem0]
              exact store64Mem_outside m a.out (s11.reg 5#5) hOutFit p hnw
            rollback := fun hst _ => absurd (by simp [project, hTail10] : (project e fCpu allEvs).status = 0) hst
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by rw [hCls] at hc; simp at hc
            stack := by
              dsimp only [project, spec, IsEligibleForPartialWithdrawals.spec]
              exact stackUse_le_of_all e allEvs 0 fun ev hev => by
                simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
                rcases hev with (hev | (rfl | rfl)) | hev
                · exact Nat.le_of_eq (hPfxSp ev hev)
                · dsimp [ev9]; rw [hs9_2]; exact hsp0_le
                · dsimp [ev10]; rw [hs10_2]; exact hsp0_le
                · exact Nat.le_of_eq (hTailSp ev hev)
            steps := by change allEvs.length ≤ stepBound m a; simp [allEvs, pfxEvs, hTailLen, stepBound]
            effects := rfl }
        exact ⟨by simp [project, hTail10]; rfl, by simpa [project] using hOutVal⟩
      · simp [hExit, hEffSmall, allEvs, pfxEvs, hTailLen, project]
  · -- Branch 1: exit_epoch ≠ FAR_FUTURE_EPOCH -> jump to 0x1e, write 0 (12 steps)
    have hs8_13_ne : s8.reg 13#5 ≠ 0#64 := mt hExitAdd.mp hExit
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 30 := by
      rw [hs9_def, cpuStep_i14, ite_eq_left hs8_13_ne, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨fSail, fCpu, tailEvs, hTailWalk, hTailLen, hTail10, hTailMem, hTailRet, hTailSp,
        hTailRds, hTailWrs, hTailCls⟩ :=
      tail_exec m9 s9 e a hb9 hv9 hs9_pl himgR hs9_pc hs9_12 hs9_2 hs9_1 hra_even hs9_pr
        hOutFit hOutAl hOutWin hOutNoImg hs9_mem
    let allEvs := pfxEvs ++ tailEvs
    have hWalk : SailWalk e.canRead e.sail e.cpu fSail fCpu allEvs := hPfxWalk hTailWalk
    have hRds : (project e fCpu allEvs).reads =
        (((List.range 8).map fun j => addr (a.validator + 112) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr (a.validator + 80) + BitVec.ofNat 64 j) ++ ((List.range 8).map fun j => addr a.balance + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      change dataBytes e false (pfxEvs ++ tailEvs) = _
      rw [dataBytes_append, hPfxRds, hTailRds, List.append_nil]
    have hWrs : (project e fCpu allEvs).writes = ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) := by
      change dataBytes e true (pfxEvs ++ tailEvs) = _
      rw [dataBytes_append, hPfxWrs, hTailWrs, List.nil_append]
    have hCls : (project e fCpu allEvs).calls = [] := by
      change calls e (pfxEvs ++ tailEvs) = []
      rw [calls_append, hPfxCls, hTailCls, List.nil_append]
    have hEligFalse : eligibleBool m a = false := by
      rw [eligibleBool_eq]
      have hf : decide (u64At m (a.validator + 112) = 2 ^ 64 - 1) = false := decide_eq_false hExit
      simp [hf]
    have hOutVal : HoldsU64 fCpu.mem a.out 0 := by
      rw [hTailMem, hMem0, hs9_5]; exact holdsU64_store64Mem m a.out 0#64 hOutFit
    refine ⟨fSail, fCpu, allEvs, hWalk, ?_, hTailRet, hRds, hWrs, hCls, rfl, ?_⟩
    · refine
        { result := ?_
          reads := fun q hq => by
            change q ∈ (project e fCpu allEvs).reads at hq
            rw [hRds] at hq
            have hq' := (List.mem_filter.mp hq).1
            simp only [List.mem_append, List.mem_map, List.mem_range] at hq'
            rcases hq' with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · exact Or.inl (Or.inl (within_exit_epoch a hValFit j hj))
            · exact Or.inl (Or.inl (within_eff_balance a hValFit j hj))
            · exact Or.inl (Or.inr (within_balance a hBalFit j hj))
          writes := fun q hq => by
            change q ∈ (project e fCpu allEvs).writes at hq
            rw [hWrs] at hq
            have hq' := (List.mem_filter.mp hq).1
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq'
            exact Or.inl (within_out a hOutFit j (List.mem_range.mp hj))
          unchanged := fun p hnw _ _ => by
            change fCpu.mem p = m p
            rw [hTailMem, hMem0]
            exact store64Mem_outside m a.out (s9.reg 5#5) hOutFit p hnw
          rollback := fun hst _ => absurd (by simp [project, hTail10] : (project e fCpu allEvs).status = 0) hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by rw [hCls] at hc; simp at hc
          stack := by
            dsimp only [project, spec, IsEligibleForPartialWithdrawals.spec]
            exact stackUse_le_of_all e allEvs 0 fun ev hev => by
              simp only [allEvs, List.mem_append] at hev
              rcases hev with hev | hev
              · exact Nat.le_of_eq (hPfxSp ev hev)
              · exact Nat.le_of_eq (hTailSp ev hev)
          steps := by change allEvs.length ≤ stepBound m a; simp [allEvs, pfxEvs, hTailLen, stepBound]
          effects := rfl }
      refine ⟨by simp [project, hTail10]; rfl, ?_⟩
      simpa [project, hEligFalse] using hOutVal
    · simp [hExit, allEvs, pfxEvs, hTailLen, project]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _hr, _hw, _hc, _he, _hs⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hfix.2.2.2.2.2.2] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj, ← hcpu]
    refine ⟨hguar, ?_⟩
    rcases f' with ⟨fSail', fCpu'⟩; dsimp at hcpu; subst hcpu; exact hret

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  rw [hfix1.2.2.2.2.2.2] at hw1'
  rw [hfix2.2.2.2.2.2.2] at hw2'
  obtain ⟨f1S, f1C, evs1, hwalk1, _hg1, _hr1, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2S, f2C, evs2, hwalk2, _hg2, _hr2, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, hcpu1, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨rfl, hcpu2, rfl⟩ := SailWalk.unique hwalk2 hw2'
  have hExitEq : u64At m₁ (a.validator + 112) = u64At m₂ (a.validator + 112) := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_exit_epoch a hent1.2.2.1 j hj
    have hadd : addr (a.validator + 112) + BitVec.ofNat 64 j = addr (a.validator + 112 + j) :=
      addr_add_nat _ j (by have := fits_exit_epoch a hent1.2.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inl hw) (by dsimp [spec]; exact not_false)
  have hEffEq : u64At m₁ (a.validator + 80) = u64At m₂ (a.validator + 80) := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_eff_balance a hent1.2.2.1 j hj
    have hadd : addr (a.validator + 80) + BitVec.ofNat 64 j = addr (a.validator + 80 + j) :=
      addr_add_nat _ j (by have := fits_eff_balance a hent1.2.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inl hw) (by dsimp [spec]; exact not_false)
  have hpfEq : pubFilter e₁ = pubFilter e₂ := pubFilter_eq hpub
  rw [← hcpu1, ← hcpu2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrds1, hrds2, hpfEq]
  · rw [hwrs1, hwrs2, hpfEq]
  · rw [hcls1, hcls2]
  · rw [heff1, heff2]
  · rw [hstp1, hstp2, hExitEq, hEffEq]

/-! ### Non-Vacuity Witness -/

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x80010000#64
private def wRa : Addr := 0x80002000#64

private def wArgs : Args where
  preset := .mainnet
  fork := .electra
  validator := 0x80020000
  balance := 0x80030000
  out := 0x80040000

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + bytes0.size then
    linkedByte (p.toNat - 0x80001000)
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte (k - base)) else m.get? k
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode]
    change ((insertCode m base n).insert (base + n) (linkedByte n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte n) else (insertCode m base n).get? k) = _
    rw [insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n).get? k =
      if base ≤ k ∧ k < base + n then some 0#8 else m.get? k
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros]
    change ((insertZeros m base n).insert (base + n) 0#8)[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some 0#8 else (insertZeros m base n).get? k) = _
    rw [insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  (n == 1) && (decide (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + fetchTextBytes) ||
    decide (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 128) ||
    decide (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) ||
    decide (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8))

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  (n == 1) && decide (0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8)

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  let m0 : Std.ExtHashMap Nat (BitVec 8) := ∅
  let m1 := insertCode m0 0x80001000 bytes0.size
  let m2 := insertZeros m1 (0x80001000 + bytes0.size) 2
  let m3 := insertZeros m2 0x80020000 128
  let m4 := insertZeros m3 0x80030000 8
  insertZeros m4 0x80040000 8

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hp
  dsimp only [wInitMem, wRefMem]
  have hbsize : bytes0.size = 38 := by decide
  have hft : fetchTextBytes = 40 := rfl
  rw [insertZeros_get, insertZeros_get, insertZeros_get, insertZeros_get, insertCode_get]
  simp only [hbsize, hft] at hp ⊢
  rcases hp with ((hp | hp) | hp) | hp
  · have hno4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
    have hno3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
    have hno2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 128) := by omega
    rw [ite_eq_right hno4, ite_eq_right hno3, ite_eq_right hno2]
    by_cases h38 : p.toNat < 0x80001000 + 38
    · have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 38 := ⟨hp.1, h38⟩
      have hnoPad : ¬(0x80001000 + 38 ≤ p.toNat ∧ p.toNat < 0x80001000 + 38 + 2) := by omega
      rw [ite_eq_right hnoPad, ite_eq_left hc, ite_eq_left hc]
    · have hcPad : 0x80001000 + 38 ≤ p.toNat ∧ p.toNat < 0x80001000 + 38 + 2 := by omega
      have hnoC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 38) := by omega
      rw [ite_eq_left hcPad, ite_eq_right hnoC]
  · have hno4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
    have hno3 : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by omega
    have hnoC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 38) := by omega
    rw [ite_eq_right hno4, ite_eq_right hno3, ite_eq_left hp, ite_eq_right hnoC]
  · have hno4 : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 8) := by omega
    have hnoC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 38) := by omega
    rw [ite_eq_right hno4, ite_eq_left hp, ite_eq_right hnoC]
  · have hnoC : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 38) := by omega
    rw [ite_eq_left hp, ite_eq_right hnoC]

private def wRegFn : Reg → Addr
  | 1#5 => wRa
  | 2#5 => wSp
  | 10#5 => addr wArgs.validator
  | 11#5 => addr wArgs.balance
  | 12#5 => addr wArgs.out
  | _ => 0#64

private def wCPU : CPU where
  pc := wBase
  regs := wRegFn
  mem := wRefMem

private def wSail : SailMachine :=
  scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := bytes0.size
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wCanRead wSail wCPU
  board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
  placed := CodePlaced wBase wCPU.mem
  imageRead := ∀ q, Within wBase.toNat fetchTextBytes q → wCanRead q 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardS : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRamAll : ∀ q, wCanRead q 1 = true → RAMWindow q 1 := fun q hq => by
    simp only [wCanRead, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq
    dsimp only [fetchTextBytes] at hq
    rcases hq with ((hq | hq) | hq) | hq <;> exact ⟨by omega, by omega⟩
  have hBoardW : ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1 := ⟨hBoardS, hRamAll⟩
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : CodePlaced wBase wCPU.mem := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hbsize : bytes0.size = 38 := by decide
    have hi38 : i < 38 := hbsize ▸ hi
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + bytes0.size := by omega
    rw [hBaseN, ite_eq_left hRange, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ q, Within wBase.toNat fetchTextBytes q → wCanRead q 1 = true := by
    intro q hq
    unfold Within at hq
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hq
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl hq))
  have hFixW : fixEnv wEnv := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hEntry : spec.entry wRefMem wArgs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [isSupportedFork, wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · simp [wArgs]
    · unfold Fits; simp [wArgs]
    · unfold Apart; simp [wArgs]
    · unfold Apart; simp [wArgs]
  refine ⟨wEnv, wRefMem, wArgs, hEntry, hFixW, ?_⟩
  refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
    by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [argsList, IsEligibleForPartialWithdrawals.argsList, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, IsEligibleForPartialWithdrawals.argsList, wArgs]
  · intro x hx
    simp only [argsList, IsEligibleForPartialWithdrawals.argsList, wArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp hImg
    change Within wArgs.out 8 p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    unfold Contract.image Within at hImg
    have hwb : wBase.toNat = 0x80001000 := by decide
    have hbsize : bytes0.size = 38 := by decide
    dsimp only [wEnv] at hImg
    rw [hwb, hbsize] at hImg
    omega
  · intro p hp
    exfalso
    simp only [Contract.stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
    omega
  · intro p hp
    simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    change Within wArgs.validator 128 p ∨ Within wArgs.balance 8 p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    rcases hp with hp | hp
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hp)
  · intro p hp
    change Within wArgs.out 8 p at hp
    unfold Within at hp
    simp only [wArgs] at hp
    refine ⟨?_, ?_⟩
    · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr hp
    · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact hp

end Witness

end Lantern.RISCV64.lantern_is_eligible_for_partial_withdrawals

end
