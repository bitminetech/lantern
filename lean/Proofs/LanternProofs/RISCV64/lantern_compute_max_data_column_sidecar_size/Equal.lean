import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_max_data_column_sidecar_sizeImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ComputeMaxDataColumnSidecarSize

/-!
Formal verification of `lantern_compute_max_data_column_sidecar_size` on RISC-V
(`RV64GC`, LP64D) against `Lantern.Reference.ComputeMaxDataColumnSidecarSize.spec`,
executing on the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) over
`bytes0` (72 bytes) with local branch/jump relocations resolved.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_compute_max_data_column_sidecar_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_max_data_column_sidecar_size
open Lantern.Reference
open Lantern.Reference.ComputeMaxDataColumnSidecarSize
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

/-! ### Specification Interface & Linked Text Image -/

def argsList (a : Args) : List Nat :=
  ComputeMaxDataColumnSidecarSize.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 240

def linkedByte (i : Nat) : BitVec 8 :=
  if i = 0x0a then 0x63#8
  else if i = 0x0b then 0xf3#8
  else if i = 0x0c then 0xd2#8
  else if i = 0x0d then 0x00#8
  else if i = 0x14 then 0x89#8
  else if i = 0x15 then 0xca#8
  else if i = 0x1e then 0xe3#8
  else if i = 0x1f then 0x7b#8
  else if i = 0x20 then 0xe6#8
  else if i = 0x21 then 0xfe#8
  else if i = 0x24 then 0xc5#8
  else if i = 0x25 then 0xbf#8
  else if i = 0x30 then 0x11#8
  else if i = 0x31 then 0xeb#8
  else if i = 0x3a then 0x63#8
  else if i = 0x3b then 0xe5#8
  else if i = 0x3c then 0xc6#8
  else if i = 0x3d then 0x00#8
  else if h : i < bytes0.size then BitVec.ofNat 8 bytes0[i].toNat
  else 0#8

private theorem bytes0_size : bytes0.size = 72 := by decide

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append (linkedByte (off + 1))).append (linkedByte off)

private theorem lh_00 : lHalf 0x00 = 0x6970#16 := by decide
private theorem lw_02 : lWord 0x02 = 0x19053683#32 := by decide
private theorem lw_06 : lWord 0x06 = 0x02000293#32 := by decide
private theorem lw_0a : lWord 0x0a = 0x00d2f363#32 := by decide
private theorem lw_10 : lWord 0x10 = 0x1a050313#32 := by decide
private theorem lh_14 : lHalf 0x14 = 0xca89#16 := by decide
private theorem lw_16 : lWord 0x16 = 0x00033703#32 := by decide
private theorem lh_1a : lHalf 0x1a = 0x0341#16 := by decide
private theorem lh_1c : lHalf 0x1c = 0x16fd#16 := by decide
private theorem lw_1e : lWord 0x1e = 0xfee67be3#32 := by decide
private theorem lh_22 : lHalf 0x22 = 0x863a#16 := by decide
private theorem lh_24 : lHalf 0x24 = 0xbfc5#16 := by decide
private theorem lh_26 : lHalf 0x26 = 0x6685#16 := by decide
private theorem lw_28 : lWord 0x28 = 0x83068693#32 := by decide
private theorem lw_2c : lWord 0x2c = 0x02d63733#32 := by decide
private theorem lh_30 : lHalf 0x30 = 0xeb11#16 := by decide
private theorem lw_32 : lWord 0x32 = 0x02d60633#32 := by decide
private theorem lw_36 : lWord 0x36 = 0x03860693#32 := by decide
private theorem lw_3a : lWord 0x3a = 0x00c6e563#32 := by decide
private theorem lh_3e : lHalf 0x3e = 0xe194#16 := by decide
private theorem lh_40 : lHalf 0x40 = 0x4501#16 := by decide
private theorem lh_42 : lHalf 0x42 = 0x8082#16 := by decide
private theorem lh_44 : lHalf 0x44 = 0x4511#16 := by decide
private theorem lh_46 : lHalf 0x46 = 0x8082#16 := by decide

/-! ### Decoded Instructions & Symbolic CPU Transitions -/

private abbrev i00 : instruction := .Make_instruction_C (.C_LD (26#5, .Cregidx 2#3, .Cregidx 4#3))
private abbrev i02 : instruction := .Make_instruction_L (.LOAD (0x190#12, .Regidx 10#5, .Regidx 13#5, false, 8))
private abbrev i06 : instruction := .Make_instruction_I (.ITYPE (32#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
private abbrev i0a : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 13#5, .Regidx 5#5, .BGEU))
private abbrev i10 : instruction := .Make_instruction_I (.ITYPE (0x1a0#12, .Regidx 10#5, .Regidx 6#5, .ADDI))
private abbrev i14 : instruction := .Make_instruction_C (.C_BEQZ (9#8, .Cregidx 5#3))
private abbrev i16 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 6#5, .Regidx 14#5, false, 8))
private abbrev i1a : instruction := .Make_instruction_C (.C_ADDI (16#6, .Regidx 6#5))
private abbrev i1c : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5))
private abbrev i1e : instruction := .Make_instruction_B (.BTYPE (0x1ff6#13, .Regidx 14#5, .Regidx 12#5, .BGEU))
private abbrev i22 : instruction := .Make_instruction_C (.C_MV (.Regidx 12#5, .Regidx 14#5))
private abbrev i24 : instruction := .Make_instruction_C (.C_J 0x7f8#11)
private abbrev i26 : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 13#5))
private abbrev i28 : instruction := .Make_instruction_I (.ITYPE (0x830#12, .Regidx 13#5, .Regidx 13#5, .ADDI))
private abbrev i2c : instruction := .Make_instruction_M
  (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 14#5,
    { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i30 : instruction := .Make_instruction_C (.C_BNEZ (10#8, .Cregidx 6#3))
private abbrev i32 : instruction := .Make_instruction_M
  (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 12#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i36 : instruction := .Make_instruction_I (.ITYPE (56#12, .Regidx 12#5, .Regidx 13#5, .ADDI))
private abbrev i3a : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 12#5, .Regidx 13#5, .BLTU))
private abbrev i3e : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3))
private abbrev i40 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i42 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i44 : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (26#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      [⟨false, s.reg 10#5 + 208#64, 8⟩]
  | .Make_instruction_L (.LOAD (0x190#12, .Regidx 10#5, .Regidx 13#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 400#64, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 6#5, .Regidx 14#5, false, 8)) =>
      [⟨false, s.reg 6#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (26#5, .Cregidx 2#3, .Cregidx 4#3)) =>
      cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 208#64))
  | .Make_instruction_L (.LOAD (0x190#12, .Regidx 10#5, .Regidx 13#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 10#5 + 400#64))
  | .Make_instruction_I (.ITYPE (32#12, .Regidx 0#5, .Regidx 5#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 5#5 32#64
  | .Make_instruction_B (.BTYPE (6#13, .Regidx 13#5, .Regidx 5#5, .BGEU)) =>
      { s with pc := if (s.reg 13#5).toNat ≤ (s.reg 5#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_I (.ITYPE (0x1a0#12, .Regidx 10#5, .Regidx 6#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 6#5 (s.reg 10#5 + 416#64)
  | .Make_instruction_C (.C_BEQZ (9#8, .Cregidx 5#3)) =>
      { s with pc := if s.reg 13#5 = 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_L (.LOAD (0#12, .Regidx 6#5, .Regidx 14#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 6#5))
  | .Make_instruction_C (.C_ADDI (16#6, .Regidx 6#5)) =>
      cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + 16#64)
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 0xffffffffffffffff#64)
  | .Make_instruction_B (.BTYPE (0x1ff6#13, .Regidx 14#5, .Regidx 12#5, .BGEU)) =>
      { s with pc := if (s.reg 14#5).toNat ≤ (s.reg 12#5).toNat then s.pc + 0xfffffffffffffff6#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_MV (.Regidx 12#5, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 (s.reg 14#5)
  | .Make_instruction_C (.C_J 0x7f8#11) =>
      { s with pc := s.pc + 0xfffffffffffffff0#64 }
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 13#5)) =>
      cpuPut (cpuAdvance s 2) 13#5 0x1000#64
  | .Make_instruction_I (.ITYPE (0x830#12, .Regidx 13#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 13#5 + 0xfffffffffffff830#64)
  | .Make_instruction_M
      (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 14#5,
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) =>
      cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) / 2 ^ 64))
  | .Make_instruction_C (.C_BNEZ (10#8, .Cregidx 6#3)) =>
      { s with pc := if s.reg 14#5 ≠ 0#64 then s.pc + 20#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_M
      (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 12#5,
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) 12#5 (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64))
  | .Make_instruction_I (.ITYPE (56#12, .Regidx 12#5, .Regidx 13#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + 56#64)
  | .Make_instruction_B (.BTYPE (10#13, .Regidx 12#5, .Regidx 13#5, .BLTU)) =>
      { s with pc := if (s.reg 13#5).toNat < (s.reg 12#5).toNat then s.pc + 10#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 5#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_LI (4#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 4#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_00 (s : CPU) : cpuStep s i00 = cpuPut (cpuAdvance s 2) 12#5 (read64Mem s.mem (s.reg 10#5 + 208#64)) := rfl
private theorem cpuStep_02 (s : CPU) : cpuStep s i02 = cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 10#5 + 400#64)) := rfl
private theorem cpuStep_06 (s : CPU) : cpuStep s i06 = cpuPut (cpuAdvance s 4) 5#5 32#64 := rfl
private theorem cpuStep_0a (s : CPU) :
    cpuStep s i0a = { s with pc := if (s.reg 13#5).toNat ≤ (s.reg 5#5).toNat then s.pc + 6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_10 (s : CPU) : cpuStep s i10 = cpuPut (cpuAdvance s 4) 6#5 (s.reg 10#5 + 416#64) := rfl
private theorem cpuStep_14 (s : CPU) :
    cpuStep s i14 = { s with pc := if s.reg 13#5 = 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_16 (s : CPU) : cpuStep s i16 = cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 6#5)) := rfl
private theorem cpuStep_1a (s : CPU) : cpuStep s i1a = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + 16#64) := rfl
private theorem cpuStep_1c (s : CPU) : cpuStep s i1c = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 + 0xffffffffffffffff#64) := rfl
private theorem cpuStep_1e (s : CPU) :
    cpuStep s i1e = { s with pc := if (s.reg 14#5).toNat ≤ (s.reg 12#5).toNat then s.pc + 0xfffffffffffffff6#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_22 (s : CPU) : cpuStep s i22 = cpuPut (cpuAdvance s 2) 12#5 (s.reg 14#5) := rfl
private theorem cpuStep_24 (s : CPU) : cpuStep s i24 = { s with pc := s.pc + 0xfffffffffffffff0#64 } := rfl
private theorem cpuStep_26 (s : CPU) : cpuStep s i26 = cpuPut (cpuAdvance s 2) 13#5 0x1000#64 := rfl
private theorem cpuStep_28 (s : CPU) : cpuStep s i28 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 13#5 + 0xfffffffffffff830#64) := rfl
private theorem cpuStep_2c (s : CPU) :
    cpuStep s i2c = cpuPut (cpuAdvance s 4) 14#5 (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_30 (s : CPU) :
    cpuStep s i30 = { s with pc := if s.reg 14#5 ≠ 0#64 then s.pc + 20#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_32 (s : CPU) :
    cpuStep s i32 = cpuPut (cpuAdvance s 4) 12#5 (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_36 (s : CPU) : cpuStep s i36 = cpuPut (cpuAdvance s 4) 13#5 (s.reg 12#5 + 56#64) := rfl
private theorem cpuStep_3a (s : CPU) :
    cpuStep s i3a = { s with pc := if (s.reg 13#5).toNat < (s.reg 12#5).toNat then s.pc + 10#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_3e (s : CPU) :
    cpuStep s i3e = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 13#5) } := rfl
private theorem cpuStep_40 (s : CPU) : cpuStep s i40 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_44 (s : CPU) : cpuStep s i44 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_42 (s : CPU) : cpuStep s i42 = { s with pc := s.reg 1#5 } := rfl
private theorem cpuStep_14_reg (s : CPU) (r : Reg) : (cpuStep s i14).reg r = s.reg r := by
  rw [cpuStep_14]; simp [CPU.reg]
private theorem cpuStep_1e_reg (s : CPU) (r : Reg) : (cpuStep s i1e).reg r = s.reg r := by
  rw [cpuStep_1e]; simp [CPU.reg]
private theorem cpuStep_24_reg (s : CPU) (r : Reg) : (cpuStep s i24).reg r = s.reg r := by
  rw [cpuStep_24]; simp [CPU.reg]
private theorem cpuStep_30_reg (s : CPU) (r : Reg) : (cpuStep s i30).reg r = s.reg r := by
  rw [cpuStep_30]; simp [CPU.reg]

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) : Prop :=
  e.textBytes = 72 ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 72 ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < 72, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) ∧
  e.imageRead = (∀ p, Within e.base.toNat 72 p → e.canRead p 1 = true) ∧
  (∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ### Arithmetic, Loop & Image Helpers -/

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
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, h128, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

private theorem toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> simp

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
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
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

private theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hle : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : x * y < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  constructor
  · intro h
    have hnat : (BitVec.ofNat 64 ((x * y) / 2 ^ 64)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at hnat
    rcases Nat.lt_or_ge (x * y) (2 ^ 64) with hlt | hge
    · exact hlt
    · have : 1 ≤ (x * y) / 2 ^ 64 := Nat.div_pos hge (by decide)
      omega
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

private theorem bltu_wrap_iff (p : Nat) (hp : p < 2 ^ 64) :
    (BitVec.ofNat 64 p + 56#64).toNat < (BitVec.ofNat 64 p).toNat ↔ ¬(56 + p < 2 ^ 64) := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
    show (56#64 : BitVec 64).toNat = 56 from rfl]
  by_cases hsum : 56 + p < 2 ^ 64
  · rw [Nat.mod_eq_of_lt (by omega : p + 56 < 2 ^ 64)]; omega
  · have hge : 2 ^ 64 ≤ p + 56 := by omega
    have hlt2 : p + 56 - 2 ^ 64 < 2 ^ 64 := by omega
    have hmod : (p + 56) % 2 ^ 64 = p + 56 - 2 ^ 64 := by
      have hsum2 : (p + 56) % 2 ^ 64 = ((p + 56 - 2 ^ 64) + 2 ^ 64) % 2 ^ 64 :=
        congrArg (· % 2 ^ 64) (by omega)
      rw [hsum2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]; omega

private theorem add_56_ofNat_eq (p : Nat) (hsum : 56 + p < 2 ^ 64) :
    BitVec.ofNat 64 p + 56#64 = BitVec.ofNat 64 (56 + p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
    show (56#64 : Addr).toNat = 56 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p + 56 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 56 + p < 2 ^ 64)]
  omega

private theorem mul_ofNat_2096 (curMax : Nat) (hcur : curMax < 2 ^ 64) (hmul : curMax * 2096 < 2 ^ 64) :
    BitVec.ofNat 64 (((BitVec.ofNat 64 curMax).toNat * (2096#64 : Addr).toNat) % 2 ^ 64) =
      BitVec.ofNat 64 (curMax * 2096) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur, show (2096#64 : Addr).toNat = 2096 from rfl,
    Nat.mod_eq_of_lt hmul]

private theorem mulhu_ofNat_2096 (curMax : Nat) (hcur : curMax < 2 ^ 64) :
    BitVec.ofNat 64 (((BitVec.ofNat 64 curMax).toNat * (2096#64 : Addr).toNat) / 2 ^ 64) =
      BitVec.ofNat 64 ((curMax * 2096) / 2 ^ 64) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur, show (2096#64 : Addr).toNat = 2096 from rfl]

private theorem dec_rem_sub1 (rem : Nat) (hrem : rem + 1 ≤ blobScheduleMax) :
    BitVec.ofNat 64 (rem + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := by
  apply BitVec.eq_of_toNat_eq
  unfold blobScheduleMax at hrem
  have hff : (0xffffffffffffffff#64 : Addr).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem + 1 < 2 ^ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
    show rem + 1 + (2 ^ 64 - 1) = rem + 2 ^ 64 from by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem add_t1_16 (cfg idx : Nat) (hfit : Fits cfg configSize) (hidx : idx < blobScheduleMax) :
    addr (cfg + blobScheduleOffset + 16 * idx + 8) + 16#64 =
      addr (cfg + blobScheduleOffset + 16 * (idx + 1) + 8) := by
  apply BitVec.eq_of_toNat_eq
  unfold Fits at hfit; dsimp only [Lantern.Reference.addr]
  unfold blobScheduleOffset blobScheduleMax configSize at *
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : cfg + 408 + 16 * idx + 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cfg + 408 + 16 * (idx + 1) + 8 < 2 ^ 64)]
  omega

private theorem img_read2 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 72, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ 72) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      simp [BitVec.ofNat_add]]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < 72, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ 72) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord off := by
  simp only [readValue, lWord]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h2 : base + BitVec.ofNat 64 off + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [h1, BitVec.add_assoc, show BitVec.ofNat 64 (off + 1) + 1#64 = BitVec.ofNat 64 (off + 2) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  have h3 : base + BitVec.ofNat 64 off + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [h2, BitVec.add_assoc, show BitVec.ofNat 64 (off + 2) + 1#64 = BitVec.ofNat 64 (off + 3) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h3, h2, h1, himg (off + 3) (by omega), himg (off + 2) (by omega),
    himg (off + 1) (by omega), himg off (by omega)]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k : Nat, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a k = true := by
  intro k h
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa [BitVec.add_zero] using h 0 (by omega), ih (a := a + 1#64) fun j hj => ?_⟩
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_comm]]
    exact h (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hfit : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hperm : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have h0 := hrw (a + 0#64) (hperm 0 (by omega))
  have h7 := hrw (a + 7#64) (hperm 7 (by omega))
  rw [BitVec.add_zero] at h0
  have h7_to : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, show (7#64 : Addr).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hlo : 0x80000000 ≤ a.toNat := h0.1
  have hhi : a.toNat + 8 ≤ 0x100000000 := by
    have := h7.2; rw [h7_to] at this; omega
  exact ⟨hlo, hhi⟩

private theorem fetch_map_72 {canRead : Addr → Nat → Bool} (base : Addr)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hwin : RAMWindow base 72) (off len : Nat) (hbound : off + len ≤ 72) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) len = true := by
  apply canReadSpan_of
  intro j hj
  apply himgRead
  rw [BitVec.add_assoc, show BitVec.ofNat 64 off + BitVec.ofNat 64 j = BitVec.ofNat 64 (off + j) from by
    simp [BitVec.ofNat_add]]
  have hno := hwin.noWrap
  have hoff : off + j < 2 ^ 64 := by omega
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 72)
    (off : Nat) (hoff : off < 72) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff_lt : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt hsum]
  omega

private theorem aligned4_false_of_mod2 {base : Addr} (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base 72) {off : Nat} (hoff : off < 72) (hmod : off % 4 = 2) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = false := by
  have hno := hwin.noWrap
  have hlt : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  have hm4 : (base + BitVec.ofNat 64 off).toNat % 4 = 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum]; omega
  have hmod_i : ((base + BitVec.ofNat 64 off).toNat : Int).tmod 4 = 2 := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _),
      show (4 : Int) = ((4 : Nat) : Int) from rfl, ← Int.natCast_emod, hm4]; rfl
  have h2 : (((base + BitVec.ofNat 64 off).toNat : Int).tmod 4 == 0) = false := by
    rw [hmod_i]; decide
  simpa [is_aligned_vaddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast] using h2

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem lp64dPreserved_ne (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 6#5 ∧
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧
    BitVec.ofNat 5 r ≠ 14#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Sail Decode Proofs -/

private theorem dec_00 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x6970#16).run m = .ok i00 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    encdec_creg_backwards, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x19053683#32).run m = .ok i02 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x02000293#32).run m = .ok i06 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0a (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00d2f363#32).run m = .ok i0a m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x1a050313#32).run m = .ok i10 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_14 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xca89#16).run m = .ok i14 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    encdec_creg_backwards, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_16 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00033703#32).run m = .ok i16 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_1a (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x0341#16).run m = .ok i1a m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne, show (regidx.Regidx 6#5 == regidx.Regidx 0#5) = false from by decide,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_1c (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x16fd#16).run m = .ok i1c m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, zreg, zero_extend,
    Sail.BitVec.zeroExtend, bne, show (regidx.Regidx 13#5 == regidx.Regidx 0#5) = false from by decide,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1e (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0xfee67be3#32).run m = .ok i1e m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_22 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x863a#16).run m = .ok i22 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_24 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xbfc5#16).run m = .ok i24 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_26 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x6685#16).run m = .ok i26 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, sp, zero_extend,
    Sail.BitVec.zeroExtend, bne, show (regidx.Regidx 13#5 == regidx.Regidx 2#5) = false from by decide,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_28 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x83068693#32).run m = .ok i28 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_2c (m : SailMachine) (b : ScalarBoard m) :
    (encdec_backwards 0x02d63733#32).run m = .ok i2c m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02d63733#32 = 0b011#3 := by decide
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

private theorem dec_30 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xeb11#16).run m = .ok i30 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    encdec_creg_backwards, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_32 (m : SailMachine) (b : ScalarBoard m) :
    (encdec_backwards 0x02d60633#32).run m = .ok i32 m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02d60633#32 = 0b000#3 := by decide
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_36 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x03860693#32).run m = .ok i36 m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_3a (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00c6e563#32).run m = .ok i3a m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_3e (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xe194#16).run m = .ok i3e m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    encdec_creg_backwards, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_40 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4501#16).run m = .ok i40 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_44 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4511#16).run m = .ok i44 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_jr (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x8082#16).run m = .ok i42 m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ### Opaque Per-Instruction Step Lemmas -/

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hfit : Fits (a.config + maxBlobsPerBlockElectraOffset) 8)
    (hal : (a.config + maxBlobsPerBlockElectraOffset) % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s0.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0x00)
    (ha0 : s0.reg 10#5 = addr a.config)
    (hperm : ∀ j < 8, canRead (addr (a.config + maxBlobsPerBlockElectraOffset) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i00) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i00) := by
  have hpc_m2 : s0.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x00 (by decide) (by decide)
  have hwin2 : RAMWindow s0.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x00) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → RAMWindow s0.pc 4 := fun _ => by
    rw [hpc]; exact hwin.offset (k := 0x00) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x00 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x00 4 (by decide)
  have hread2 : readValue s0.mem s0.pc 2 = 0x6970#16 := by
    rw [hpc, img_read2 himg 0x00 (by decide), lh_00]
  have hdec := dec_00 m0 hboard.bare
  have hadd : s0.reg 10#5 + (208#12 : BitVec 12).signExtend 64 =
      addr (a.config + maxBlobsPerBlockElectraOffset) := by
    rw [ha0, show (208#12 : BitVec 12).signExtend 64 = 208#64 from by decide]
    simpa [maxBlobsPerBlockElectraOffset] using
      addr_add_nat a.config 208 (by unfold Fits maxBlobsPerBlockElectraOffset at hfit; omega)
  have hwin_el : RAMWindow (s0.reg 10#5 + (208#12 : BitVec 12).signExtend 64) 8 := by
    rw [hadd]
    exact ramWindow8_of (by unfold Fits at hfit; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + maxBlobsPerBlockElectraOffset < 2 ^ 64)]; omega) hrw hperm
  have hal_el : (s0.reg 10#5 + (208#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.config + maxBlobsPerBlockElectraOffset < 2 ^ 64), hal]
  have hspan_el : canReadSpan canRead (s0.reg 10#5 + (208#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  let exp : instruction := .Make_instruction_L (.LOAD (208#12, .Regidx 10#5, .Regidx 12#5, false, 8))
  have hret := retire_gpr_expanded m0 s0 hagree hboard 2 i00 exp 12#5 (read64Mem s0.mem (s0.reg 10#5 + 208#64))
    (by dsimp only [executeSupported, executeScalar, i00, exp]; simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m0 (cpuAdvance s0 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s0 2).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m0 (cpuAdvance s0 2).pc) rfl
      have hexec := execute_LOAD8_RAM (setNextPC m0 (cpuAdvance s0 2).pc) s0 10#5 12#5 208#12
        hbd hrg hrm hwin_el hal_el hspan_el
      simpa [exp, show (208#12 : BitVec 12).signExtend 64 = 208#64 from by decide] using hexec)
  obtain ⟨m1, hm1, hb1, hag1⟩ := hret
  refine ⟨m1, stepScalar_rvc m0 m1 s0 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x6970#16 hread2 (by decide) i00 hdec hm1, hb1, ?_⟩
  rw [cpuStep_00]; exact hag1

private theorem step_02 {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr) (a : Args)
    (hfit : Fits (a.config + blobScheduleCountOffset) 8)
    (hal : (a.config + blobScheduleCountOffset) % 8 = 0)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s1.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s1.pc = base + BitVec.ofNat 64 0x02)
    (ha0 : s1.reg 10#5 = addr a.config)
    (hperm : ∀ j < 8, canRead (addr (a.config + blobScheduleCountOffset) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m2, stepScalar.run m1 = .ok (some i02) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i02) := by
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x02 (by decide) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x02) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x02 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x02 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead (s1.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x02 + 2#64 = BitVec.ofNat 64 0x04 from rfl]
    exact fetch_map_72 base himgRead hwin 0x04 2 (by decide)
  have hread4 : readValue s1.mem s1.pc 4 = 0x19053683#32 := by
    rw [hpc, img_read4 himg 0x02 (by decide), lw_02]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc, img_read2 himg 0x02 (by decide)]; decide
  have hdec := dec_02 m1 hboard.bare
  have hadd : s1.reg 10#5 + (0x190#12 : BitVec 12).signExtend 64 =
      addr (a.config + blobScheduleCountOffset) := by
    rw [ha0, show (0x190#12 : BitVec 12).signExtend 64 = 400#64 from by decide]
    simpa [blobScheduleCountOffset] using
      addr_add_nat a.config 400 (by unfold Fits blobScheduleCountOffset at hfit; omega)
  have hwin_cnt : RAMWindow (s1.reg 10#5 + (0x190#12 : BitVec 12).signExtend 64) 8 := by
    rw [hadd]
    exact ramWindow8_of (by unfold Fits at hfit; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + blobScheduleCountOffset < 2 ^ 64)]; omega) hrw hperm
  have hal_cnt : (s1.reg 10#5 + (0x190#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    unfold Fits blobScheduleCountOffset at hfit
    unfold blobScheduleCountOffset at hal ⊢
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + 400 < 2 ^ 64)]
    exact hal
  have hspan_cnt : canReadSpan canRead (s1.reg 10#5 + (0x190#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m1 s1 hagree hboard 4 i02 13#5 (read64Mem s1.mem (s1.reg 10#5 + 400#64)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m1 (cpuAdvance s1 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s1 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m1 (cpuAdvance s1 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m1 (cpuAdvance s1 4).pc) s1 10#5 13#5 0x190#12
      hbd hrg hrm hwin_cnt hal_cnt hspan_cnt
    simpa [i02, show (0x190#12 : BitVec 12).signExtend 64 = 400#64 from by decide] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x19053683#32 hread4 hnotrvc i02 hdec hm2, hb2, ?_⟩
  rw [cpuStep_02]; exact hag2

private theorem step_06 {canRead : Addr → Nat → Bool}
    (m2 : SailMachine) (s2 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s2.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 0x06) :
    ∃ m3, stepScalar.run m2 = .ok (some i06) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i06) := by
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x06 (by decide) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x06) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x06 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x06 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead (s2.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x06 + 2#64 = BitVec.ofNat 64 0x08 from rfl]
    exact fetch_map_72 base himgRead hwin 0x08 2 (by decide)
  have hread4 : readValue s2.mem s2.pc 4 = 0x02000293#32 := by
    rw [hpc, img_read4 himg 0x06 (by decide), lw_06]
  have hnotrvc : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hpc, img_read2 himg 0x06 (by decide)]; decide
  have hdec := dec_06 m2 hboard.bare
  have hret := retire_gpr m2 s2 hagree hboard 4 i06 5#5 32#64 (by
    have hrg := hagree.regs.next (cpuAdvance s2 4).pc
    have hexec := exec_ITYPE (setNextPC m2 (cpuAdvance s2 4).pc) s2 hrg 32#12 0#5 5#5 .ADDI
    have h0 : s2.reg 0#5 = 0#64 := rfl
    simpa [i06, h0, show (32#12 : BitVec 12).signExtend 64 = 32#64 from by decide] using hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_base m2 m3 s2 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02000293#32 hread4 hnotrvc i06 hdec hm3, hb3, ?_⟩
  rw [cpuStep_06]; exact hag3

private theorem step_0a {canRead : Addr → Nat → Bool}
    (m3 : SailMachine) (s3 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s3.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 0x0a) :
    ∃ m4, stepScalar.run m3 = .ok (some i0a) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i0a) := by
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x0a (by decide) (by decide)
  have hwin4 : RAMWindow s3.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x0a) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x0a 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x0a 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead (s3.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x0a + 2#64 = BitVec.ofNat 64 0x0c from rfl]
    exact fetch_map_72 base himgRead hwin 0x0c 2 (by decide)
  have hread4 : readValue s3.mem s3.pc 4 = 0x00d2f363#32 := by
    rw [hpc, img_read4 himg 0x0a (by decide), lw_0a]
  have hnotrvc : isRVC (readValue s3.mem s3.pc 2) = false := by
    rw [hpc, img_read2 himg 0x0a (by decide)]; decide
  have hdec := dec_0a m3 hboard.bare
  have hret := retire_branch m3 s3 hagree hboard 4 i0a
    (decide ((s3.reg 13#5).toNat ≤ (s3.reg 5#5).toNat)) (s3.pc + 6#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m3 (cpuAdvance s3 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s3 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m3 (cpuAdvance s3 4).pc) s3 hrg hbd 5#5 13#5 6#13
        (by decide) hpc_m2
      have h6 : (6#13 : BitVec 13).signExtend 64 = 6#64 := by decide
      rw [h6] at hexec
      by_cases hc : (s3.reg 13#5).toNat ≤ (s3.reg 5#5).toNat
      · simp only [hc, decide_true, ↓reduceIte]; simpa [i0a, hc] using hexec
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [i0a, hc] using hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_base m3 m4 s3 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00d2f363#32 hread4 hnotrvc i0a hdec hm4, hb4, ?_⟩
  rw [cpuStep_0a]; simpa only [decide_eq_true_eq] using hag4

private theorem step_10 {canRead : Addr → Nat → Bool}
    (m4 : SailMachine) (s4 : CPU) (base : Addr)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s4.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s4.pc = base + BitVec.ofNat 64 0x10) :
    ∃ m5, stepScalar.run m4 = .ok (some i10) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 i10) := by
  have hpc_m2 : s4.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x10 (by decide) (by decide)
  have hwin4 : RAMWindow s4.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x10) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x10 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x10 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead (s4.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x10 + 2#64 = BitVec.ofNat 64 0x12 from rfl]
    exact fetch_map_72 base himgRead hwin 0x12 2 (by decide)
  have hread4 : readValue s4.mem s4.pc 4 = 0x1a050313#32 := by
    rw [hpc, img_read4 himg 0x10 (by decide), lw_10]
  have hnotrvc : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hpc, img_read2 himg 0x10 (by decide)]; decide
  have hdec := dec_10 m4 hboard.bare
  have hret := retire_gpr m4 s4 hagree hboard 4 i10 6#5 (s4.reg 10#5 + 416#64) (by
    have hrg := hagree.regs.next (cpuAdvance s4 4).pc
    have hexec := exec_ITYPE (setNextPC m4 (cpuAdvance s4 4).pc) s4 hrg 0x1a0#12 10#5 6#5 .ADDI
    simpa [i10, show (0x1a0#12 : BitVec 12).signExtend 64 = 416#64 from by decide] using hexec)
  obtain ⟨m5, hm5, hb5, hag5⟩ := hret
  refine ⟨m5, stepScalar_base m4 m5 s4 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x1a050313#32 hread4 hnotrvc i10 hdec hm5, hb5, ?_⟩
  rw [cpuStep_10]; exact hag5

private theorem step_14 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x14) :
    ∃ m', stepScalar.run m = .ok (some i14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i14) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x14 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x14) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hpc]; exact hwin.offset (k := 0x14) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x14 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x14 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xca89#16 := by
    rw [hpc, img_read2 himg 0x14 (by decide), lh_14]
  have hdec := dec_14 m hboard.bare
  let exp : instruction := .Make_instruction_B (.BTYPE (18#13, zreg, .Regidx 13#5, .BEQ))
  have hz : zreg = .Regidx 0#5 := rfl
  have hcr : creg2reg_idx (.Cregidx 5#3) = .Regidx 13#5 := rfl
  have hret := retire_branch_expanded m s hagree hboard 2 i14 exp
    (decide (s.reg 13#5 = 0#64)) (s.pc + 18#64)
    (by
      dsimp only [executeSupported, executeScalar, i14, exp]
      simp [hcr, sign_extend, Sail.BitVec.signExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 13#5 0#5 18#13
        (by decide) hpc_m2
      have h0 : s.reg 0#5 = 0#64 := rfl
      have h18 : (18#13 : BitVec 13).signExtend 64 = 18#64 := by decide
      dsimp only [exp]; rw [hz]; rw [h0, h18] at hexec
      by_cases hc : s.reg 13#5 = 0#64
      · simp only [hc, decide_true, ↓reduceIte]; simpa [hc] using hexec
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [hc] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0xca89#16 hread2 (by decide) i14 hdec hm', hb', ?_⟩
  rw [cpuStep_14]; simpa only [decide_eq_true_eq] using hag'

private theorem step_16 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args) (idx : Nat)
    (hidx : idx < blobScheduleMax)
    (hfit_c : Fits a.config configSize)
    (hca : a.config % 8 = 0)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 0x16)
    (ht1 : s.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * idx + 8))
    (hperm : ∀ j < 8, canRead (addr (a.config + blobScheduleOffset + 16 * idx + 8) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i16) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x16 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x16) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x16 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x16 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x16 + 2#64 = BitVec.ofNat 64 0x18 from rfl]
    exact fetch_map_72 base himgRead hwin 0x18 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00033703#32 := by
    rw [hpc, img_read4 himg 0x16 (by decide), lw_16]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 0x16 (by decide)]; decide
  have hdec := dec_16 m hboard.bare
  have hfit_e : Fits (a.config + blobScheduleOffset + 16 * idx + 8) 8 := by
    unfold Fits at hfit_c ⊢; unfold blobScheduleOffset blobScheduleMax configSize at *; omega
  have hadd : s.reg 6#5 + (0#12 : BitVec 12).signExtend 64 =
      addr (a.config + blobScheduleOffset + 16 * idx + 8) := by
    rw [ht1, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hwin_e : RAMWindow (s.reg 6#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hadd]
    exact ramWindow8_of (by unfold Fits at hfit_e; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + blobScheduleOffset + 16 * idx + 8 < 2 ^ 64)]; omega) hrw hperm
  have hal_e : (s.reg 6#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    unfold Fits blobScheduleOffset at hfit_e; unfold blobScheduleOffset
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * idx + 8 < 2 ^ 64)]
    omega
  have hspan_e : canReadSpan canRead (s.reg 6#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m s hagree hboard 4 i16 14#5 (read64Mem s.mem (s.reg 6#5)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m (cpuAdvance s 4).pc) s 6#5 14#5 0#12
      hbd hrg hrm hwin_e hal_e hspan_e
    simpa [i16, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00033703#32 hread4 hnotrvc i16 hdec hm', hb', ?_⟩
  rw [cpuStep_16]; exact hag'

private theorem step_1a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x1a) :
    ∃ m', stepScalar.run m = .ok (some i1a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1a) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x1a (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x1a) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna := aligned4_false_of_mod2 hba hwin (off := 0x1a) (by decide) (by decide)
    rw [hpc, hna] at hal; cases hal
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x1a 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna := aligned4_false_of_mod2 hba hwin (off := 0x1a) (by decide) (by decide)
    rw [hpc, hna] at hal; cases hal
  have hread2 : readValue s.mem s.pc 2 = 0x0341#16 := by
    rw [hpc, img_read2 himg 0x1a (by decide), lh_1a]
  have hdec := dec_1a m hboard.bare
  let exp : instruction := .Make_instruction_I (.ITYPE ((16#6 : BitVec 6).signExtend 12, .Regidx 6#5, .Regidx 6#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i1a exp 6#5 (s.reg 6#5 + 16#64)
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((16#6 : BitVec 6).signExtend 12) 6#5 6#5 .ADDI
      simpa [exp, show ((16#6 : BitVec 6).signExtend 12).signExtend 64 = 16#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x0341#16 hread2 (by decide) i1a hdec hm', hb', ?_⟩
  rw [cpuStep_1a]; exact hag'

private theorem step_1c {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x1c) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1c) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x1c (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x1c) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hpc]; exact hwin.offset (k := 0x1c) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x1c 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x1c 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x16fd#16 := by
    rw [hpc, img_read2 himg 0x1c (by decide), lh_1c]
  have hdec := dec_1c m hboard.bare
  let exp : instruction := .Make_instruction_I (.ITYPE ((0x3f#6 : BitVec 6).signExtend 12, .Regidx 13#5, .Regidx 13#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i1c exp 13#5 (s.reg 13#5 + 0xffffffffffffffff#64)
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((0x3f#6 : BitVec 6).signExtend 12) 13#5 13#5 .ADDI
      simpa [exp, show ((0x3f#6 : BitVec 6).signExtend 12).signExtend 64 = 0xffffffffffffffff#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x16fd#16 hread2 (by decide) i1c hdec hm', hb', ?_⟩
  rw [cpuStep_1c]; exact hag'

private theorem step_1e {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x1e) :
    ∃ m', stepScalar.run m = .ok (some i1e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i1e) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x1e (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x1e) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x1e 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x1e 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x1e + 2#64 = BitVec.ofNat 64 0x20 from rfl]
    exact fetch_map_72 base himgRead hwin 0x20 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0xfee67be3#32 := by
    rw [hpc, img_read4 himg 0x1e (by decide), lw_1e]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 0x1e (by decide)]; decide
  have hdec := dec_1e m hboard.bare
  have hret := retire_branch m s hagree hboard 4 i1e
    (decide ((s.reg 14#5).toNat ≤ (s.reg 12#5).toNat)) (s.pc + 0xfffffffffffffff6#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd 12#5 14#5 0x1ff6#13
        (by decide) hpc_m2
      have hse : (0x1ff6#13 : BitVec 13).signExtend 64 = 0xfffffffffffffff6#64 := by decide
      rw [hse] at hexec
      by_cases hc : (s.reg 14#5).toNat ≤ (s.reg 12#5).toNat
      · simp only [hc, decide_true, ↓reduceIte]; simpa [i1e, hc] using hexec
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [i1e, hc] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0xfee67be3#32 hread4 hnotrvc i1e hdec hm', hb', ?_⟩
  rw [cpuStep_1e]; simpa only [decide_eq_true_eq] using hag'

private theorem step_22 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x22) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i22) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x22 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x22) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna := aligned4_false_of_mod2 hba hwin (off := 0x22) (by decide) (by decide)
    rw [hpc, hna] at hal; cases hal
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x22 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna := aligned4_false_of_mod2 hba hwin (off := 0x22) (by decide) (by decide)
    rw [hpc, hna] at hal; cases hal
  have hread2 : readValue s.mem s.pc 2 = 0x863a#16 := by
    rw [hpc, img_read2 himg 0x22 (by decide), lh_22]
  have hdec := dec_22 m hboard.bare
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, zreg, .Regidx 12#5, .ADD))
  have hret := retire_gpr_expanded m s hagree hboard 2 i22 exp 12#5 (s.reg 14#5)
    rfl
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s hrg 14#5 0#5 12#5 .ADD
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, BitVec.zero_add] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x863a#16 hread2 (by decide) i22 hdec hm', hb', ?_⟩
  rw [cpuStep_22]; exact hag'

private theorem step_24 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x24) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i24) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x24 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x24) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hpc]; exact hwin.offset (k := 0x24) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x24 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x24 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xbfc5#16 := by
    rw [hpc, img_read2 himg 0x24 (by decide), lh_24]
  have hdec := dec_24 m hboard.bare
  let exp : instruction := .Make_instruction_J (.JAL (-16#21, zreg))
  have hz : zreg = .Regidx 0#5 := rfl
  have hret := retire_jump_expanded m s hagree hboard 2 i24 exp (s.pc + 0xfffffffffffffff0#64)
    (by
      dsimp only [executeSupported, executeScalar, i24, exp]
      simp [sign_extend, Sail.BitVec.signExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_JAL (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 0#5 (-16#21)
        (cpuAdvance s 2).pc (lookup_setNextPC m _) (by decide) hpc_m2
      have hse : (-16#21 : BitVec 21).signExtend 64 = 0xfffffffffffffff0#64 := by decide
      rw [hse] at hexec
      dsimp only [exp]; rw [hz]; exact hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0xbfc5#16 hread2 (by decide) i24 hdec hm', hb', ?_⟩
  rw [cpuStep_24]; exact hag'

private theorem step_26 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x26) :
    ∃ m', stepScalar.run m = .ok (some i26) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i26) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x26 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x26) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna := aligned4_false_of_mod2 hba hwin (off := 0x26) (by decide) (by decide)
    rw [hpc, hna] at hal; cases hal
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x26 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna := aligned4_false_of_mod2 hba hwin (off := 0x26) (by decide) (by decide)
    rw [hpc, hna] at hal; cases hal
  have hread2 : readValue s.mem s.pc 2 = 0x6685#16 := by
    rw [hpc, img_read2 himg 0x26 (by decide), lh_26]
  have hdec := dec_26 m hboard.bare
  let exp : instruction := .Make_instruction_U (.UTYPE ((1#6).signExtend 20, .Regidx 13#5, .LUI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i26 exp 13#5 0x1000#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      simpa [exp, show (((1#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x1000#64 from by decide] using
        exec_UTYPE_LUI (setNextPC m (cpuAdvance s 2).pc) ((1#6).signExtend 20) 13#5)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x6685#16 hread2 (by decide) i26 hdec hm', hb', ?_⟩
  rw [cpuStep_26]; exact hag'

private theorem step_28 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x28) :
    ∃ m', stepScalar.run m = .ok (some i28) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i28) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x28 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x28) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x28 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x28 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x28 + 2#64 = BitVec.ofNat 64 0x2a from rfl]
    exact fetch_map_72 base himgRead hwin 0x2a 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x83068693#32 := by
    rw [hpc, img_read4 himg 0x28 (by decide), lw_28]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 0x28 (by decide)]; decide
  have hdec := dec_28 m hboard.bare
  have hret := retire_gpr m s hagree hboard 4 i28 13#5 (s.reg 13#5 + 0xfffffffffffff830#64) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 0x830#12 13#5 13#5 .ADDI
    simpa [i28, show (0x830#12 : BitVec 12).signExtend 64 = 0xfffffffffffff830#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x83068693#32 hread4 hnotrvc i28 hdec hm', hb', ?_⟩
  rw [cpuStep_28]; exact hag'

private theorem step_2c {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x2c) :
    ∃ m', stepScalar.run m = .ok (some i2c) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i2c) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x2c (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x2c) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x2c 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x2c 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x2c + 2#64 = BitVec.ofNat 64 0x2e from rfl]
    exact fetch_map_72 base himgRead hwin 0x2e 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02d63733#32 := by
    rw [hpc, img_read4 himg 0x2c (by decide), lw_2c]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 0x2c (by decide)]; decide
  have hdec := dec_2c m hboard
  have hret := retire_gpr m s hagree hboard 4 i2c 14#5
    (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 13#5 12#5 14#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      simpa [i2c, mult_unsigned_high] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02d63733#32 hread4 hnotrvc i2c hdec hm', hb', ?_⟩
  rw [cpuStep_2c]; exact hag'

private theorem step_30 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x30) :
    ∃ m', stepScalar.run m = .ok (some i30) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i30) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x30 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x30) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hpc]; exact hwin.offset (k := 0x30) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x30 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x30 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xeb11#16 := by
    rw [hpc, img_read2 himg 0x30 (by decide), lh_30]
  have hdec := dec_30 m hboard.bare
  let exp : instruction := .Make_instruction_B (.BTYPE (20#13, zreg, .Regidx 14#5, .BNE))
  have hz : zreg = .Regidx 0#5 := rfl
  have hcr : creg2reg_idx (.Cregidx 6#3) = .Regidx 14#5 := rfl
  have hret := retire_branch_expanded m s hagree hboard 2 i30 exp
    (decide (s.reg 14#5 ≠ 0#64)) (s.pc + 20#64)
    (by
      dsimp only [executeSupported, executeScalar, i30, exp]
      simp [hcr, sign_extend, Sail.BitVec.signExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 14#5 0#5 20#13
        (by decide) hpc_m2
      have h0 : s.reg 0#5 = 0#64 := rfl
      have h20 : (20#13 : BitVec 13).signExtend 64 = 20#64 := by decide
      dsimp only [exp]; rw [hz]; rw [h0, h20] at hexec
      by_cases hne : s.reg 14#5 ≠ 0#64
      · simp only [eq_true hne, decide_true, ↓reduceIte]; simp only [eq_true hne, ↓reduceIte] at hexec; exact hexec
      · simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]; simp only [eq_false hne, ↓reduceIte] at hexec; exact hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0xeb11#16 hread2 (by decide) i30 hdec hm', hb', ?_⟩
  rw [cpuStep_30]; simpa only [decide_eq_true_eq] using hag'

private theorem step_32 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x32) :
    ∃ m', stepScalar.run m = .ok (some i32) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i32) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x32 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x32) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x32 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x32 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x32 + 2#64 = BitVec.ofNat 64 0x34 from rfl]
    exact fetch_map_72 base himgRead hwin 0x34 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x02d60633#32 := by
    rw [hpc, img_read4 himg 0x32 (by decide), lw_32]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 0x32 (by decide)]; decide
  have hdec := dec_32 m hboard
  have hret := retire_gpr m s hagree hboard 4 i32 12#5
    (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have hexec := exec_MUL_run (setNextPC m (cpuAdvance s 4).pc) s hrg 13#5 12#5 12#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      simpa [i32, mult_signed_low] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02d60633#32 hread4 hnotrvc i32 hdec hm', hb', ?_⟩
  rw [cpuStep_32]; exact hag'

private theorem step_36 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x36) :
    ∃ m', stepScalar.run m = .ok (some i36) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i36) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x36 (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x36) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x36 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x36 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x36 + 2#64 = BitVec.ofNat 64 0x38 from rfl]
    exact fetch_map_72 base himgRead hwin 0x38 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x03860693#32 := by
    rw [hpc, img_read4 himg 0x36 (by decide), lw_36]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 0x36 (by decide)]; decide
  have hdec := dec_36 m hboard.bare
  have hret := retire_gpr m s hagree hboard 4 i36 13#5 (s.reg 12#5 + 56#64) (by
    have hrg := hagree.regs.next (cpuAdvance s 4).pc
    have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s hrg 56#12 12#5 13#5 .ADDI
    simpa [i36, show (56#12 : BitVec 12).signExtend 64 = 56#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x03860693#32 hread4 hnotrvc i36 hdec hm', hb', ?_⟩
  rw [cpuStep_36]; exact hag'

private theorem step_3a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x3a) :
    ∃ m', stepScalar.run m = .ok (some i3a) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i3a) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x3a (by decide) (by decide)
  have hwin4 : RAMWindow s.pc 4 := by rw [hpc]; exact hwin.offset (k := 0x3a) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x3a 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x3a 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0x3a + 2#64 = BitVec.ofNat 64 0x3c from rfl]
    exact fetch_map_72 base himgRead hwin 0x3c 2 (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00c6e563#32 := by
    rw [hpc, img_read4 himg 0x3a (by decide), lw_3a]
  have hnotrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, img_read2 himg 0x3a (by decide)]; decide
  have hdec := dec_3a m hboard.bare
  have hret := retire_branch m s hagree hboard 4 i3a
    (decide ((s.reg 13#5).toNat < (s.reg 12#5).toNat)) (s.pc + 10#64) (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hrg := hagree.regs.next (cpuAdvance s 4).pc
      have h10 : (10#13 : BitVec 13).signExtend 64 = 10#64 := by decide
      have heven : Sail.BitVec.access (s.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
        rw [h10]
        have hlsb : (s.pc + 10#64).toNat % 2 = 0 := by
          rw [BitVec.toNat_add, show (10#64 : Addr).toNat = 10 from rfl,
            Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, hpc_m2]
        have hb0 : (s.pc + 10#64)[0] = false := by
          rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hlsb]; decide
        exact congrArg BitVec.ofBool hb0
      have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s hrg hbd.bare 10#13 12#5 13#5 heven
      rw [h10] at hexec
      by_cases hc : (s.reg 13#5).toNat < (s.reg 12#5).toNat
      · simp only [hc, decide_true, ↓reduceIte]; simpa [i3a, hc] using hexec
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [i3a, hc] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_base m m' s hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x00c6e563#32 hread4 hnotrvc i3a hdec hm', hb', ?_⟩
  rw [cpuStep_3a]; simpa only [decide_eq_true_eq] using hag'

private theorem step_3e {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s.pc = base + BitVec.ofNat 64 0x3e)
    (ha1 : s.reg 11#5 = addr a.out)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i3e) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i3e) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x3e (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x3e) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    have hna := aligned4_false_of_mod2 hba hwin (off := 0x3e) (by decide) (by decide)
    rw [hpc, hna] at hal; cases hal
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x3e 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    have hna := aligned4_false_of_mod2 hba hwin (off := 0x3e) (by decide) (by decide)
    rw [hpc, hna] at hal; cases hal
  have hread2 : readValue s.mem s.pc 2 = 0xe194#16 := by
    rw [hpc, img_read2 himg 0x3e (by decide), lh_3e]
  have hdec := dec_3e m hboard.bare
  have hwin_o : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_o; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega) hrw hperm_o
  have hal_o : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), ho_al]
  let pcNext := (cpuAdvance s 2).pc
  let next := setNextPC m pcNext
  have hbdNext := hboard.of_system (SystemRegistersAgree.setNextPC m pcNext)
  have hrgNext := hagree.regs.next pcNext
  have hrmNext := hagree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 13#5 11#5 0#12 hbdNext hrgNext hrmNext hwin_o hal_o
  have hret_s : (retireScalar 2 i3e).run m = .ok true (setPC written pcNext) := by
    have hexp : (executeSupported i3e).run next =
        .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 11#5, 8)))) next := by
      dsimp only [executeSupported, executeScalar, i3e]
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
    dsimp only [next, pcNext] at hexp hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexp, run_bind, hexec, run_pure]
    dsimp only [pcNext]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  have hb' : ScalarBoard (setPC written pcNext) :=
    (hbdNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pcNext)
  have hag' : StateAgrees canRead (setPC written pcNext) (cpuStep s i3e) := by
    have hr := (SailData.RegistersAgree.of_regs_eq hrgNext hregs).setPC pcNext
    refine ⟨⟨hr.pc, hr.gprs⟩, ?_⟩
    rw [cpuStep_3e]; unfold store64Mem
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using
      hram'.of_mem_eq (after := setPC written pcNext) rfl
  exact ⟨setPC written pcNext, stepScalar_rvc m (setPC written pcNext) s hagree hboard hpc_m2
    hwin2 hwin4 hmap2 hmap4 0xe194#16 hread2 (by decide) i3e hdec hret_s, hb', hag'⟩

private theorem step_40 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x40) :
    ∃ m', stepScalar.run m = .ok (some i40) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i40) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x40 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x40) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hpc]; exact hwin.offset (k := 0x40) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x40 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x40 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc, img_read2 himg 0x40 (by decide), lh_40]
  have hdec := dec_40 m hboard.bare
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i40 exp 10#5 0#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((0#6 : BitVec 6).signExtend 12).signExtend 64 = 0#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) i40 hdec hm', hb', ?_⟩
  rw [cpuStep_40]; exact hag'

private theorem step_44 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x44) :
    ∃ m', stepScalar.run m = .ok (some i44) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i44) := by
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0x44 (by decide) (by decide)
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := 0x44) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    rw [hpc]; exact hwin.offset (k := 0x44) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x44 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin 0x44 4 (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4511#16 := by
    rw [hpc, img_read2 himg 0x44 (by decide), lh_44]
  have hdec := dec_44 m hboard.bare
  let exp : instruction := .Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m s hagree hboard 2 i44 exp 10#5 4#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s hrg
        ((4#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have h0 : s.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((4#6 : BitVec 6).signExtend 12).signExtend 64 = 4#64 from by decide] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4511#16 hread2 (by decide) i44 hdec hm', hb', ?_⟩
  rw [cpuStep_44]; exact hag'

private theorem step_ret_at {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = 0x42 ∨ off = 0x46)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 72) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < 72, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within base.toNat 72 q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i42) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i42) := by
  have hoff_lt : off < 72 := by rcases hoff with rfl | rfl <;> decide
  have hoff_le : off + 2 ≤ 72 := by rcases hoff with rfl | rfl <;> decide
  have heven : off % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hmod : off % 4 = 2 := by rcases hoff with rfl | rfl <;> decide
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off hoff_lt heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := off) (size := 2) hoff_le
  have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hpc]; exact aligned4_false_of_mod2 hba hwin hoff_lt hmod
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    rw [hna] at hal; cases hal
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ => by
    rw [hpc]; exact fetch_map_72 base himgRead hwin off 2 hoff_le
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    rw [hna] at hal; cases hal
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off hoff_le]
    rcases hoff with rfl | rfl
    · exact lh_42
    · exact lh_46
  have hdec := dec_jr m hboard.bare
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hz : zreg = .Regidx 0#5 := rfl
  have hret := retire_jump_expanded m s hagree hboard 2 i42 exp (s.reg 1#5)
    (by simp [executeSupported, executeScalar, exp, zeros])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
      simpa [exp, hz] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) i42 hdec hm', hb', ?_⟩
  rw [cpuStep_42]; exact hag'

/-! ### Prefix, Loop, and Epilogue Evaluation -/

private def loopAccesses (cfg idx : Nat) : Nat → List DataAccess
  | 0 => []
  | rem + 1 =>
      ⟨false, addr (cfg + blobScheduleOffset + 16 * idx + 8), 8⟩ ::
        loopAccesses cfg (idx + 1) rem

private theorem loopAccesses_addr_within {cfg : Nat} (hfit : Fits cfg configSize) :
    ∀ {rem idx : Nat} {acc : DataAccess},
      acc ∈ loopAccesses cfg idx rem → idx + rem ≤ blobScheduleMax →
      acc.write = false ∧ acc.addresses = (List.range 8).map (fun k => acc.address + BitVec.ofNat 64 k) ∧
      ∀ k < 8, Within cfg configSize (acc.address + BitVec.ofNat 64 k) := by
  intro rem
  induction rem with
  | zero => intro _ _ h; cases h
  | succ rem ih =>
    intro idx acc hmem hbound
    simp only [loopAccesses, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · refine ⟨rfl, rfl, fun k hk => ?_⟩
      unfold Fits at hfit; unfold Within; dsimp only [Lantern.Reference.addr]
      unfold blobScheduleOffset blobScheduleMax configSize at *
      have hidx : idx < 32 := by omega
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : cfg + 408 + 16 * idx + 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cfg + 408 + 16 * idx + 8 + k < 2 ^ 64)]
      omega
    · exact ih hrest (by omega)

private def loopSteps (m : Lantern.Reference.Memory) (cfg idx rem curMax : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 =>
      let lim := blobEntryLimit m cfg idx
      let nxt := if curMax < lim then lim else curMax
      (if curMax < lim then 7 else 5) + loopSteps m cfg (idx + 1) rem' nxt

private theorem loopSteps_succ (m : Lantern.Reference.Memory) (cfg idx rem curMax : Nat) :
    loopSteps m cfg idx (rem + 1) curMax =
      (if curMax < blobEntryLimit m cfg idx then 7 else 5) +
        loopSteps m cfg (idx + 1) rem (if curMax < blobEntryLimit m cfg idx then blobEntryLimit m cfg idx else curMax) := rfl

private theorem scanMaxBlobs_succ (m : Lantern.Reference.Memory) (cfg idx rem curMax : Nat) :
    scanMaxBlobs m cfg idx (rem + 1) curMax =
      scanMaxBlobs m cfg (idx + 1) rem (if curMax < blobEntryLimit m cfg idx then blobEntryLimit m cfg idx else curMax) := rfl

private theorem loopSteps_le (m : Lantern.Reference.Memory) (cfg : Nat) :
    ∀ (rem idx curMax : Nat), loopSteps m cfg idx rem curMax ≤ 7 * rem := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [loopSteps]
  | succ rem ih =>
    intro idx curMax
    rw [loopSteps_succ]
    have hih := ih (idx + 1) (if curMax < blobEntryLimit m cfg idx then blobEntryLimit m cfg idx else curMax)
    by_cases h : curMax < blobEntryLimit m cfg idx <;> simp only [h, ↓reduceIte] at hih ⊢ <;> omega

private theorem step_epilogue {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (htb : e.textBytes = 72)
    (hwin : RAMWindow e.base 72) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 72, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat 72 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hfit_o : Fits a.out 8) (hoa : a.out % 8 = 0)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true)
    (hm_eq : ∀ p, e.cpu.mem p = m p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0)
    (curMax : Nat) (hcur : curMax < 2 ^ 64)
    (m0 : SailMachine) (s0 : CPU)
    (hboard : ScalarBoard m0) (hagree : StateAgrees canRead m0 s0)
    (hpc : s0.pc = e.base + BitVec.ofNat 64 0x26)
    (hmem : s0.mem = e.cpu.mem)
    (ha1 : s0.reg 11#5 = addr a.out)
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 curMax)
    (hra : s0.reg 1#5 = e.cpu.reg 1#5)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ fSail fCpu evs, SailWalk canRead m0 s0 fSail fCpu evs ∧
      (if sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64 then
         (fCpu.reg 10#5).toNat = Status.OK ∧
         HoldsU64 fCpu.mem a.out (sidecarFixedBytes + curMax * sidecarBlobBytes) ∧
         fCpu.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes))
       else
         (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
         fCpu.mem = e.cpu.mem) ∧
      evs.flatMap Event.accesses =
        (if sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64 then [⟨true, addr a.out, 8⟩] else []) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      evs.length =
        (if curMax * 2096 < 2 ^ 64 then
          (if sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64 then 10 else 9)
         else 6) := by
  have himg0 : ∀ i < 72, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hmem]; exact himg i hi
  -- 0x26: c.lui a3, 1
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_26 m0 s0 e.base hagree hboard hwin hba himg0 himgRead hpc
  obtain ⟨s1, hs1⟩ : ∃ s1 : CPU, s1 = cpuStep s0 i26 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x28 := by
    rw [hs1, cpuStep_26, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_26, cpuPut_mem, cpuAdvance_mem, hmem]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1, cpuStep_26, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs1, cpuStep_26, cpuPut_reg]; simp [ha2]
  have hs1_a3 : s1.reg 13#5 = 0x1000#64 := by rw [hs1, cpuStep_26, cpuPut_reg]; simp
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_26, cpuPut_reg]; simp [hra]
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1, cpuStep_26, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, _, h13, _⟩ := lp64dPreserved_ne r hr
    rw [hs1, cpuStep_26, cpuPut_reg]; simp [h0, h13, hpres r hr]
  -- 0x28: addi a3, a3, -2000
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_28 m1 s1 e.base hag1 hb1 hwin hba (hs1_mem ▸ himg) himgRead hs1_pc
  obtain ⟨s2, hs2⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i28 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x2c := by
    rw [hs2, cpuStep_28, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_28, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by rw [hs2, cpuStep_28, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs2, cpuStep_28, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = 2096#64 := by
    rw [hs2, cpuStep_28, cpuPut_reg]; simp [hs1_a3]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_28, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2, cpuStep_28, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, _, h13, _⟩ := lp64dPreserved_ne r hr
    rw [hs2, cpuStep_28, cpuPut_reg]; simp [h0, h13, hs1_pres r hr]
  -- 0x2c: mulhu a4, a2, a3
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_2c m2 s2 e.base hag2 hb2 hwin hba (hs2_mem ▸ himg) himgRead hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i2c := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x30 := by
    rw [hs3, cpuStep_2c, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_2c, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3, cpuStep_2c, cpuPut_reg]; simp [hs2_a1]
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs3, cpuStep_2c, cpuPut_reg]; simp [hs2_a2]
  have hs3_a3 : s3.reg 13#5 = 2096#64 := by rw [hs3, cpuStep_2c, cpuPut_reg]; simp [hs2_a3]
  have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 ((curMax * 2096) / 2 ^ 64) := by
    rw [hs3, cpuStep_2c, cpuPut_reg]; simp only [hs2_a2, hs2_a3]
    exact mulhu_ofNat_2096 curMax hcur
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_2c, cpuPut_reg]; simp [hs2_ra]
  have hs3_sp : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3, cpuStep_2c, cpuPut_reg]; simp [hs2_sp]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, _, _, h14⟩ := lp64dPreserved_ne r hr
    rw [hs3, cpuStep_2c, cpuPut_reg]; simp [h0, h14, hs2_pres r hr]
  -- 0x30: c.bnez a4, +20
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_30 m3 s3 e.base hag3 hb3 hwin hba (hs3_mem ▸ himg) himgRead hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i30 := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_30]; exact hs3_mem
  have hs4_a1 : s4.reg 11#5 = addr a.out := by rw [hs4, cpuStep_30]; exact hs3_a1
  have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs4, cpuStep_30]; exact hs3_a2
  have hs4_a3 : s4.reg 13#5 = 2096#64 := by rw [hs4, cpuStep_30]; exact hs3_a3
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_30]; exact hs3_ra
  have hs4_sp : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4, cpuStep_30]; exact hs3_sp
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4, cpuStep_30]; exact hs3_pres r hr
  have hzero : s3.reg 14#5 = 0#64 ↔ curMax * 2096 < 2 ^ 64 := by
    rw [hs3_a4]; exact high_zero_iff curMax 2096 hcur (by decide)
  by_cases hmul : curMax * 2096 < 2 ^ 64
  · -- Product fits in u64: c.bnez falls through to 0x32
    have ha4_z : s3.reg 14#5 = 0#64 := hzero.mpr hmul
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x32 := by
      rw [hs4, cpuStep_30, ite_eq_right (by simp [ha4_z]), cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
    -- 0x32: mul a2, a2, a3
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_32 m4 s4 e.base hag4 hb4 hwin hba (hs4_mem ▸ himg) himgRead hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i32 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x36 := by
      rw [hs5, cpuStep_32, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_32, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a1 : s5.reg 11#5 = addr a.out := by rw [hs5, cpuStep_32, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = BitVec.ofNat 64 (curMax * 2096) := by
      rw [hs5, cpuStep_32, cpuPut_reg]; simp only [hs4_a2, hs4_a3]
      exact mul_ofNat_2096 curMax hcur hmul
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_32, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5, cpuStep_32, cpuPut_reg]; simp [hs4_sp]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; obtain ⟨h0, _, _, _, h12, _, _⟩ := lp64dPreserved_ne r hr
      rw [hs5, cpuStep_32, cpuPut_reg]; simp [h0, h12, hs4_pres r hr]
    -- 0x36: addi a3, a2, 56
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_36 m5 s5 e.base hag5 hb5 hwin hba (hs5_mem ▸ himg) himgRead hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i36 := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x3a := by
      rw [hs6, cpuStep_36, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_36, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_a1 : s6.reg 11#5 = addr a.out := by rw [hs6, cpuStep_36, cpuPut_reg]; simp [hs5_a1]
    have hs6_a2 : s6.reg 12#5 = BitVec.ofNat 64 (curMax * 2096) := by rw [hs6, cpuStep_36, cpuPut_reg]; simp [hs5_a2]
    have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 (curMax * 2096) + 56#64 := by
      rw [hs6, cpuStep_36, cpuPut_reg]; simp [hs5_a2]
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_36, cpuPut_reg]; simp [hs5_ra]
    have hs6_sp : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6, cpuStep_36, cpuPut_reg]; simp [hs5_sp]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; obtain ⟨h0, _, _, _, _, h13, _⟩ := lp64dPreserved_ne r hr
      rw [hs6, cpuStep_36, cpuPut_reg]; simp [h0, h13, hs5_pres r hr]
    -- 0x3a: bltu a3, a2, +10
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_3a m6 s6 e.base hag6 hb6 hwin hba (hs6_mem ▸ himg) himgRead hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i3a := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, cpuStep_3a]; exact hs6_mem
    have hs7_a1 : s7.reg 11#5 = addr a.out := by rw [hs7, cpuStep_3a]; exact hs6_a1
    have hs7_a3 : s7.reg 13#5 = BitVec.ofNat 64 (curMax * 2096) + 56#64 := by rw [hs7, cpuStep_3a]; exact hs6_a3
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_3a]; exact hs6_ra
    have hs7_sp : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7, cpuStep_3a]; exact hs6_sp
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7, cpuStep_3a]; exact hs6_pres r hr
    have hwrap : (s6.reg 13#5).toNat < (s6.reg 12#5).toNat ↔ ¬(sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64) := by
      rw [hs6_a3, hs6_a2]
      unfold sidecarFixedBytes sidecarBlobBytes
      exact bltu_wrap_iff (curMax * 2096) hmul
    by_cases hsum : sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64
    · -- No overflow (10 steps total)
      have hnb : ¬((s6.reg 13#5).toNat < (s6.reg 12#5).toNat) := fun h => absurd hsum (hwrap.mp h)
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x3e := by
        rw [hs7, cpuStep_3a, ite_eq_right (by simp [hnb]), cpuAdvance_pc, hs6_pc, BitVec.add_assoc]; rfl
      have ha3_val : s7.reg 13#5 = BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes) := by
        rw [hs7_a3]
        unfold sidecarFixedBytes sidecarBlobBytes at hsum ⊢
        exact add_56_ofNat_eq (curMax * 2096) hsum
      -- 0x3e: c.sd a3, 0(a1)
      obtain ⟨m8, hm8, hb8, hag8⟩ := step_3e m7 s7 e.base a hfit_o hoa hag7 hb7 hwin hba
        (hs7_mem ▸ himg) himgRead hrw hs7_pc hs7_a1 hperm_o
      obtain ⟨s8, hs8⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i3e := ⟨_, rfl⟩
      rw [← hs8] at hag8
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x40 := by
        rw [hs8, cpuStep_3e, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
      have hs8_mem : s8.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes)) := by
        funext p
        rw [hs8, cpuStep_3e]; dsimp only
        rw [hs7_a1, ha3_val]
        have h7m : ∀ q, s7.mem q = m q := fun q => (congrFun hs7_mem q).trans (hm_eq q)
        simp only [store64Mem, h7m]
      have hs8_img : ∀ i < 72, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
        intro i hi
        rw [hs8_mem, store64Mem_outside m a.out _ hfit_o _ (fun hw => hdataApart _ hw (by
          unfold image; rw [htb]
          have hno := hwin.noWrap
          unfold Within
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
          omega))]
        exact (hm_eq _).symm.trans (himg i hi)
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_3e]; exact hs7_ra
      have hs8_sp : s8.reg 2#5 = s0.reg 2#5 := by rw [hs8, cpuStep_3e]; exact hs7_sp
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hs8, cpuStep_3e]; exact hs7_pres r hr
      -- 0x40: c.li a0, 0
      obtain ⟨m9, hm9, hb9, hag9⟩ := step_40 m8 s8 e.base hag8 hb8 hwin hba hs8_img himgRead hs8_pc
      obtain ⟨s9, hs9⟩ : ∃ s9 : CPU, s9 = cpuStep s8 i40 := ⟨_, rfl⟩
      rw [← hs9] at hag9
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 0x42 := by
        rw [hs9, cpuStep_40, cpuPut_pc, cpuAdvance_pc, hs8_pc, BitVec.add_assoc]; rfl
      have hs9_mem : s9.mem = s8.mem := by rw [hs9, cpuStep_40, cpuPut_mem, cpuAdvance_mem]
      have hs9_a0 : s9.reg 10#5 = 0#64 := by rw [hs9, cpuStep_40, cpuPut_reg]; simp
      have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by rw [hs9, cpuStep_40, cpuPut_reg]; simp [hs8_ra]
      have hs9_sp : s9.reg 2#5 = s0.reg 2#5 := by rw [hs9, cpuStep_40, cpuPut_reg]; simp [hs8_sp]
      have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; obtain ⟨h0, _, _, h10, _, _, _⟩ := lp64dPreserved_ne r hr
        rw [hs9, cpuStep_40, cpuPut_reg]; simp [h0, h10, hs8_pres r hr]
      -- 0x42: c.jr ra
      obtain ⟨m10, hm10, hb10, hag10⟩ := step_ret_at m9 s9 e.base 0x42 (Or.inl rfl) hag9 hb9 hwin hba
        (hs9_mem ▸ hs8_img) himgRead hs9_pc (by rw [hs9_ra]; exact hra_even)
      obtain ⟨fCpu, hfCpu⟩ : ∃ fCpu : CPU, fCpu = cpuStep s9 i42 := ⟨_, rfl⟩
      rw [← hfCpu] at hag10
      let evs : List Event :=
        [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i26, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i28, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2c, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i30, none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i32, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i36, none⟩,
         ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i3a, none⟩,
         ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i3e, none⟩,
         ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i40, none⟩,
         ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i42, none⟩]
      have hwalk : SailWalk canRead m0 s0 m10 fCpu evs :=
        .step rfl hm1 hs1 hag1 (.step rfl hm2 hs2 hag2 (.step rfl hm3 hs3 hag3
          (.step rfl hm4 hs4 hag4 (.step rfl hm5 hs5 hag5 (.step rfl hm6 hs6 hag6
            (.step rfl hm7 hs7 hag7 (.step rfl hm8 hs8 hag8 (.step rfl hm9 hs9 hag9
              (.last rfl hm10 hfCpu hag10)))))))))
      refine ⟨m10, fCpu, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hsum, ↓reduceIte]
        have hf_a0 : (fCpu.reg 10#5).toNat = Status.OK := by
          rw [hfCpu, cpuStep_42]; change (s9.reg 10#5).toNat = 0; rw [hs9_a0]; rfl
        have hf_mem : fCpu.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes)) := by
          rw [hfCpu, cpuStep_42]; exact hs9_mem.trans hs8_mem
        refine ⟨hf_a0, ⟨by omega, ?_⟩, hf_mem⟩
        rw [hf_mem, u64At_store64Mem m a.out _ hfit_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      · simp only [hsum, ↓reduceIte, evs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          dataAccessesAt, hs7_a1, List.nil_append]
      · intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp]
      · rw [hfCpu, cpuStep_42]; exact hs9_ra
      · intro r hr; rw [hfCpu, cpuStep_42]; exact hs9_pres r hr
      · simp only [hmul, hsum, ↓reduceIte, evs, List.length_cons, List.length_nil]
    · -- Sum overflow at +56 (9 steps total)
      have hb_taken : (s6.reg 13#5).toNat < (s6.reg 12#5).toNat := hwrap.mpr hsum
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x44 := by
        rw [hs7, cpuStep_3a, ite_eq_left (by simp [hb_taken]), hs6_pc, BitVec.add_assoc]; rfl
      -- 0x44: c.li a0, 4
      obtain ⟨m8, hm8, hb8, hag8⟩ := step_44 m7 s7 e.base hag7 hb7 hwin hba (hs7_mem ▸ himg) himgRead hs7_pc
      obtain ⟨s8, hs8⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i44 := ⟨_, rfl⟩
      rw [← hs8] at hag8
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 0x46 := by
        rw [hs8, cpuStep_44, cpuPut_pc, cpuAdvance_pc, hs7_pc, BitVec.add_assoc]; rfl
      have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8, cpuStep_44, cpuPut_mem, cpuAdvance_mem, hs7_mem]
      have hs8_a0 : s8.reg 10#5 = 4#64 := by rw [hs8, cpuStep_44, cpuPut_reg]; simp
      have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8, cpuStep_44, cpuPut_reg]; simp [hs7_ra]
      have hs8_sp : s8.reg 2#5 = s0.reg 2#5 := by rw [hs8, cpuStep_44, cpuPut_reg]; simp [hs7_sp]
      have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; obtain ⟨h0, _, _, h10, _, _, _⟩ := lp64dPreserved_ne r hr
        rw [hs8, cpuStep_44, cpuPut_reg]; simp [h0, h10, hs7_pres r hr]
      -- 0x46: c.jr ra
      obtain ⟨m9, hm9, hb9, hag9⟩ := step_ret_at m8 s8 e.base 0x46 (Or.inr rfl) hag8 hb8 hwin hba
        (hs8_mem ▸ himg) himgRead hs8_pc (by rw [hs8_ra]; exact hra_even)
      obtain ⟨fCpu, hfCpu⟩ : ∃ fCpu : CPU, fCpu = cpuStep s8 i42 := ⟨_, rfl⟩
      rw [← hfCpu] at hag9
      let evs : List Event :=
        [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i26, none⟩,
         ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i28, none⟩,
         ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2c, none⟩,
         ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i30, none⟩,
         ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i32, none⟩,
         ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i36, none⟩,
         ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i3a, none⟩,
         ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i44, none⟩,
         ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i42, none⟩]
      have hwalk : SailWalk canRead m0 s0 m9 fCpu evs :=
        .step rfl hm1 hs1 hag1 (.step rfl hm2 hs2 hag2 (.step rfl hm3 hs3 hag3
          (.step rfl hm4 hs4 hag4 (.step rfl hm5 hs5 hag5 (.step rfl hm6 hs6 hag6
            (.step rfl hm7 hs7 hag7 (.step rfl hm8 hs8 hag8
              (.last rfl hm9 hfCpu hag9))))))))
      refine ⟨m9, fCpu, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hsum, ↓reduceIte]
        refine ⟨by rw [hfCpu, cpuStep_42]; change (s8.reg 10#5).toNat = 4; rw [hs8_a0]; rfl, ?_⟩
        rw [hfCpu, cpuStep_42]; exact hs8_mem
      · simp only [hsum, ↓reduceIte, evs, List.flatMap_cons, List.flatMap_nil, List.append_nil, dataAccessesAt]
      · intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp]
      · rw [hfCpu, cpuStep_42]; exact hs8_ra
      · intro r hr; rw [hfCpu, cpuStep_42]; exact hs8_pres r hr
      · simp only [hmul, hsum, ↓reduceIte, evs, List.length_cons, List.length_nil]
  · -- Product overflow (6 steps total)
    have ha4_nz : s3.reg 14#5 ≠ 0#64 := fun h => absurd (hzero.mp h) hmul
    have hsum_ge : ¬(sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64) := by
      unfold sidecarBlobBytes; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x44 := by
      rw [hs4, cpuStep_30, ite_eq_left (by simp [ha4_nz]), hs3_pc, BitVec.add_assoc]; rfl
    -- 0x44: c.li a0, 4
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_44 m4 s4 e.base hag4 hb4 hwin hba (hs4_mem ▸ himg) himgRead hs4_pc
    obtain ⟨s5, hs5⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i44 := ⟨_, rfl⟩
    rw [← hs5] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x46 := by
      rw [hs5, cpuStep_44, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_44, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a0 : s5.reg 10#5 = 4#64 := by rw [hs5, cpuStep_44, cpuPut_reg]; simp
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_44, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5, cpuStep_44, cpuPut_reg]; simp [hs4_sp]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; obtain ⟨h0, _, _, h10, _, _, _⟩ := lp64dPreserved_ne r hr
      rw [hs5, cpuStep_44, cpuPut_reg]; simp [h0, h10, hs4_pres r hr]
    -- 0x46: c.jr ra
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_ret_at m5 s5 e.base 0x46 (Or.inr rfl) hag5 hb5 hwin hba
      (hs5_mem ▸ himg) himgRead hs5_pc (by rw [hs5_ra]; exact hra_even)
    obtain ⟨fCpu, hfCpu⟩ : ∃ fCpu : CPU, fCpu = cpuStep s5 i42 := ⟨_, rfl⟩
    rw [← hfCpu] at hag6
    let evs : List Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i26, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i28, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i2c, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i30, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i44, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i42, none⟩]
    have hwalk : SailWalk canRead m0 s0 m6 fCpu evs :=
      .step rfl hm1 hs1 hag1 (.step rfl hm2 hs2 hag2 (.step rfl hm3 hs3 hag3
        (.step rfl hm4 hs4 hag4 (.step rfl hm5 hs5 hag5 (.last rfl hm6 hfCpu hag6)))))
    refine ⟨m6, fCpu, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hsum_ge, ↓reduceIte]
      refine ⟨by rw [hfCpu, cpuStep_42]; change (s5.reg 10#5).toNat = 4; rw [hs5_a0]; rfl, ?_⟩
      rw [hfCpu, cpuStep_42]; exact hs5_mem
    · simp only [hsum_ge, ↓reduceIte, evs, List.flatMap_cons, List.flatMap_nil, List.append_nil, dataAccessesAt]
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
    · rw [hfCpu, cpuStep_42]; exact hs5_ra
    · intro r hr; rw [hfCpu, cpuStep_42]; exact hs5_pres r hr
    · simp only [hmul, ↓reduceIte, evs, List.length_cons, List.length_nil]

private theorem loop_step {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hwin : RAMWindow e.base 72) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 72, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat 72 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hfit_c : Fits a.config configSize) (hca : a.config % 8 = 0)
    (hm_eq : ∀ p, e.cpu.mem p = m p)
    (rem idx curMax : Nat) (hidx : idx < blobScheduleMax) (hrem : rem + 1 ≤ blobScheduleMax)
    (hcur : curMax < 2 ^ 64)
    (hperm : ∀ j < 8, canRead (addr (a.config + blobScheduleOffset + 16 * idx + 8) + BitVec.ofNat 64 j) 1 = true)
    (m0 : SailMachine) (s0 : CPU)
    (hboard : ScalarBoard m0) (hagree : StateAgrees canRead m0 s0)
    (hpc : s0.pc = e.base + BitVec.ofNat 64 0x14)
    (hmem : s0.mem = e.cpu.mem)
    (ha1 : s0.reg 11#5 = addr a.out)
    (ha2 : s0.reg 12#5 = BitVec.ofNat 64 curMax)
    (ha3 : s0.reg 13#5 = BitVec.ofNat 64 (rem + 1))
    (ht1 : s0.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * idx + 8))
    (hra : s0.reg 1#5 = e.cpu.reg 1#5)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    let nxtMax := if curMax < blobEntryLimit m a.config idx then blobEntryLimit m a.config idx else curMax
    ∃ m' s' pref,
      pref.length = (if curMax < blobEntryLimit m a.config idx then 7 else 5) ∧
      (∀ fSail fCpu evs, SailWalk canRead m' s' fSail fCpu evs →
        SailWalk canRead m0 s0 fSail fCpu (pref ++ evs)) ∧
      pref.flatMap Event.accesses = [⟨false, addr (a.config + blobScheduleOffset + 16 * idx + 8), 8⟩] ∧
      (∀ ev ∈ pref, ev.target = none) ∧
      (∀ ev ∈ pref, ev.sp = s0.reg 2#5) ∧
      nxtMax < 2 ^ 64 ∧
      ScalarBoard m' ∧ StateAgrees canRead m' s' ∧
      s'.pc = e.base + BitVec.ofNat 64 0x14 ∧
      s'.mem = e.cpu.mem ∧
      s'.reg 11#5 = addr a.out ∧
      s'.reg 12#5 = BitVec.ofNat 64 nxtMax ∧
      s'.reg 13#5 = BitVec.ofNat 64 rem ∧
      s'.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) ∧
      s'.reg 1#5 = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have himg0 : ∀ i < 72, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; rw [hmem]; exact himg i hi
  have ha3_nz : s0.reg 13#5 ≠ 0#64 := by
    intro hz
    have : (BitVec.ofNat 64 (rem + 1)).toNat = 0 := by rw [← ha3, hz]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold blobScheduleMax at hrem; omega)] at this
    omega
  -- 0x14: c.beqz a3, +18 (not taken)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_14 m0 s0 e.base hagree hboard hwin hba himg0 himgRead hpc
  obtain ⟨s1, hs1⟩ : ∃ s1 : CPU, s1 = cpuStep s0 i14 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x16 := by
    rw [hs1, cpuStep_14, ite_eq_right (by simp [ha3_nz]), cpuAdvance_pc, hpc, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_14]; exact hmem
  have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1, cpuStep_14]; exact ha1
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs1, cpuStep_14]; exact ha2
  have hs1_a3 : s1.reg 13#5 = BitVec.ofNat 64 (rem + 1) := by rw [hs1, cpuStep_14]; exact ha3
  have hs1_t1 : s1.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * idx + 8) := by rw [hs1, cpuStep_14]; exact ht1
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_14]; exact hra
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1, cpuStep_14_reg]
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1, cpuStep_14]; exact hpres r hr
  -- 0x16: ld a4, 0(t1)
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_16 m1 s1 e.base a idx hidx hfit_c hca hag1 hb1 hwin hba
    (hs1_mem ▸ himg) himgRead hrw hs1_pc hs1_t1 hperm
  obtain ⟨s2, hs2⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i16 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x1a := by
    rw [hs2, cpuStep_16, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_16, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by rw [hs2, cpuStep_16, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs2, cpuStep_16, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (rem + 1) := by rw [hs2, cpuStep_16, cpuPut_reg]; simp [hs1_a3]
  have hfit_e : Fits (a.config + blobScheduleOffset + 16 * idx + 8) 8 := by
    unfold Fits at hfit_c ⊢; unfold blobScheduleOffset blobScheduleMax configSize at *; omega
  have hs2_a4 : s2.reg 14#5 = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by
    rw [hs2, cpuStep_16, cpuPut_reg]; simp only [hs1_t1, hs1_mem]
    have hm_fn : e.cpu.mem = m := funext hm_eq
    rw [hm_fn, read64Mem_eq_ofNat_u64At m _ hfit_e]; rfl
  have hs2_t1 : s2.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * idx + 8) := by
    rw [hs2, cpuStep_16, cpuPut_reg]; simp [hs1_t1]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_16, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2, cpuStep_16, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, _, _, h14⟩ := lp64dPreserved_ne r hr
    rw [hs2, cpuStep_16, cpuPut_reg]; simp [h0, h14, hs1_pres r hr]
  -- 0x1a: c.addi t1, 16
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_1a m2 s2 e.base hag2 hb2 hwin hba (hs2_mem ▸ himg) himgRead hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i1a := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x1c := by
    rw [hs3, cpuStep_1a, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_1a, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3, cpuStep_1a, cpuPut_reg]; simp [hs2_a1]
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs3, cpuStep_1a, cpuPut_reg]; simp [hs2_a2]
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (rem + 1) := by rw [hs3, cpuStep_1a, cpuPut_reg]; simp [hs2_a3]
  have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by
    rw [hs3, cpuStep_1a, cpuPut_reg]; simp [hs2_a4]
  have hs3_t1 : s3.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by
    rw [hs3, cpuStep_1a, cpuPut_reg]; simp only [hs2_t1]
    exact add_t1_16 a.config idx hfit_c hidx
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_1a, cpuPut_reg]; simp [hs2_ra]
  have hs3_sp : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3, cpuStep_1a, cpuPut_reg]; simp [hs2_sp]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, h6, _, _, _, _⟩ := lp64dPreserved_ne r hr
    rw [hs3, cpuStep_1a, cpuPut_reg]; simp [h0, h6, hs2_pres r hr]
  -- 0x1c: c.addi a3, -1
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_1c m3 s3 e.base hag3 hb3 hwin hba (hs3_mem ▸ himg) himgRead hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i1c := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x1e := by
    rw [hs4, cpuStep_1c, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_1c, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_a1 : s4.reg 11#5 = addr a.out := by rw [hs4, cpuStep_1c, cpuPut_reg]; simp [hs3_a1]
  have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs4, cpuStep_1c, cpuPut_reg]; simp [hs3_a2]
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 rem := by
    rw [hs4, cpuStep_1c, cpuPut_reg]; simp only [hs3_a3]
    exact dec_rem_sub1 rem hrem
  have hs4_a4 : s4.reg 14#5 = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by
    rw [hs4, cpuStep_1c, cpuPut_reg]; simp [hs3_a4]
  have hs4_t1 : s4.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by
    rw [hs4, cpuStep_1c, cpuPut_reg]; simp [hs3_t1]
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_1c, cpuPut_reg]; simp [hs3_ra]
  have hs4_sp : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4, cpuStep_1c, cpuPut_reg]; simp [hs3_sp]
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, _, h13, _⟩ := lp64dPreserved_ne r hr
    rw [hs4, cpuStep_1c, cpuPut_reg]; simp [h0, h13, hs3_pres r hr]
  -- 0x1e: bgeu a2, a4, -10
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_1e m4 s4 e.base hag4 hb4 hwin hba (hs4_mem ▸ himg) himgRead hs4_pc
  obtain ⟨s5, hs5⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i1e := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_1e]; exact hs4_mem
  have hs5_a1 : s5.reg 11#5 = addr a.out := by rw [hs5, cpuStep_1e]; exact hs4_a1
  have hs5_a2 : s5.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs5, cpuStep_1e]; exact hs4_a2
  have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 rem := by rw [hs5, cpuStep_1e]; exact hs4_a3
  have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by rw [hs5, cpuStep_1e]; exact hs4_a4
  have hs5_t1 : s5.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by rw [hs5, cpuStep_1e]; exact hs4_t1
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_1e]; exact hs4_ra
  have hs5_sp : s5.reg 2#5 = s0.reg 2#5 := by rw [hs5, cpuStep_1e]; exact hs4_sp
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs5, cpuStep_1e]; exact hs4_pres r hr
  have hlim_lt : blobEntryLimit m a.config idx < 2 ^ 64 := ComputeMaxDataColumnSidecarSize.u64At_lt m _
  have hcond : (s4.reg 14#5).toNat ≤ (s4.reg 12#5).toNat ↔ ¬(curMax < blobEntryLimit m a.config idx) := by
    rw [hs4_a4, hs4_a2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlim_lt, Nat.mod_eq_of_lt hcur]
    omega
  have hacc1 : dataAccessesAt s1 i16 = [⟨false, addr (a.config + blobScheduleOffset + 16 * idx + 8), 8⟩] := by
    simp [dataAccessesAt, hs1_t1]
  by_cases hupd : curMax < blobEntryLimit m a.config idx
  · -- Update curMax (7 steps)
    have hnb : ¬((s4.reg 14#5).toNat ≤ (s4.reg 12#5).toNat) := fun h => absurd hupd (hcond.mp h)
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x22 := by
      rw [hs5, cpuStep_1e, ite_eq_right (by simp [hnb]), cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
    -- 0x22: c.mv a2, a4
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_22 m5 s5 e.base hag5 hb5 hwin hba (hs5_mem ▸ himg) himgRead hs5_pc
    obtain ⟨s6, hs6⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i22 := ⟨_, rfl⟩
    rw [← hs6] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x24 := by
      rw [hs6, cpuStep_22, cpuPut_pc, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6, cpuStep_22, cpuPut_mem, cpuAdvance_mem, hs5_mem]
    have hs6_a1 : s6.reg 11#5 = addr a.out := by rw [hs6, cpuStep_22, cpuPut_reg]; simp [hs5_a1]
    have hs6_a2 : s6.reg 12#5 = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by
      rw [hs6, cpuStep_22, cpuPut_reg]; simp [hs5_a4]
    have hs6_a3 : s6.reg 13#5 = BitVec.ofNat 64 rem := by rw [hs6, cpuStep_22, cpuPut_reg]; simp [hs5_a3]
    have hs6_t1 : s6.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by
      rw [hs6, cpuStep_22, cpuPut_reg]; simp [hs5_t1]
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6, cpuStep_22, cpuPut_reg]; simp [hs5_ra]
    have hs6_sp : s6.reg 2#5 = s0.reg 2#5 := by rw [hs6, cpuStep_22, cpuPut_reg]; simp [hs5_sp]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; obtain ⟨h0, _, _, _, h12, _, _⟩ := lp64dPreserved_ne r hr
      rw [hs6, cpuStep_22, cpuPut_reg]; simp [h0, h12, hs5_pres r hr]
    -- 0x24: c.j -16 -> 0x14
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_24 m6 s6 e.base hag6 hb6 hwin hba (hs6_mem ▸ himg) himgRead hs6_pc
    obtain ⟨s7, hs7⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i24 := ⟨_, rfl⟩
    rw [← hs7] at hag7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs7, cpuStep_24, hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7, cpuStep_24]; exact hs6_mem
    have hs7_a1 : s7.reg 11#5 = addr a.out := by rw [hs7, cpuStep_24_reg]; exact hs6_a1
    have hs7_a2 : s7.reg 12#5 = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by rw [hs7, cpuStep_24_reg]; exact hs6_a2
    have hs7_a3 : s7.reg 13#5 = BitVec.ofNat 64 rem := by rw [hs7, cpuStep_24_reg]; exact hs6_a3
    have hs7_t1 : s7.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by rw [hs7, cpuStep_24_reg]; exact hs6_t1
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7, cpuStep_24_reg]; exact hs6_ra
    have hs7_sp : s7.reg 2#5 = s0.reg 2#5 := by rw [hs7, cpuStep_24_reg]; exact hs6_sp
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7, cpuStep_24_reg]; exact hs6_pres r hr
    let pref : List Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i14, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i16, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i1a, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i1c, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i1e, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i22, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i24, none⟩]
    refine ⟨m7, s7, pref, by simp [pref, hupd], ?_, ?_, ?_, ?_, ?_, hb7, hag7, hs7_pc, hs7_mem,
      hs7_a1, by simp [hupd, hs7_a2], hs7_a3, hs7_t1, hs7_ra, hs7_pres⟩
    · intro fSail fCpu evs hwalk
      exact .step rfl hm1 hs1 hag1 (.step rfl hm2 hs2 hag2 (.step rfl hm3 hs3 hag3
        (.step rfl hm4 hs4 hag4 (.step rfl hm5 hs5 hag5 (.step rfl hm6 hs6 hag6
          (.step rfl hm7 hs7 hag7 hwalk))))))
    · simp only [pref, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hacc1]
      simp [dataAccessesAt]
    · intro ev hev
      simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro ev hev
      simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp]
    · simpa [hupd] using hlim_lt
  · -- Keep curMax (5 steps)
    have hb_taken : (s4.reg 14#5).toNat ≤ (s4.reg 12#5).toNat := hcond.mpr hupd
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x14 := by
      rw [hs5, cpuStep_1e, ite_eq_left (by simp [hb_taken]), hs4_pc, BitVec.add_assoc]; rfl
    let pref : List Event :=
      [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i14, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i16, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i1a, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i1c, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i1e, none⟩]
    refine ⟨m5, s5, pref, by simp [pref, hupd], ?_, ?_, ?_, ?_, ?_, hb5, hag5, hs5_pc, hs5_mem,
      hs5_a1, by simp [hupd, hs5_a2], hs5_a3, hs5_t1, hs5_ra, hs5_pres⟩
    · intro fSail fCpu evs hwalk
      exact .step rfl hm1 hs1 hag1 (.step rfl hm2 hs2 hag2 (.step rfl hm3 hs3 hag3
        (.step rfl hm4 hs4 hag4 (.step rfl hm5 hs5 hag5 hwalk))))
    · simp only [pref, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hacc1]
      simp [dataAccessesAt]
    · intro ev hev
      simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro ev hev
      simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp]
    · simpa [hupd] using hcur

private theorem loop_eval {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (htb : e.textBytes = 72)
    (hwin : RAMWindow e.base 72) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 72, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat 72 q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hfit_c : Fits a.config configSize) (hfit_o : Fits a.out 8)
    (hca : a.config % 8 = 0) (hoa : a.out % 8 = 0)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hreadPerm : ∀ p, spec.readable m a p → canRead p 1 = true)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true)
    (hm_eq : ∀ p, e.cpu.mem p = m p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ (rem idx curMax : Nat) (m0 : SailMachine) (s0 : CPU),
      idx + rem = blobScheduleCount m a.config →
      blobScheduleCount m a.config ≤ blobScheduleMax →
      curMax < 2 ^ 64 →
      ScalarBoard m0 → StateAgrees canRead m0 s0 →
      s0.pc = e.base + BitVec.ofNat 64 0x14 →
      s0.mem = e.cpu.mem →
      s0.reg 11#5 = addr a.out →
      s0.reg 12#5 = BitVec.ofNat 64 curMax →
      s0.reg 13#5 = BitVec.ofNat 64 rem →
      s0.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * idx + 8) →
      s0.reg 1#5 = e.cpu.reg 1#5 →
      (∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ fSail fCpu evs, SailWalk canRead m0 s0 fSail fCpu evs ∧
        (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then
           (fCpu.reg 10#5).toNat = Status.OK ∧
           HoldsU64 fCpu.mem a.out (sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes) ∧
           fCpu.mem = store64Mem m (addr a.out)
             (BitVec.ofNat 64 (sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes))
         else
           (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
           fCpu.mem = e.cpu.mem) ∧
        evs.flatMap Event.accesses =
          loopAccesses a.config idx rem ++
            (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then
               [⟨true, addr a.out, 8⟩]
             else []) ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.sp = s0.reg 2#5) ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        evs.length = loopSteps m a.config idx rem curMax + 1 +
          (if scanMaxBlobs m a.config idx rem curMax * 2096 < 2 ^ 64 then
            (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then 10 else 9)
           else 6) := by
  intro rem
  induction rem with
  | zero =>
    intro idx curMax m0 s0 _ _ hcur hbd hag hpc hmem ha1 ha2 ha3 _ hra hpres
    have himg0 : ∀ i < 72, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
      intro i hi; rw [hmem]; exact himg i hi
    obtain ⟨m1, hm1, hb1, hag1⟩ := step_14 m0 s0 e.base hag hbd hwin hba himg0 himgRead hpc
    obtain ⟨s1, hs1⟩ : ∃ s1 : CPU, s1 = cpuStep s0 i14 := ⟨_, rfl⟩
    rw [← hs1] at hag1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x26 := by
      rw [hs1, cpuStep_14, ite_eq_left (by simp [ha3]), hpc, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_14]; exact hmem
    have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1, cpuStep_14]; exact ha1
    have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 curMax := by rw [hs1, cpuStep_14]; exact ha2
    have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_14]; exact hra
    have hs1_sp : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1, cpuStep_14_reg]
    have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs1, cpuStep_14]; exact hpres r hr
    obtain ⟨fSail, fCpu, evs, hwalk, hres, hacc, hca_e, hsp_e, hpc_f, hpres_f, hlen⟩ :=
      step_epilogue e m a htb hwin hba himg himgRead hrw hfit_o hoa hdataApart hperm_o hm_eq hra_even
        curMax hcur m1 s1 hb1 hag1 hs1_pc hs1_mem hs1_a1 hs1_a2 hs1_ra hs1_pres
    refine ⟨fSail, fCpu, ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i14, none⟩ :: evs,
      .step rfl hm1 hs1 hag1 hwalk, ?_, ?_, ?_, ?_, hpc_f, hpres_f, ?_⟩
    · dsimp only [scanMaxBlobs]; exact hres
    · simp only [loopAccesses, List.nil_append, List.flatMap_cons, dataAccessesAt]
      dsimp only [scanMaxBlobs]; exact hacc
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hrest
      · rfl
      · exact hca_e ev hrest
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hrest
      · rfl
      · rw [hs1_sp] at hsp_e; exact hsp_e ev hrest
    · rw [List.length_cons, hlen]; unfold scanMaxBlobs loopSteps; omega
  | succ rem ih =>
    intro idx curMax m0 s0 hidx hcnt hcur hbd hag hpc hmem ha1 ha2 ha3 ht1 hra hpres
    have hperm_e : ∀ j < 8, canRead (addr (a.config + blobScheduleOffset + 16 * idx + 8) + BitVec.ofNat 64 j) 1 = true := by
      intro j hj
      apply hreadPerm
      change Within a.config configSize (addr (a.config + blobScheduleOffset + 16 * idx + 8) + BitVec.ofNat 64 j)
      unfold Fits at hfit_c; unfold Within; dsimp only [Lantern.Reference.addr]
      unfold blobScheduleOffset blobScheduleMax configSize at *
      have hidx_lt : idx < 32 := by omega
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * idx + 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * idx + 8 + j < 2 ^ 64)]
      omega
    let nxtMax := if curMax < blobEntryLimit m a.config idx then blobEntryLimit m a.config idx else curMax
    obtain ⟨m', s', pref, hplen, hwalk_ext, hacc_pref, hca_pref, hsp_pref, hnxt_lt,
        hb', hag', hs'_pc, hs'_mem, hs'_a1, hs'_a2, hs'_a3, hs'_t1, hs'_ra, hs'_pres⟩ :=
      loop_step e m a hwin hba himg himgRead hrw hfit_c hca hm_eq rem idx curMax
        (by omega) (by omega) hcur hperm_e m0 s0 hbd hag hpc hmem ha1 ha2 ha3 ht1 hra hpres
    obtain ⟨fSail, fCpu, evs, hwalk, hres, hacc, hca_e, hsp_e, hpc_f, hpres_f, hlen⟩ :=
      ih (idx + 1) nxtMax m' s' (by omega) hcnt hnxt_lt hb' hag'
        hs'_pc hs'_mem hs'_a1 hs'_a2 hs'_a3 hs'_t1 hs'_ra hs'_pres
    refine ⟨fSail, fCpu, pref ++ evs, hwalk_ext fSail fCpu evs hwalk, ?_, ?_, ?_, ?_, hpc_f, hpres_f, ?_⟩
    · rw [scanMaxBlobs_succ]; exact hres
    · rw [List.flatMap_append, hacc_pref, hacc]
      simp only [loopAccesses, scanMaxBlobs_succ, nxtMax, List.cons_append, List.nil_append]; rfl
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hca_pref ev h1
      · exact hca_e ev h2
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hsp_pref ev h1
      · have hs'_sp_eq : s'.reg 2#5 = s0.reg 2#5 := by
          have h2in : 2 ∈ lp64dPreservedRegs := by simp [lp64dPreservedRegs]
          rw [hs'_pres 2 h2in, hpres 2 h2in]
        rw [hs'_sp_eq] at hsp_e; exact hsp_e ev h2
    · dsimp only [nxtMax] at hlen
      rw [List.length_append, hplen, hlen, loopSteps_succ, scanMaxBlobs_succ]
      by_cases hc : curMax < blobEntryLimit m a.config idx <;> simp only [hc, ↓reduceIte] <;> omega

private theorem prefix_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hwin : RAMWindow e.base 72) (hba : e.base.toNat % 4 = 0)
    (himg : ∀ i < 72, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (himgRead : ∀ q, Within e.base.toNat 72 q → e.canRead q 1 = true)
    (hrw : ∀ q, e.canRead q 1 = true → RAMWindow q 1)
    (hboard : ScalarBoard e.sail) (hagree : StateAgrees e.canRead e.sail e.cpu)
    (hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0x00)
    (ha0 : e.cpu.reg 10#5 = addr a.config)
    (ha1 : e.cpu.reg 11#5 = addr a.out)
    (hm_eq : ∀ p, e.cpu.mem p = m p)
    (hfit_c : Fits a.config configSize) (hca : a.config % 8 = 0)
    (hcnt_max : blobScheduleCount m a.config ≤ blobScheduleMax)
    (hreadPerm : ∀ p, spec.readable m a p → e.canRead p 1 = true) :
    ∃ m5 s5 pref,
      pref.length = 5 ∧
      (∀ fSail fCpu evs, SailWalk e.canRead m5 s5 fSail fCpu evs →
        SailWalk e.canRead e.sail e.cpu fSail fCpu (pref ++ evs)) ∧
      pref.flatMap Event.accesses =
        [⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
         ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] ∧
      (∀ ev ∈ pref, ev.target = none) ∧
      (∀ ev ∈ pref, ev.sp = e.cpu.reg 2#5) ∧
      ScalarBoard m5 ∧ StateAgrees e.canRead m5 s5 ∧
      s5.pc = e.base + BitVec.ofNat 64 0x14 ∧
      s5.mem = e.cpu.mem ∧
      s5.reg 11#5 = addr a.out ∧
      s5.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) ∧
      s5.reg 13#5 = BitVec.ofNat 64 (blobScheduleCount m a.config) ∧
      s5.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * 0 + 8) ∧
      s5.reg 1#5 = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  have hfit_el : Fits (a.config + maxBlobsPerBlockElectraOffset) 8 := by
    unfold Fits at hfit_c ⊢; unfold maxBlobsPerBlockElectraOffset configSize at *; omega
  have hfit_cnt : Fits (a.config + blobScheduleCountOffset) 8 := by
    unfold Fits at hfit_c ⊢; unfold blobScheduleCountOffset configSize at *; omega
  have hal_el : (a.config + maxBlobsPerBlockElectraOffset) % 8 = 0 := by
    unfold maxBlobsPerBlockElectraOffset; omega
  have hal_cnt : (a.config + blobScheduleCountOffset) % 8 = 0 := by
    unfold blobScheduleCountOffset; omega
  have hperm_el : ∀ j < 8, e.canRead (addr (a.config + maxBlobsPerBlockElectraOffset) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hreadPerm
    change Within a.config configSize (addr (a.config + maxBlobsPerBlockElectraOffset) + BitVec.ofNat 64 j)
    unfold Fits at hfit_el; unfold Within; dsimp only [Lantern.Reference.addr]
    unfold maxBlobsPerBlockElectraOffset configSize at *
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config + 208 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 208 + j < 2 ^ 64)]
    omega
  have hperm_cnt : ∀ j < 8, e.canRead (addr (a.config + blobScheduleCountOffset) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj; apply hreadPerm
    change Within a.config configSize (addr (a.config + blobScheduleCountOffset) + BitVec.ofNat 64 j)
    unfold Fits at hfit_cnt; unfold Within; dsimp only [Lantern.Reference.addr]
    unfold blobScheduleCountOffset configSize at *
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config + 400 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 400 + j < 2 ^ 64)]
    omega
  -- Step 0 (0x00): c.ld a2, 0xd0(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 e.sail e.cpu e.base a hfit_el hal_el hagree hboard
    hwin hba himg himgRead hrw hpc0 ha0 hperm_el
  obtain ⟨s1, hs1⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by
    rw [hs1, cpuStep_00, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_00, cpuPut_mem, cpuAdvance_mem]
  have hs1_a0 : s1.reg 10#5 = addr a.config := by rw [hs1, cpuStep_00, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by rw [hs1, cpuStep_00, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    have hadd : addr a.config + 208#64 = addr (a.config + maxBlobsPerBlockElectraOffset) := by
      simpa [maxBlobsPerBlockElectraOffset] using
        addr_add_nat a.config 208 (by unfold Fits maxBlobsPerBlockElectraOffset at hfit_el; omega)
    have hm_fn : e.cpu.mem = m := funext hm_eq
    rw [hs1, cpuStep_00, cpuPut_reg]
    simp [ha0, hadd, hm_fn, read64Mem_eq_ofNat_u64At m _ hfit_el]
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1, cpuStep_00, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1, cpuStep_00, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, h12, _, _⟩ := lp64dPreserved_ne r hr
    rw [hs1, cpuStep_00, cpuPut_reg]; simp [h0, h12]
  -- Step 1 (0x02): ld a3, 0x190(a0)
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_02 m1 s1 e.base a hfit_cnt hal_cnt hag1 hb1
    hwin hba (hs1_mem ▸ himg) himgRead hrw hs1_pc hs1_a0 hperm_cnt
  obtain ⟨s2, hs2⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  rw [← hs2] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by
    rw [hs2, cpuStep_02, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_02, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_a0 : s2.reg 10#5 = addr a.config := by rw [hs2, cpuStep_02, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by rw [hs2, cpuStep_02, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs2, cpuStep_02, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs2, cpuStep_02, cpuPut_reg]; simp only [hs1_a0, hs1_mem]
    have hadd : addr a.config + 400#64 = addr (a.config + blobScheduleCountOffset) := by
      simpa [blobScheduleCountOffset] using
        addr_add_nat a.config 400 (by unfold Fits blobScheduleCountOffset at hfit_cnt; omega)
    have hm_fn : e.cpu.mem = m := funext hm_eq
    rw [hadd, hm_fn, read64Mem_eq_ofNat_u64At m _ hfit_cnt]; rfl
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2, cpuStep_02, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by rw [hs2, cpuStep_02, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, _, _, _, h13, _⟩ := lp64dPreserved_ne r hr
    rw [hs2, cpuStep_02, cpuPut_reg]; simp [h0, h13, hs1_pres r hr]
  -- Step 2 (0x06): addi t0, x0, 32
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_06 m2 s2 e.base hag2 hb2 hwin hba (hs2_mem ▸ himg) himgRead hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i06 := ⟨_, rfl⟩
  rw [← hs3] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
    rw [hs3, cpuStep_06, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]; rfl
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3, cpuStep_06, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_a0 : s3.reg 10#5 = addr a.config := by rw [hs3, cpuStep_06, cpuPut_reg]; simp [hs2_a0]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3, cpuStep_06, cpuPut_reg]; simp [hs2_a1]
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs3, cpuStep_06, cpuPut_reg]; simp [hs2_a2]
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs3, cpuStep_06, cpuPut_reg]; simp [hs2_a3]
  have hs3_t0 : s3.reg 5#5 = 32#64 := by rw [hs3, cpuStep_06, cpuPut_reg]; simp
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3, cpuStep_06, cpuPut_reg]; simp [hs2_ra]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3, cpuStep_06, cpuPut_reg]; simp [hs2_sp]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, h5, _, _, _, _, _⟩ := lp64dPreserved_ne r hr
    rw [hs3, cpuStep_06, cpuPut_reg]; simp [h0, h5, hs2_pres r hr]
  -- Step 3 (0x0a): bgeu t0, a3, +6
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_0a m3 s3 e.base hag3 hb3 hwin hba (hs3_mem ▸ himg) himgRead hs3_pc
  obtain ⟨s4, hs4⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i0a := ⟨_, rfl⟩
  rw [← hs4] at hag4
  have hble : (s3.reg 13#5).toNat ≤ (s3.reg 5#5).toNat := by
    rw [hs3_a3, hs3_t0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold blobScheduleCount; exact ComputeMaxDataColumnSidecarSize.u64At_lt m _),
      show (32#64 : Addr).toNat = 32 from rfl]
    exact hcnt_max
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x10 := by
    rw [hs4, cpuStep_0a, ite_eq_left (by simp [hble]), hs3_pc, BitVec.add_assoc]; rfl
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4, cpuStep_0a]; exact hs3_mem
  have hs4_a0 : s4.reg 10#5 = addr a.config := by rw [hs4, cpuStep_0a]; exact hs3_a0
  have hs4_a1 : s4.reg 11#5 = addr a.out := by rw [hs4, cpuStep_0a]; exact hs3_a1
  have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs4, cpuStep_0a]; exact hs3_a2
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs4, cpuStep_0a]; exact hs3_a3
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4, cpuStep_0a]; exact hs3_ra
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := by rw [hs4, cpuStep_0a]; exact hs3_sp
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs4, cpuStep_0a]; exact hs3_pres r hr
  -- Step 4 (0x10): addi t1, a0, 0x1a0
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_10 m4 s4 e.base hag4 hb4 hwin hba (hs4_mem ▸ himg) himgRead hs4_pc
  obtain ⟨s5, hs5⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i10 := ⟨_, rfl⟩
  rw [← hs5] at hag5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x14 := by
    rw [hs5, cpuStep_10, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]; rfl
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5, cpuStep_10, cpuPut_mem, cpuAdvance_mem, hs4_mem]
  have hs5_a1 : s5.reg 11#5 = addr a.out := by rw [hs5, cpuStep_10, cpuPut_reg]; simp [hs4_a1]
  have hs5_a2 : s5.reg 12#5 = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs5, cpuStep_10, cpuPut_reg]; simp [hs4_a2]
  have hs5_a3 : s5.reg 13#5 = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs5, cpuStep_10, cpuPut_reg]; simp [hs4_a3]
  have hs5_t1 : s5.reg 6#5 = addr (a.config + blobScheduleOffset + 16 * 0 + 8) := by
    rw [hs5, cpuStep_10, cpuPut_reg]; simp [hs4_a0]
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit_c; dsimp only [Lantern.Reference.addr]; unfold blobScheduleOffset configSize at *
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 416 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * 0 + 8 < 2 ^ 64)]
  have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5, cpuStep_10, cpuPut_reg]; simp [hs4_ra]
  have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5, cpuStep_10, cpuPut_reg]; simp [hs4_sp]
  have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; obtain ⟨h0, _, h6, _, _, _, _⟩ := lp64dPreserved_ne r hr
    rw [hs5, cpuStep_10, cpuPut_reg]; simp [h0, h6, hs4_pres r hr]
  have hacc0 : dataAccessesAt e.cpu i00 = [⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩] := by
    simp only [dataAccessesAt, ha0]
    rw [show addr a.config + 208#64 = addr (a.config + maxBlobsPerBlockElectraOffset) from by
      simpa [maxBlobsPerBlockElectraOffset] using
        addr_add_nat a.config 208 (by unfold Fits maxBlobsPerBlockElectraOffset at hfit_el; omega)]
  have hacc1 : dataAccessesAt s1 i02 = [⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] := by
    simp only [dataAccessesAt, hs1_a0]
    rw [show addr a.config + 400#64 = addr (a.config + blobScheduleCountOffset) from by
      simpa [blobScheduleCountOffset] using
        addr_add_nat a.config 400 (by unfold Fits blobScheduleCountOffset at hfit_cnt; omega)]
  let pref : List Event :=
    [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i02, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i06, none⟩,
     ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0a, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i10, none⟩]
  refine ⟨m5, s5, pref, by simp [pref], ?_, ?_, ?_, ?_, hb5, hag5, hs5_pc, hs5_mem,
    hs5_a1, hs5_a2, hs5_a3, hs5_t1, hs5_ra, hs5_pres⟩
  · intro fSail fCpu evs hwalk
    exact .step rfl hm1 hs1 hag1 (.step rfl hm2 hs2 hag2 (.step rfl hm3 hs3 hag3
      (.step rfl hm4 hs4 hag4 (.step rfl hm5 hs5 hag5 hwalk))))
  · simp only [pref, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hacc0, hacc1]
    simp [dataAccessesAt]
  · intro ev hev
    simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro ev hev
    simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;>
      simp [hs1_sp, hs2_sp, hs3_sp, hs4_sp]

/-! ### Full Function Evaluation & Contract Theorems -/

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2000000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs,
      SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e fCpu evs) ∧
      Contract.Returned e ⟨fSail, fCpu⟩ ∧
      Contract.dataBytes e false evs =
        ((([⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
            ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] : List DataAccess) ++
          loopAccesses a.config 0 (blobScheduleCount m a.config)).flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
           (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
             (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
         else []) ∧
      evs.length = 5 + loopSteps m a.config 0 (blobScheduleCount m a.config)
        (u64At m (a.config + maxBlobsPerBlockElectraOffset)) + 1 +
        (if maxBlobs m a.config * 2096 < 2 ^ 64 then
          (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then 10 else 9)
         else 6) := by
  obtain ⟨htb, heoff, hboard_eq, hagree_eq, hplaced_eq, himgRead_eq, hrw, _hexec⟩ := hfix
  have hboard : ScalarBoard e.sail := hboard_eq.mp hadm.board
  have hagree : StateAgrees e.canRead e.sail e.cpu := hagree_eq.mp hadm.view
  have hplaced : RAMWindow e.base 72 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 72, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hplaced_eq.mp hadm.placed
  have himgRead : ∀ p, Within e.base.toNat 72 p → e.canRead p 1 = true := himgRead_eq.mp hadm.imageRead
  obtain ⟨hwin, hba, himg⟩ := hplaced
  obtain ⟨hca, hoa, hfit_c, hfit_o, _hapart, hcnt_max⟩ := hent
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0x00 := by simpa [heoff] using hadm.pc
  have hm_eq := hadm.memory
  have harg0 : 0 < (argsList a).length := by simp [argsList, ComputeMaxDataColumnSidecarSize.argsList]
  have harg1 : 1 < (argsList a).length := by simp [argsList, ComputeMaxDataColumnSidecarSize.argsList]
  have ha0 : e.cpu.reg 10#5 = addr a.config := by
    have hr := hadm.argRegs 0 harg0
    simpa [argsList, ComputeMaxDataColumnSidecarSize.argsList, addr, Lantern.Reference.addr] using hr
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    have hr := hadm.argRegs 1 harg1
    simpa [argsList, ComputeMaxDataColumnSidecarSize.argsList, addr, Lantern.Reference.addr] using hr
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    exact (hadm.writePerm (addr a.out + BitVec.ofNat 64 j) (by
      change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      unfold Fits at hfit_o; unfold Within; dsimp only [Lantern.Reference.addr]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
      omega)).1
  obtain ⟨m5, s5, pref, hplen, hwalk_pref, hacc_pref, hca_pref, hsp_pref,
      hb5, hag5, hs5_pc, hs5_mem, hs5_a1, hs5_a2, hs5_a3, hs5_t1, hs5_ra, hs5_pres⟩ :=
    prefix_eval e m a hwin hba himg himgRead hrw hboard hagree hpc0 ha0 ha1 hm_eq
      hfit_c hca hcnt_max hadm.readPerm
  obtain ⟨fSail, fCpu, evs, hwalk, hres, hacc, hca_e, hsp_e, hpc_f, hpres_f, hlen⟩ :=
    loop_eval e m a htb hwin hba himg himgRead hrw hfit_c hfit_o hca hoa hadm.dataApart hadm.readPerm
      hperm_o hm_eq hadm.raEven (blobScheduleCount m a.config) 0
      (u64At m (a.config + maxBlobsPerBlockElectraOffset)) m5 s5 (Nat.zero_add _) hcnt_max
      (ComputeMaxDataColumnSidecarSize.u64At_lt m _) hb5 hag5 hs5_pc hs5_mem hs5_a1 hs5_a2
      hs5_a3 hs5_t1 hs5_ra hs5_pres
  let evs0 := pref ++ evs
  have hwalk0 : SailWalk e.canRead e.sail e.cpu fSail fCpu evs0 := hwalk_pref fSail fCpu evs hwalk
  have hacc0 : evs0.flatMap Event.accesses =
      [⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
       ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] ++
      loopAccesses a.config 0 (blobScheduleCount m a.config) ++
      (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
         [⟨true, addr a.out, 8⟩]
       else []) := by
    change (pref ++ evs).flatMap Event.accesses = _
    rw [List.flatMap_append, hacc_pref, hacc, ← List.append_assoc]
    rfl
  have hca0 : ∀ ev ∈ evs0, ev.target = none := by
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hca_pref ev h1
    · exact hca_e ev h2
  have hsp0 : ∀ ev ∈ evs0, ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hsp_pref ev h1
    · have h2in : 2 ∈ lp64dPreservedRegs := by simp [lp64dPreservedRegs]
      rw [← hs5_pres 2 h2in]; exact hsp_e ev h2
  have hlen0 : evs0.length = 5 + loopSteps m a.config 0 (blobScheduleCount m a.config)
        (u64At m (a.config + maxBlobsPerBlockElectraOffset)) + 1 +
      (if maxBlobs m a.config * 2096 < 2 ^ 64 then
        (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then 10 else 9)
       else 6) := by
    rw [show evs0 = pref ++ evs from rfl, List.length_append, hplen, hlen]
    unfold maxBlobs
    rw [Nat.add_assoc 5 (loopSteps m a.config 0 (blobScheduleCount m a.config) _) 1, Nat.add_assoc 5]
  have hres' :
      (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
         (fCpu.reg 10#5).toNat = Status.OK ∧
         HoldsU64 fCpu.mem a.out (sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes) ∧
         fCpu.mem = store64Mem m (addr a.out)
           (BitVec.ofNat 64 (sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes))
       else
         (fCpu.reg 10#5).toNat = Status.INVALID_OVERFLOW ∧
         fCpu.mem = e.cpu.mem) := hres
  have hreads_eq : Contract.dataBytes e false evs0 =
      ((([⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
          ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] : List DataAccess) ++
        loopAccesses a.config 0 (blobScheduleCount m a.config)).flatMap DataAccess.addresses).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
    dsimp only [Contract.dataBytes]
    rw [hacc0]
    have hpre_rd : (([⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
          ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] : List DataAccess) ++
        loopAccesses a.config 0 (blobScheduleCount m a.config)).filter (fun a => a.write == false) =
        ([⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
          ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] : List DataAccess) ++
        loopAccesses a.config 0 (blobScheduleCount m a.config) := by
      rw [List.filter_eq_self]
      intro acc hmem
      rcases List.mem_append.mp hmem with hhdr | hloop
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhdr
        rcases hhdr with rfl | rfl <;> rfl
      · have hw := (loopAccesses_addr_within hfit_c hloop (by omega)).1
        simp [hw]
    rw [List.filter_append, hpre_rd]
    split <;> simp
  have hwrites_eq : Contract.dataBytes e true evs0 =
      (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
         (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
           (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
       else []) := by
    dsimp only [Contract.dataBytes]
    rw [hacc0]
    have hpre_nil : (([⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
        ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] : List DataAccess) ++
        loopAccesses a.config 0 (blobScheduleCount m a.config)).filter (fun a => a.write == true) = [] := by
      rw [List.filter_eq_nil_iff]
      intro acc hmem
      rcases List.mem_append.mp hmem with hhdr | hloop
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhdr
        rcases hhdr with rfl | rfl <;> simp
      · have hw := (loopAccesses_addr_within hfit_c hloop (by omega)).1
        simp [hw]
    rw [List.filter_append, hpre_nil, List.nil_append]
    split <;> simp
  have hret : Contract.Returned e ⟨fSail, fCpu⟩ := ⟨hpc_f, hpres_f⟩
  refine ⟨fSail, fCpu, evs0, hwalk0, ?_, hret, hreads_eq, hwrites_eq, hlen0⟩
  dsimp only [Contract.project]
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := fun _ => rfl
      calls := by
        have hc : Contract.calls e evs0 = [] := by
          unfold Contract.calls
          rw [List.filterMap_eq_nil_iff]
          intro ev hev; simp [hca0 ev hev]
        rw [hc]; intro _ hc'; simp at hc'
      stack := by
        have hs : Contract.stackUse e evs0 = 0 := by
          apply stackUse_eq_zero_of_sp e evs0
          intro ev hev; exact hsp0 ev hev
        rw [hs]; exact Nat.zero_le _
      steps := by
        dsimp only
        rw [hlen0]
        unfold stepBound
        have hls := loopSteps_le m a.config (blobScheduleCount m a.config) 0
          (u64At m (a.config + maxBlobsPerBlockElectraOffset))
        unfold blobScheduleMax at hcnt_max
        split
        · split <;> omega
        · omega
      effects := rfl }
  · change result m a (fCpu.reg 10).toNat fCpu.mem
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · rw [result_no_overflow hsum]
      simp only [hsum, ↓reduceIte] at hres'
      exact ⟨hres'.1, hres'.2.1⟩
    · rw [result_overflow (by omega)]
      simp only [hsum, ↓reduceIte] at hres'
      refine ⟨hres'.1, fun p => by rw [hres'.2]; exact hm_eq p⟩
  · intro p hp
    rw [hwrites_eq] at hp
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · simp only [hsum, ↓reduceIte, List.mem_filter, Bool.and_eq_true] at hp
      have hp1 := hp.1
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩
      rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
      refine Or.inl ?_
      change Within a.out 8 (addr (a.out + j))
      unfold Fits at hfit_o; unfold Within; dsimp only [Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
      omega
    · simp only [hsum, ↓reduceIte] at hp; cases hp
  · intro p hp
    rw [hreads_eq] at hp
    simp only [List.mem_filter, Bool.and_eq_true, List.mem_flatMap] at hp
    rcases hp with ⟨⟨acc, hacc_mem, hmem_acc⟩, _, _⟩
    rcases List.mem_append.mp hacc_mem with hhdr | hloop
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhdr
      rcases hhdr with rfl | rfl
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_acc
        rcases hmem_acc with ⟨j, hj, rfl⟩
        refine Or.inl ?_
        change Within a.config configSize (addr (a.config + maxBlobsPerBlockElectraOffset) + BitVec.ofNat 64 j)
        unfold Fits at hfit_c; unfold Within; dsimp only [Lantern.Reference.addr]
        unfold maxBlobsPerBlockElectraOffset configSize at *
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.config + 208 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.config + 208 + j < 2 ^ 64)]
        omega
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_acc
        rcases hmem_acc with ⟨j, hj, rfl⟩
        refine Or.inl ?_
        change Within a.config configSize (addr (a.config + blobScheduleCountOffset) + BitVec.ofNat 64 j)
        unfold Fits at hfit_c; unfold Within; dsimp only [Lantern.Reference.addr]
        unfold blobScheduleCountOffset configSize at *
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.config + 400 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.config + 400 + j < 2 ^ 64)]
        omega
    · have hw := (loopAccesses_addr_within hfit_c hloop (by omega)).2.2
      have hb := (loopAccesses_addr_within hfit_c hloop (by omega)).2.1
      change p ∈ acc.addresses at hmem_acc
      rw [hb] at hmem_acc
      simp only [List.mem_map, List.mem_range] at hmem_acc
      rcases hmem_acc with ⟨j, hj, rfl⟩
      exact Or.inl (hw j hj)
  · intro p hnw _ _
    change ¬writable m a p at hnw
    dsimp only
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · simp only [hsum, ↓reduceIte] at hres'
      rw [hres'.2.2, store64Mem_outside m a.out _ hfit_o p hnw]
    · simp only [hsum, ↓reduceIte] at hres'
      rw [hres'.2, hm_eq p]
  · intro hne p _
    change (fCpu.reg 10).toNat ≠ Status.OK at hne
    dsimp only
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · simp only [hsum, ↓reduceIte] at hres'
      exact absurd hres'.1 hne
    · simp only [hsum, ↓reduceIte] at hres'
      rw [hres'.2, hm_eq p]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  have hexec := hfix.2.2.2.2.2.2.2
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _, _, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, Contract.project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hexec]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    rw [hexec] at hw'
    obtain ⟨hm_eq, hcpu_eq, rfl⟩ := SailWalk.unique hwalk hw'
    have hf_eq : f' = ⟨fSail, fCpu⟩ := by cases f'; cases hm_eq; cases hcpu_eq; rfl
    subst hf_eq
    rw [hproj]
    exact ⟨hguar, hret⟩

private theorem public_cfg_bytes_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hfit : Fits a.config configSize)
    (hcnt₁ : blobScheduleCount m₁ a.config ≤ blobScheduleMax) :
    u64At m₁ (a.config + maxBlobsPerBlockElectraOffset) =
      u64At m₂ (a.config + maxBlobsPerBlockElectraOffset) ∧
    blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config ∧
    (∀ idx rem curMax, idx + rem = blobScheduleCount m₁ a.config →
      scanMaxBlobs m₁ a.config idx rem curMax = scanMaxBlobs m₂ a.config idx rem curMax ∧
      loopSteps m₁ a.config idx rem curMax = loopSteps m₂ a.config idx rem curMax) := by
  have hu64_eq : ∀ off : Nat, off + 8 ≤ configSize →
      u64At m₁ (a.config + off) = u64At m₂ (a.config + off) := by
    intro off hoff
    have hfit_off : Fits (a.config + off) 8 := by
      unfold Fits at hfit ⊢; unfold configSize at *; omega
    have hbyte : ∀ j < 8, m₁ (addr (a.config + off + j)) = m₂ (addr (a.config + off + j)) := by
      intro j hj
      apply hpub
      · change Within a.config configSize (addr (a.config + off + j))
        unfold Fits at hfit_off; unfold Within; dsimp only [Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + off + j < 2 ^ 64)]
        omega
      · exact id
    simp only [u64At, readLE, byteAt]
    have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
    have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
    have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, show a.config + off + 1 = a.config + off + 1 from rfl, h1]
    rw [show a.config + off + 1 + 1 = a.config + off + 2 from rfl, h2]
    rw [show a.config + off + 2 + 1 = a.config + off + 3 from rfl, h3]
    rw [show a.config + off + 3 + 1 = a.config + off + 4 from rfl, h4]
    rw [show a.config + off + 4 + 1 = a.config + off + 5 from rfl, h5]
    rw [show a.config + off + 5 + 1 = a.config + off + 6 from rfl, h6]
    rw [show a.config + off + 6 + 1 = a.config + off + 7 from rfl, h7]
  have hel := hu64_eq maxBlobsPerBlockElectraOffset (by unfold maxBlobsPerBlockElectraOffset configSize; omega)
  have hcnt : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config :=
    hu64_eq blobScheduleCountOffset (by unfold blobScheduleCountOffset configSize; omega)
  refine ⟨hel, hcnt, fun idx rem => ?_⟩
  induction rem generalizing idx with
  | zero =>
    intro curMax _
    exact ⟨rfl, rfl⟩
  | succ rem ih =>
    intro curMax hbound
    have hlim : blobEntryLimit m₁ a.config idx = blobEntryLimit m₂ a.config idx := by
      unfold blobEntryLimit
      rw [show a.config + blobScheduleOffset + 16 * idx + 8 = a.config + (blobScheduleOffset + 16 * idx + 8) from by omega]
      exact hu64_eq (blobScheduleOffset + 16 * idx + 8)
        (by unfold blobScheduleOffset blobScheduleMax configSize at *; omega)
    have hih := ih (idx + 1) (if curMax < blobEntryLimit m₁ a.config idx then blobEntryLimit m₁ a.config idx else curMax) (by omega)
    rw [hlim] at hih
    refine ⟨?_, ?_⟩
    · rw [scanMaxBlobs_succ, scanMaxBlobs_succ, hlim]; exact hih.1
    · rw [loopSteps_succ, loopSteps_succ, hlim]; exact congrArg (_ + ·) hih.2

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩
    hsame hpub ⟨evs₁, hw₁, hr₁⟩ ⟨evs₂, hw₂, hr₂⟩
  change Contract.Env at e₁ e₂
  obtain ⟨hbase_eq, htb_eq, _, hsb_eq, _, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.image e₂ p)) := by
    funext p
    have hsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp_eq
    have hstk : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
      decide_eq_decide.mpr (by simp [Contract.stack, hsp', hsb_eq])
    have himg : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
      decide_eq_decide.mpr (by simp [Contract.image, hbase_eq, htb_eq])
    rw [hstk, himg]
  obtain ⟨fSail₁, fCpu₁, evs₁', hwalk₁', hguar₁, _, hr₁_eq, hw₁_eq, hlen₁⟩ :=
    eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨fSail₂, fCpu₂, evs₂', hwalk₂', hguar₂, _, hr₂_eq, hw₂_eq, hlen₂⟩ :=
    eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  have hw₁'' : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ := by
    obtain ⟨_, _, _, _, _, _, _, hex₁⟩ := hfix₁; rw [hex₁] at hw₁; exact hw₁
  have hw₂'' : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ := by
    obtain ⟨_, _, _, _, _, _, _, hex₂⟩ := hfix₂; rw [hex₂] at hw₂; exact hw₂
  obtain ⟨_, hcpu₁, rfl⟩ := SailWalk.unique hw₁'' hwalk₁'
  obtain ⟨_, hcpu₂, rfl⟩ := SailWalk.unique hw₂'' hwalk₂'
  have ⟨hel_eq, hcnt_eq, hloop_eq⟩ := public_cfg_bytes_eq hpub hent₁.2.2.1 hent₁.2.2.2.2.2
  have h0 := hloop_eq 0 (blobScheduleCount m₁ a.config) (u64At m₁ (a.config + maxBlobsPerBlockElectraOffset)) (Nat.zero_add _)
  have hmax_eq : maxBlobs m₁ a.config = maxBlobs m₂ a.config := by
    unfold maxBlobs
    rw [h0.1, hel_eq, hcnt_eq]
  have hsteps_eq : evs₁.length = evs₂.length := by
    rw [hlen₁, hlen₂, h0.2, hel_eq, hcnt_eq, hmax_eq]
  have hcalls₁ : Contract.calls e₁ evs₁ = [] := by
    rcases (Classical.em (Contract.calls e₁ evs₁ = [])) with h | h
    · exact h
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
      have hbot := hguar₁.calls c hc
      cases hbot
  have hcalls₂ : Contract.calls e₂ evs₂ = [] := by
    rcases (Classical.em (Contract.calls e₂ evs₂ = [])) with h | h
    · exact h
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
      have hbot := hguar₂.calls c hc
      cases hbot
  rw [hr₁, hr₂]
  dsimp only [Contract.project]
  refine ⟨?_, ?_, ?_, ?_, hsteps_eq⟩
  · rw [hr₁_eq, hr₂_eq, hcnt_eq, hfilt_eq]
  · rw [hw₁_eq, hw₂_eq, hmax_eq, hfilt_eq]
  · rw [hcalls₁, hcalls₂]
  · rfl

/-! ### Non-Vacuity Witness -/

private theorem pairwise_range_map (base n : Nat) :
    ((List.range n).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  have hr : ∀ k, ((List.range k).map (base + ·)).Pairwise (fun x y => x < y) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.pairwise_append]
      refine ⟨ih, by simp, fun x hx y hy => ?_⟩
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨i, hi, rfl⟩
      simp only [List.mem_singleton] at hy
      rcases hy with ⟨a, rfl, rfl⟩; omega
  exact (hr n).imp (fun {x y} h => by simp; omega)

private def nvArgs : Args := ⟨.mainnet, 0x80020000, 0x80030000⟩
private def nvBase : Addr := 0x80001000#64
private def nvRa : Addr := 0x80010000#64
private def nvSp : Addr := 0x80040000#64

private def nvCanRead : Addr → Nat → Bool := fun p n =>
  if n == 1 then
    decide ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 72) ∨
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize) ∨
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8))
  else false

private def nvCanWrite : Addr → Nat → Bool := fun p n =>
  if n == 1 then decide (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8)
  else false

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 72 then linkedByte (p.toNat - 0x80001000)
  else 0#8

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvArgs.config
      else if r = 11#5 then addr nvArgs.out
      else 0#64
    mem := nvMem }

private def nvAddrs : List Nat :=
  (List.range 72).map (0x80001000 + ·) ++
  (List.range configSize).map (0x80020000 + ·) ++
  (List.range 8).map (0x80030000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    rw [List.pairwise_append]
    refine ⟨?_, pairwise_range_map 0x80030000 8, fun x hx y hy => ?_⟩
    · rw [List.pairwise_append]
      refine ⟨pairwise_range_map 0x80001000 72, pairwise_range_map 0x80020000 configSize, fun x hx y hy => ?_⟩
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
      simp; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hx hy
      rcases hy with ⟨j, hj, rfl⟩
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · simp; omega
      · simp; unfold configSize at hi; omega
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 72) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize) ∨
        (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8) := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_append, List.mem_map, List.mem_range]
      rcases hp' with h | h | h
      · left; left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80030000, by omega, by omega⟩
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
      textBytes := 72
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 72 ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < 72, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte i
      imageRead := ∀ p, Within nvBase.toNat 72 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase 72 ∧ nvBase.toNat % 4 = 0 ∧
      ∀ i < 72, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte i := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 72 := by omega
    simp [nvCpu, nvMem, hnat, hc]
  have hcnt0 : blobScheduleCount nvMem nvArgs.config = 0 := by
    have hbyte : ∀ j < 8, nvMem (addr (nvArgs.config + blobScheduleCountOffset + j)) = 0#8 := by
      intro j hj
      have hto : (addr (nvArgs.config + blobScheduleCountOffset + j)).toNat = 0x80020000 + 400 + j := by
        dsimp only [addr, Lantern.Reference.addr, nvArgs, blobScheduleCountOffset]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [nvMem, hto]; omega
    simp only [blobScheduleCount, u64At, readLE, byteAt]
    have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
    have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
    have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, show nvArgs.config + blobScheduleCountOffset + 1 = nvArgs.config + blobScheduleCountOffset + 1 from rfl, h1]
    rw [show nvArgs.config + blobScheduleCountOffset + 1 + 1 = nvArgs.config + blobScheduleCountOffset + 2 from rfl, h2]
    rw [show nvArgs.config + blobScheduleCountOffset + 2 + 1 = nvArgs.config + blobScheduleCountOffset + 3 from rfl, h3]
    rw [show nvArgs.config + blobScheduleCountOffset + 3 + 1 = nvArgs.config + blobScheduleCountOffset + 4 from rfl, h4]
    rw [show nvArgs.config + blobScheduleCountOffset + 4 + 1 = nvArgs.config + blobScheduleCountOffset + 5 from rfl, h5]
    rw [show nvArgs.config + blobScheduleCountOffset + 5 + 1 = nvArgs.config + blobScheduleCountOffset + 6 from rfl, h6]
    rw [show nvArgs.config + blobScheduleCountOffset + 6 + 1 = nvArgs.config + blobScheduleCountOffset + 7 from rfl, h7]
    rfl
  have him : HasImage e :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => by
      have ha' : (0x80001000 ≤ a.toNat ∧ a.toNat < 0x80001000 + 72) ∨
          (0x80020000 ≤ a.toNat ∧ a.toNat < 0x80020000 + configSize) ∨
          (0x80030000 ≤ a.toNat ∧ a.toNat < 0x80030000 + 8) := by
        simpa [e, nvCanRead] using ha
      rcases ha' with h | h | h
      · exact ⟨by omega, by omega⟩
      · unfold configSize at h; exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩, rfl⟩
  refine ⟨e, nvMem, nvArgs, ⟨by decide, by decide, by unfold Fits configSize nvArgs; decide,
    by unfold Fits nvArgs; decide, by unfold Apart configSize nvArgs; decide,
    by rw [hcnt0]; decide⟩, him, ?_⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 72 := by
          rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hp; omega
        simp [nvCanRead, this]
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi' : i < 2 := hi
        match i, hi' with
        | 0, _ => rfl
        | 1, _ => rfl
      argFit := fun x hx => by
        simp only [argsList, ComputeMaxDataColumnSidecarSize.argsList, nvArgs,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h <;> rw [h] <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      dataApart := fun p hp hc => by
        change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 72 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + configSize at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2]
      writePerm := fun p hp => by
        change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 at hp
        dsimp only [e, nvCanRead, nvCanWrite]
        simp [hp.1, hp.2] }

end Lantern.RISCV64.lantern_compute_max_data_column_sidecar_size
