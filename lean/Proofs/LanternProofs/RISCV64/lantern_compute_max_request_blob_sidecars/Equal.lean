import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_max_request_blob_sidecarsImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternReference.ComputeMaxRequestBlobSidecars

/-!
Formal verification of `lantern_compute_max_request_blob_sidecars` on RISC-V
(`RV64GC`, LP64D) against `Lantern.Reference.ComputeMaxRequestBlobSidecars.spec`,
executing on the pinned Sail model (`Lantern.Models.RISCV64.stepScalar`) over
`bytes0` (deneb, 28 bytes) and `bytes1` (electra, 26 bytes) with `R_RISCV_RVC_JUMP`
relocations resolved.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_compute_max_request_blob_sidecars

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_max_request_blob_sidecars
open Lantern.Reference
open Lantern.Reference.ComputeMaxRequestBlobSidecars
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.ComputeMaxRequestBlobSidecars.spec

def argsList (a : Args) : List Nat := [a.config, a.out]

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

private theorem bytes0_size : bytes0.size = 28 := by decide
private theorem bytes1_size : bytes1.size = 26 := by decide

def forkTextBytes (isEl : Bool) : Nat := if isEl then 26 else 28

/-- Resolved image bytes:
    - `isEl = false` (`bytes0`): `relocations0 = [⟨0xc, ".local+0x18", "R_RISCV_RVC_JUMP"⟩]`
      patches `0xe301` (`[0x01, 0xe3]`) at `0xc..0xd` to `0xe711` (`[0x11, 0xe7]`, `c.bnez a4, +12`).
    - `isEl = true` (`bytes1`): `relocations1 = [⟨0xa, ".local+0x16", "R_RISCV_RVC_JUMP"⟩]`
      patches `0xe301` (`[0x01, 0xe3]`) at `0xa..0xb` to `0xe711` (`[0x11, 0xe7]`, `c.bnez a4, +12`). -/
def linkedByte (isEl : Bool) (i : Nat) : BitVec 8 :=
  let raw : UInt8 :=
    if isEl then (if h : i < bytes1.size then bytes1[i] else 0)
    else (if h : i < bytes0.size then bytes0[i] else 0)
  let patched : UInt8 :=
    if isEl then
      if relocations1 = [⟨0xa, ".local+0x16", "R_RISCV_RVC_JUMP"⟩] then
        if i = 0xa then 0x11 else if i = 0xb then 0xe7 else raw
      else raw
    else
      if relocations0 = [⟨0xc, ".local+0x18", "R_RISCV_RVC_JUMP"⟩] then
        if i = 0xc then 0x11 else if i = 0xd then 0xe7 else raw
      else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (isEl : Bool) (off : Nat) : BitVec 16 :=
  (linkedByte isEl (off + 1)).append (linkedByte isEl off)

private def lWord (isEl : Bool) (off : Nat) : BitVec 32 :=
  (((linkedByte isEl (off + 3)).append (linkedByte isEl (off + 2))).append
    (linkedByte isEl (off + 1))).append (linkedByte isEl off)

private theorem lw0_00 : lWord false 0x00 = 0x14053603#32 := by decide
private theorem lw0_04 : lWord false 0x04 = 0x39853683#32 := by decide
private theorem lw0_08 : lWord false 0x08 = 0x02d63733#32 := by decide
private theorem lh0_0c : lHalf false 0x0c = 0xe711#16     := by decide
private theorem lw0_0e : lWord false 0x0e = 0x02d60633#32 := by decide
private theorem lh0_12 : lHalf false 0x12 = 0xe190#16     := by decide
private theorem lh0_14 : lHalf false 0x14 = 0x4501#16     := by decide
private theorem lh0_16 : lHalf false 0x16 = 0x8082#16     := by decide
private theorem lh0_18 : lHalf false 0x18 = 0x4511#16     := by decide
private theorem lh0_1a : lHalf false 0x1a = 0x8082#16     := by decide

private theorem lw1_00 : lWord true  0x00 = 0x14053603#32 := by decide
private theorem lh1_04 : lHalf true  0x04 = 0x6974#16     := by decide
private theorem lw1_06 : lWord true  0x06 = 0x02d63733#32 := by decide
private theorem lh1_0a : lHalf true  0x0a = 0xe711#16     := by decide
private theorem lw1_0c : lWord true  0x0c = 0x02d60633#32 := by decide
private theorem lh1_10 : lHalf true  0x10 = 0xe190#16     := by decide
private theorem lh1_12 : lHalf true  0x12 = 0x4501#16     := by decide
private theorem lh1_14 : lHalf true  0x14 = 0x8082#16     := by decide
private theorem lh1_16 : lHalf true  0x16 = 0x4511#16     := by decide
private theorem lh1_18 : lHalf true  0x18 = 0x8082#16     := by decide

private abbrev i_ld_req  : instruction := .Make_instruction_L (.LOAD (320#12, .Regidx 10#5, .Regidx 12#5, false, 8))
private abbrev i_ld_den  : instruction := .Make_instruction_L (.LOAD (920#12, .Regidx 10#5, .Regidx 13#5, false, 8))
private abbrev i_cld_el  : instruction := .Make_instruction_C (.C_LD (26#5, .Cregidx 2#3, .Cregidx 5#3))
private abbrev i_mulhu   : instruction :=
  .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 14#5,
    { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))
private abbrev i_bnez    : instruction := .Make_instruction_C (.C_BNEZ (6#8, .Cregidx 6#3))
private abbrev i_mul     : instruction :=
  .Make_instruction_M (.MUL (.Regidx 13#5, .Regidx 12#5, .Regidx 12#5,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))
private abbrev i_csd     : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev i_li0     : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i_li4     : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
private abbrev i_jr      : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private abbrev i_lim (isEl : Bool) : instruction := if isEl then i_cld_el else i_ld_den

/-! ### Exact Instruction Decodes -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_req (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14053603#32).run m = .ok i_ld_req m := by
  unfold ext_decode encdec_backwards i_ld_req
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_den (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x39853683#32).run m = .ok i_ld_den m := by
  unfold ext_decode encdec_backwards i_ld_den
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_cld_el (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6974#16).run m = .ok i_cld_el m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cld_el
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mulhu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d63733#32).run m = .ok i_mulhu m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02d63733#32 = 0b011#3 := by decide
  unfold ext_decode encdec_backwards i_mulhu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

private theorem dec_bnez (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe711#16).run m = .ok i_bnez m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_bnez
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_mul (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02d60633#32).run m = .ok i_mul m := by
  have hslice : BitVec.extractLsb' 12 (14 - 12 + 1) 0x02d60633#32 = 0b000#3 := by decide
  unfold ext_decode encdec_backwards i_mul
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_orM, run_extM_ok m b, encdec_mul_op_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, hslice, ite_false, ite_true]
  rfl

private theorem dec_csd (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xe190#16).run m = .ok i_csd m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_csd
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i_li0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_li4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4511#16).run m = .ok i_li4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li4
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_jr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i_jr m := by
  unfold ext_decode_compressed encdec_compressed_backwards i_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

/-! ### Symbolic CPU Semantics & Walk -/

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_L (.LOAD (320#12, .Regidx 10#5, .Regidx 12#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 320#64, 8⟩]
  | .Make_instruction_L (.LOAD (920#12, .Regidx 10#5, .Regidx 13#5, false, 8)) =>
      [⟨false, s.reg 10#5 + 920#64, 8⟩]
  | .Make_instruction_C (.C_LD (26#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      [⟨false, s.reg 10#5 + 208#64, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_L (.LOAD (320#12, .Regidx 10#5, .Regidx 12#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 10#5 + 320#64))
  | .Make_instruction_L (.LOAD (920#12, .Regidx 10#5, .Regidx 13#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 10#5 + 920#64))
  | .Make_instruction_C (.C_LD (26#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 208#64))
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

private theorem cpuStep_ld_req (s : CPU) :
    cpuStep s i_ld_req = cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 10#5 + 320#64)) := rfl
private theorem cpuStep_ld_den (s : CPU) :
    cpuStep s i_ld_den = cpuPut (cpuAdvance s 4) 13#5 (read64Mem s.mem (s.reg 10#5 + 920#64)) := rfl
private theorem cpuStep_cld_el (s : CPU) :
    cpuStep s i_cld_el = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + 208#64)) := rfl
private theorem cpuStep_mulhu (s : CPU) :
    cpuStep s i_mulhu = cpuPut (cpuAdvance s 4) 14#5
      (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) / 2 ^ 64)) := rfl
private theorem cpuStep_bnez (s : CPU) :
    cpuStep s i_bnez =
      if s.reg 14#5 ≠ 0#64 then { s with pc := s.pc + 12#64 } else cpuAdvance s 2 := rfl
private theorem cpuStep_mul (s : CPU) :
    cpuStep s i_mul = cpuPut (cpuAdvance s 4) 12#5
      (BitVec.ofNat 64 (((s.reg 12#5).toNat * (s.reg 13#5).toNat) % 2 ^ 64)) := rfl
private theorem cpuStep_csd (s : CPU) :
    cpuStep s i_csd = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) } := rfl
private theorem cpuStep_csd_reg (s : CPU) (r : Reg) : (cpuStep s i_csd).reg r = s.reg r := rfl
private theorem cpuStep_li0 (s : CPU) : cpuStep s i_li0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_li4 (s : CPU) : cpuStep s i_li4 = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
private theorem cpuStep_jr (s : CPU) : cpuStep s i_jr = { s with pc := s.reg 1#5 } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (v : Variant) : Prop :=
  let isEl := decide (v.imageIdx ≠ 0)
  e.textBytes = forkTextBytes isEl ∧
  e.entryOffset = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 28 ∧ e.base.toNat % 4 = 0 ∧
    (∀ i < forkTextBytes isEl, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte isEl i) ∧
    (isEl = true → e.canRead (e.base + 26#64) 1 = true ∧ e.canRead (e.base + 27#64) 1 = true)) ∧
  e.imageRead = (∀ p, Within e.base.toNat (forkTextBytes isEl) p → e.canRead p 1 = true) ∧
  (∀ p, e.canRead p 1 = true → RAMWindow p 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def ForkMatch (e : Env) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.fork = some fk ∧ HasImage e v

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) : decide (v.imageIdx ≠ 0) = decide (fk = .electra) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases hfk <;> rfl

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ ForkMatch e a.fork }

/-! ### Arithmetic & Fetch Helpers -/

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

private theorem img_read2 {isEl : Bool} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < forkTextBytes isEl, mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (off : Nat) (hoff : off + 2 ≤ forkTextBytes isEl) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf isEl off := by
  simp only [readValue, readValue.eq_1, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h1, himg (off + 1) (by omega), himg off (by omega)]

private theorem img_read4 {isEl : Bool} {base : Addr} {mem : Lantern.Reference.Memory}
    (himg : ∀ i < forkTextBytes isEl, mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (off : Nat) (hoff : off + 4 ≤ forkTextBytes isEl) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord isEl off := by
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
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact h (j + 1) (by omega)

private theorem fetch_map_28 {canRead : Addr → Nat → Bool} (isEl : Bool)
    (base : Addr) (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hwin : RAMWindow base 28) (off k : Nat) (hk : off + k ≤ 28) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hlt : off + j < forkTextBytes isEl
  · apply himgRead
    unfold Within
    have hno := hwin.noWrap
    have hnat : (base + BitVec.ofNat 64 (off + j)).toNat = base.toNat + (off + j) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    rw [hnat]; omega
  · cases isEl
    · simp [forkTextBytes] at hlt; omega
    · simp only [forkTextBytes, ↓reduceIte] at hlt
      rcases (by omega : off + j = 26 ∨ off + j = 27) with h | h
      · rw [h]; exact (hpad rfl).1
      · rw [h]; exact (hpad rfl).2

private theorem pc_mod2 (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 28)
    (off : Nat) (hoff : off < 28) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega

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

private theorem exec_MUL_run (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp [run_map, run_readGpr m s hagree, run_writeGpr, Functions.xlen, RETIRE_SUCCESS]

/-! ### Opaque Per-Instruction Step Lemmas -/

private theorem step_ld_req {canRead : Addr → Nat → Bool} (isEl : Bool)
    (m0 : SailMachine) (s0 : CPU) (base : Addr) (a : Args)
    (hreq_fit : Fits (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) 8)
    (hreq_al : (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) % 8 = 0)
    (hagree : StateAgrees canRead m0 s0) (hboard : ScalarBoard m0)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isEl, s0.mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s0.pc = base + BitVec.ofNat 64 0)
    (ha0 : s0.reg 10#5 = addr a.config)
    (hperm : ∀ j < 8, canRead (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m1, stepScalar.run m0 = .ok (some i_ld_req) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 (cpuStep s0 i_ld_req) := by
  have hpc_m2 : s0.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 0 (by decide) (by decide)
  have hwin4 : RAMWindow s0.pc 4 := by rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s0.pc) 4 = true → canReadSpan canRead s0.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_28 isEl base himgRead hpad hwin 0 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead s0.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_28 isEl base himgRead hpad hwin 0 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s0.pc) 4 = false → canReadSpan canRead (s0.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 0 + 2#64 = BitVec.ofNat 64 2 from rfl]
    exact fetch_map_28 isEl base himgRead hpad hwin 2 2 (by decide)
  have hread4 : readValue s0.mem s0.pc 4 = 0x14053603#32 := by
    have ht : forkTextBytes isEl = 26 ∨ forkTextBytes isEl = 28 := by cases isEl <;> simp [forkTextBytes]
    rw [hpc, img_read4 himg 0 (by rcases ht with h | h <;> omega)]
    cases isEl
    · exact lw0_00
    · exact lw1_00
  have hnotrvc : isRVC (readValue s0.mem s0.pc 2) = false := by
    have ht : forkTextBytes isEl = 26 ∨ forkTextBytes isEl = 28 := by cases isEl <;> simp [forkTextBytes]
    rw [hpc, img_read2 himg 0 (by rcases ht with h | h <;> omega)]; cases isEl <;> decide
  have hdec := dec_ld_req m0 hboard
  have hadd : s0.reg 10#5 + (320#12 : BitVec 12).signExtend 64 =
      addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) := by
    rw [ha0, show (320#12 : BitVec 12).signExtend 64 = 320#64 from by decide]
    simpa [CONFIG_MAX_REQUEST_BLOCKS_DENEB] using
      addr_add_nat a.config 320 (by unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB at hreq_fit; omega)
  have hwin_req : RAMWindow (s0.reg 10#5 + (320#12 : BitVec 12).signExtend 64) 8 := by
    rw [hadd]
    exact ramWindow8_of (by unfold Fits at hreq_fit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB < 2 ^ 64)]; omega) hrw hperm
  have hal_req : (s0.reg 10#5 + (320#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hreq_fit; omega : a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB < 2 ^ 64), hreq_al]
  have hspan_req : canReadSpan canRead (s0.reg 10#5 + (320#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m0 s0 hagree hboard 4 i_ld_req 12#5 (read64Mem s0.mem (s0.reg 10#5 + 320#64)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m0 (cpuAdvance s0 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s0 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m0 (cpuAdvance s0 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m0 (cpuAdvance s0 4).pc) s0 10#5 12#5 320#12
      hbd hrg hrm hwin_req hal_req hspan_req
    simpa [i_ld_req, show (320#12 : BitVec 12).signExtend 64 = 320#64 from by decide] using hexec)
  obtain ⟨m1, hm1, hb1, hag1⟩ := hret
  refine ⟨m1, stepScalar_base m0 m1 s0 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x14053603#32 hread4 hnotrvc i_ld_req hdec hm1, hb1, ?_⟩
  rw [cpuStep_ld_req]; exact hag1

private theorem step_ld_den {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr) (a : Args)
    (hlim_fit : Fits (a.config + CONFIG_MAX_BLOBS_PER_BLOCK) 8)
    (hlim_al : (a.config + CONFIG_MAX_BLOBS_PER_BLOCK) % 8 = 0)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes false, s1.mem (base + BitVec.ofNat 64 i) = linkedByte false i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes false) q → canRead q 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s1.pc = base + BitVec.ofNat 64 4)
    (ha0 : s1.reg 10#5 = addr a.config)
    (hperm : ∀ j < 8, canRead (addr (a.config + CONFIG_MAX_BLOBS_PER_BLOCK) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m2, stepScalar.run m1 = .ok (some i_ld_den) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i_ld_den) := by
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 4 (by decide) (by decide)
  have hwin4 : RAMWindow s1.pc 4 := by rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_28 false base himgRead (fun h => by cases h) hwin 4 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_28 false base himgRead (fun h => by cases h) hwin 4 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead (s1.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 4 + 2#64 = BitVec.ofNat 64 6 from rfl]
    exact fetch_map_28 false base himgRead (fun h => by cases h) hwin 6 2 (by decide)
  have hread4 : readValue s1.mem s1.pc 4 = 0x39853683#32 := by
    rw [hpc, img_read4 himg 4 (by simp [forkTextBytes]), lw0_04]
  have hnotrvc : isRVC (readValue s1.mem s1.pc 2) = false := by
    rw [hpc, img_read2 himg 4 (by simp [forkTextBytes])]; decide
  have hdec := dec_ld_den m1 hboard
  have hadd : s1.reg 10#5 + (920#12 : BitVec 12).signExtend 64 =
      addr (a.config + CONFIG_MAX_BLOBS_PER_BLOCK) := by
    rw [ha0, show (920#12 : BitVec 12).signExtend 64 = 920#64 from by decide]
    simpa [CONFIG_MAX_BLOBS_PER_BLOCK] using
      addr_add_nat a.config 920 (by unfold Fits CONFIG_MAX_BLOBS_PER_BLOCK at hlim_fit; omega)
  have hwin_lim : RAMWindow (s1.reg 10#5 + (920#12 : BitVec 12).signExtend 64) 8 := by
    rw [hadd]
    exact ramWindow8_of (by unfold Fits at hlim_fit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + CONFIG_MAX_BLOBS_PER_BLOCK < 2 ^ 64)]; omega) hrw hperm
  have hal_lim : (s1.reg 10#5 + (920#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega : a.config + CONFIG_MAX_BLOBS_PER_BLOCK < 2 ^ 64), hlim_al]
  have hspan_lim : canReadSpan canRead (s1.reg 10#5 + (920#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  have hret := retire_gpr m1 s1 hagree hboard 4 i_ld_den 13#5 (read64Mem s1.mem (s1.reg 10#5 + 920#64)) (by
    have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m1 (cpuAdvance s1 4).pc)
    have hrg := hagree.regs.next (cpuAdvance s1 4).pc
    have hrm := hagree.ram.of_mem_eq (after := setNextPC m1 (cpuAdvance s1 4).pc) rfl
    have hexec := execute_LOAD8_RAM (setNextPC m1 (cpuAdvance s1 4).pc) s1 10#5 13#5 920#12
      hbd hrg hrm hwin_lim hal_lim hspan_lim
    simpa [i_ld_den, show (920#12 : BitVec 12).signExtend 64 = 920#64 from by decide] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_base m1 m2 s1 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x39853683#32 hread4 hnotrvc i_ld_den hdec hm2, hb2, ?_⟩
  rw [cpuStep_ld_den]; exact hag2

private theorem step_cld_el {canRead : Addr → Nat → Bool}
    (m1 : SailMachine) (s1 : CPU) (base : Addr) (a : Args)
    (hlim_fit : Fits (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA) 8)
    (hlim_al : (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA) % 8 = 0)
    (hagree : StateAgrees canRead m1 s1) (hboard : ScalarBoard m1)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes true, s1.mem (base + BitVec.ofNat 64 i) = linkedByte true i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes true) q → canRead q 1 = true)
    (hpad : canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s1.pc = base + BitVec.ofNat 64 4)
    (ha0 : s1.reg 10#5 = addr a.config)
    (hperm : ∀ j < 8, canRead (addr (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA) + BitVec.ofNat 64 j) 1 = true) :
    ∃ m2, stepScalar.run m1 = .ok (some i_cld_el) m2 ∧
      ScalarBoard m2 ∧ StateAgrees canRead m2 (cpuStep s1 i_cld_el) := by
  have hpc_m2 : s1.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin 4 (by decide) (by decide)
  have hwin2 : RAMWindow s1.pc 2 := by rw [hpc]; exact hwin.offset (k := 4) (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → RAMWindow s1.pc 4 := by
    intro _; rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = false → canReadSpan canRead s1.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_28 true base himgRead (fun _ => hpad) hwin 4 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s1.pc) 4 = true → canReadSpan canRead s1.pc 4 = true := by
    intro _; rw [hpc]; exact fetch_map_28 true base himgRead (fun _ => hpad) hwin 4 4 (by decide)
  have hread2 : readValue s1.mem s1.pc 2 = 0x6974#16 := by
    rw [hpc, img_read2 himg 4 (by simp [forkTextBytes]), lh1_04]
  have hrvc : isRVC 0x6974#16 = true := by decide
  have hdec := dec_cld_el m1 hboard
  have hadd : s1.reg 10#5 + (208#12 : BitVec 12).signExtend 64 =
      addr (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA) := by
    rw [ha0, show (208#12 : BitVec 12).signExtend 64 = 208#64 from by decide]
    simpa [CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA] using
      addr_add_nat a.config 208 (by unfold Fits CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA at hlim_fit; omega)
  have hwin_lim : RAMWindow (s1.reg 10#5 + (208#12 : BitVec 12).signExtend 64) 8 := by
    rw [hadd]
    exact ramWindow8_of (by unfold Fits at hlim_fit; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA < 2 ^ 64)]; omega) hrw hperm
  have hal_lim : (s1.reg 10#5 + (208#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hadd]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega : a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA < 2 ^ 64), hlim_al]
  have hspan_lim : canReadSpan canRead (s1.reg 10#5 + (208#12 : BitVec 12).signExtend 64) 8 = true := by
    rw [hadd]; exact canReadSpan_of 8 hperm
  let exp : instruction := .Make_instruction_L (.LOAD (208#12, .Regidx 10#5, .Regidx 13#5, false, 8))
  have hret := retire_gpr_expanded m1 s1 hagree hboard 2 i_cld_el exp 13#5 (read64Mem s1.mem (s1.reg 10#5 + 208#64))
    (by
      dsimp only [executeSupported, executeScalar, i_cld_el, exp]
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m1 (cpuAdvance s1 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s1 2).pc
      have hrm := hagree.ram.of_mem_eq (after := setNextPC m1 (cpuAdvance s1 2).pc) rfl
      have hexec := execute_LOAD8_RAM (setNextPC m1 (cpuAdvance s1 2).pc) s1 10#5 13#5 208#12
        hbd hrg hrm hwin_lim hal_lim hspan_lim
      simpa [exp, show (208#12 : BitVec 12).signExtend 64 = 208#64 from by decide] using hexec)
  obtain ⟨m2, hm2, hb2, hag2⟩ := hret
  refine ⟨m2, stepScalar_rvc m1 m2 s1 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x6974#16 hread2 hrvc i_cld_el hdec hm2, hb2, ?_⟩
  rw [cpuStep_cld_el]; exact hag2

private theorem step_mulhu {canRead : Addr → Nat → Bool} (isEl : Bool)
    (m2 : SailMachine) (s2 : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isEl then 6 else 8)
    (hagree : StateAgrees canRead m2 s2) (hboard : ScalarBoard m2)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isEl, s2.mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hpc : s2.pc = base + BitVec.ofNat 64 off) :
    ∃ m3, stepScalar.run m2 = .ok (some i_mulhu) m3 ∧
      ScalarBoard m3 ∧ StateAgrees canRead m3 (cpuStep s2 i_mulhu) := by
  subst hoff
  have hpc_m2 : s2.pc.toNat % 2 = 0 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact pc_mod2 base hba hwin _ (by decide) (by decide)
  have hwin4 : RAMWindow s2.pc 4 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s2.pc) 4 = true → canReadSpan canRead s2.pc 4 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead s2.pc 2 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s2.pc) 4 = false → canReadSpan canRead (s2.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc]
    cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show BitVec.ofNat 64 8 + 2#64 = BitVec.ofNat 64 10 from rfl]
      exact fetch_map_28 false base himgRead hpad hwin 10 2 (by decide)
    · simp only [↓reduceIte]
      rw [show BitVec.ofNat 64 6 + 2#64 = BitVec.ofNat 64 8 from rfl]
      exact fetch_map_28 true base himgRead hpad hwin 8 2 (by decide)
  have hread4 : readValue s2.mem s2.pc 4 = 0x02d63733#32 := by
    rw [hpc]; cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read4 himg 8 (by simp [forkTextBytes]), lw0_08]
    · simp only [↓reduceIte]; rw [img_read4 himg 6 (by simp [forkTextBytes]), lw1_06]
  have hnotrvc : isRVC (readValue s2.mem s2.pc 2) = false := by
    rw [hpc]; cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read2 himg 8 (by simp [forkTextBytes])]; decide
    · simp only [↓reduceIte]; rw [img_read2 himg 6 (by simp [forkTextBytes])]; decide
  have hdec := dec_mulhu m2 hboard
  have hret := retire_gpr m2 s2 hagree hboard 4 i_mulhu 14#5
    (BitVec.ofNat 64 (((s2.reg 12#5).toNat * (s2.reg 13#5).toNat) / 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s2 4).pc
      have hexec := exec_MUL_run (setNextPC m2 (cpuAdvance s2 4).pc) s2 hrg 13#5 12#5 14#5
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
      simpa [i_mulhu, mult_unsigned_high] using hexec)
  obtain ⟨m3, hm3, hb3, hag3⟩ := hret
  refine ⟨m3, stepScalar_base m2 m3 s2 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02d63733#32 hread4 hnotrvc i_mulhu hdec hm3, hb3, ?_⟩
  rw [cpuStep_mulhu]; exact hag3

private theorem step_bnez {canRead : Addr → Nat → Bool} (isEl : Bool)
    (m3 : SailMachine) (s3 : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isEl then 10 else 12)
    (hagree : StateAgrees canRead m3 s3) (hboard : ScalarBoard m3)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isEl, s3.mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hpc : s3.pc = base + BitVec.ofNat 64 off) :
    ∃ m4, stepScalar.run m3 = .ok (some i_bnez) m4 ∧
      ScalarBoard m4 ∧ StateAgrees canRead m4 (cpuStep s3 i_bnez) := by
  subst hoff
  have hpc_m2 : s3.pc.toNat % 2 = 0 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact pc_mod2 base hba hwin _ (by decide) (by decide)
  have hwin2 : RAMWindow s3.pc 2 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → RAMWindow s3.pc 4 := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = false → canReadSpan canRead s3.pc 2 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s3.pc) 4 = true → canReadSpan canRead s3.pc 4 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 4 (by decide)
  have hread2 : readValue s3.mem s3.pc 2 = 0xe711#16 := by
    rw [hpc]; cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read2 himg 12 (by simp [forkTextBytes]), lh0_0c]
    · simp only [↓reduceIte]; rw [img_read2 himg 10 (by simp [forkTextBytes]), lh1_0a]
  have hrvc : isRVC 0xe711#16 = true := by decide
  have hdec := dec_bnez m3 hboard
  let exp : instruction := .Make_instruction_B (.BTYPE (12#13, zreg, .Regidx 14#5, .BNE))
  have hz : zreg = .Regidx 0#5 := rfl
  have hcr : creg2reg_idx (.Cregidx 6#3) = .Regidx 14#5 := rfl
  have hret := retire_branch_expanded m3 s3 hagree hboard 2 i_bnez exp
    (decide (s3.reg 14#5 ≠ 0#64)) (s3.pc + 12#64)
    (by
      dsimp only [executeSupported, executeScalar, i_bnez, exp]
      simp [hcr, sign_extend, Sail.BitVec.signExtend])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m3 (cpuAdvance s3 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s3 2).pc
      have hexec := run_BTYPE_BNE (setNextPC m3 (cpuAdvance s3 2).pc) s3 hrg hbd 14#5 0#5 12#13
        (by decide) hpc_m2
      have h0 : s3.reg 0#5 = 0#64 := rfl
      have himm12 : (12#13 : BitVec 13).signExtend 64 = 12#64 := by decide
      dsimp only [exp]
      rw [hz]
      rw [h0, himm12] at hexec
      by_cases hne : s3.reg 14#5 ≠ 0#64
      · rw [ite_eq_left (by simp [hne])]
        rw [ite_eq_left hne] at hexec
        exact hexec
      · rw [ite_eq_right (by simp [hne])]
        rw [ite_eq_right hne] at hexec
        exact hexec)
  obtain ⟨m4, hm4, hb4, hag4⟩ := hret
  refine ⟨m4, stepScalar_rvc m3 m4 s3 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0xe711#16 hread2 hrvc i_bnez hdec hm4, hb4, ?_⟩
  dsimp only [cpuStep]
  by_cases hne : s3.reg 14#5 ≠ 0#64
  · simpa [hne] using hag4
  · simp [hne] at hag4 ⊢; exact hag4

private theorem step_mul {canRead : Addr → Nat → Bool} (isEl : Bool)
    (m4 : SailMachine) (s4 : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isEl then 12 else 14)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isEl, s4.mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hpc : s4.pc = base + BitVec.ofNat 64 off) :
    ∃ m5, stepScalar.run m4 = .ok (some i_mul) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 i_mul) := by
  subst hoff
  have hpc_m2 : s4.pc.toNat % 2 = 0 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact pc_mod2 base hba hwin _ (by decide) (by decide)
  have hwin4 : RAMWindow s4.pc 4 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 4) (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 4 (by decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 2 (by decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead (s4.pc + 2#64) 2 = true := by
    intro _; rw [hpc, BitVec.add_assoc]
    cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show BitVec.ofNat 64 14 + 2#64 = BitVec.ofNat 64 16 from rfl]
      exact fetch_map_28 false base himgRead hpad hwin 16 2 (by decide)
    · simp only [↓reduceIte]
      rw [show BitVec.ofNat 64 12 + 2#64 = BitVec.ofNat 64 14 from rfl]
      exact fetch_map_28 true base himgRead hpad hwin 14 2 (by decide)
  have hread4 : readValue s4.mem s4.pc 4 = 0x02d60633#32 := by
    rw [hpc]; cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read4 himg 14 (by simp [forkTextBytes]), lw0_0e]
    · simp only [↓reduceIte]; rw [img_read4 himg 12 (by simp [forkTextBytes]), lw1_0c]
  have hnotrvc : isRVC (readValue s4.mem s4.pc 2) = false := by
    rw [hpc]; cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read2 himg 14 (by simp [forkTextBytes])]; decide
    · simp only [↓reduceIte]; rw [img_read2 himg 12 (by simp [forkTextBytes])]; decide
  have hdec := dec_mul m4 hboard
  have hret := retire_gpr m4 s4 hagree hboard 4 i_mul 12#5
    (BitVec.ofNat 64 (((s4.reg 12#5).toNat * (s4.reg 13#5).toNat) % 2 ^ 64)) (by
      have hrg := hagree.regs.next (cpuAdvance s4 4).pc
      have hexec := exec_MUL_run (setNextPC m4 (cpuAdvance s4 4).pc) s4 hrg 13#5 12#5 12#5
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
      simpa [i_mul, mult_signed_low] using hexec)
  obtain ⟨m5, hm5, hb5, hag5⟩ := hret
  refine ⟨m5, stepScalar_base m4 m5 s4 hagree hboard hpc_m2 hwin4 hmap4 hmap2a hmap2b
    0x02d60633#32 hread4 hnotrvc i_mul hdec hm5, hb5, ?_⟩
  rw [cpuStep_mul]; exact hag5

private theorem step_csd {canRead : Addr → Nat → Bool} (isEl : Bool)
    (m5 : SailMachine) (s5 : CPU) (base : Addr) (a : Args) (off : Nat)
    (hoff : off = if isEl then 16 else 18)
    (hfit_o : Fits a.out 8) (ho_al : a.out % 8 = 0)
    (hagree : StateAgrees canRead m5 s5) (hboard : ScalarBoard m5)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isEl, s5.mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hrw : ∀ q, canRead q 1 = true → RAMWindow q 1)
    (hpc : s5.pc = base + BitVec.ofNat 64 off)
    (ha1 : s5.reg 11#5 = addr a.out)
    (hperm_o : ∀ j < 8, canRead (addr a.out + BitVec.ofNat 64 j) 1 = true) :
    ∃ m6, stepScalar.run m5 = .ok (some i_csd) m6 ∧
      ScalarBoard m6 ∧ StateAgrees canRead m6 (cpuStep s5 i_csd) := by
  subst hoff
  have hpc_m2 : s5.pc.toNat % 2 = 0 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact pc_mod2 base hba hwin _ (by decide) (by decide)
  have hwin2 : RAMWindow s5.pc 2 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → RAMWindow s5.pc 4 := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = false → canReadSpan canRead s5.pc 2 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s5.pc) 4 = true → canReadSpan canRead s5.pc 4 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 4 (by decide)
  have hread2 : readValue s5.mem s5.pc 2 = 0xe190#16 := by
    rw [hpc]; cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read2 himg 18 (by simp [forkTextBytes]), lh0_12]
    · simp only [↓reduceIte]; rw [img_read2 himg 16 (by simp [forkTextBytes]), lh1_10]
  have hrvc : isRVC 0xe190#16 = true := by decide
  have hdec := dec_csd m5 hboard
  have hwin_o : RAMWindow (s5.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow8_of (by unfold Fits at hfit_o; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; omega)
      hrw hperm_o
  have hal_o : (s5.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [ha1]; simp only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), ho_al]
  let pcNext := (cpuAdvance s5 2).pc
  let next := setNextPC m5 pcNext
  have hbdNext := hboard.of_system (SystemRegistersAgree.setNextPC m5 pcNext)
  have hrgNext := hagree.regs.next pcNext
  have hrmNext := hagree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s5 12#5 11#5 0#12 hbdNext hrgNext hrmNext hwin_o hal_o
  have hret_s : (retireScalar 2 i_csd).run m5 = .ok true (setPC written pcNext) := by
    have hexp : (executeSupported i_csd).run next =
        .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8)))) next := by
      dsimp only [executeSupported, executeScalar, i_csd]
      simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
    dsimp only [next, pcNext] at hexp hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m5 s5 hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexp, run_bind, hexec, run_pure]
    dsimp only [pcNext]
    rw [run_tick_pc _ (cpuAdvance s5 2).pc (by rw [hregs]; exact lookup_setNextPC m5 _)]
  have hb6 : ScalarBoard (setPC written pcNext) :=
    (hbdNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pcNext)
  have hag6 : StateAgrees canRead (setPC written pcNext) (cpuStep s5 i_csd) := by
    have hr := (SailData.RegistersAgree.of_regs_eq hrgNext hregs).setPC pcNext
    refine ⟨⟨hr.pc, hr.gprs⟩, ?_⟩
    rw [cpuStep_csd]; unfold store64Mem
    simpa [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using
      hram'.of_mem_eq (after := setPC written pcNext) rfl
  exact ⟨setPC written pcNext, stepScalar_rvc m5 (setPC written pcNext) s5 hagree hboard hpc_m2
    hwin2 hwin4 hmap2 hmap4 0xe190#16 hread2 hrvc i_csd hdec hret_s, hb6, hag6⟩

private theorem step_li0 {canRead : Addr → Nat → Bool} (isEl : Bool)
    (m6 : SailMachine) (s6 : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isEl then 18 else 20)
    (hagree : StateAgrees canRead m6 s6) (hboard : ScalarBoard m6)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isEl, s6.mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hpc : s6.pc = base + BitVec.ofNat 64 off) :
    ∃ m7, stepScalar.run m6 = .ok (some i_li0) m7 ∧
      ScalarBoard m7 ∧ StateAgrees canRead m7 (cpuStep s6 i_li0) := by
  subst hoff
  have hpc_m2 : s6.pc.toNat % 2 = 0 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact pc_mod2 base hba hwin _ (by decide) (by decide)
  have hwin2 : RAMWindow s6.pc 2 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → RAMWindow s6.pc 4 := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = false → canReadSpan canRead s6.pc 2 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s6.pc) 4 = true → canReadSpan canRead s6.pc 4 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 4 (by decide)
  have hread2 : readValue s6.mem s6.pc 2 = 0x4501#16 := by
    rw [hpc]; cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read2 himg 20 (by simp [forkTextBytes]), lh0_14]
    · simp only [↓reduceIte]; rw [img_read2 himg 18 (by simp [forkTextBytes]), lh1_12]
  have hrvc : isRVC 0x4501#16 = true := by decide
  have hdec := dec_li0 m6 hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m6 s6 hagree hboard 2 i_li0 exp 10#5 0#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s6 2).pc
      have hexec := exec_ITYPE (setNextPC m6 (cpuAdvance s6 2).pc) s6 hrg
        ((0#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have h0 : s6.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((0#6 : BitVec 6).signExtend 12).signExtend 64 = 0#64 from by decide] using hexec)
  obtain ⟨m7, hm7, hb7, hag7⟩ := hret
  refine ⟨m7, stepScalar_rvc m6 m7 s6 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 hrvc i_li0 hdec hm7, hb7, ?_⟩
  rw [cpuStep_li0]; exact hag7

private theorem step_li4 {canRead : Addr → Nat → Bool} (isEl : Bool)
    (m4 : SailMachine) (s4 : CPU) (base : Addr) (off : Nat)
    (hoff : off = if isEl then 22 else 24)
    (hagree : StateAgrees canRead m4 s4) (hboard : ScalarBoard m4)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isEl, s4.mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hpc : s4.pc = base + BitVec.ofNat 64 off) :
    ∃ m5, stepScalar.run m4 = .ok (some i_li4) m5 ∧
      ScalarBoard m5 ∧ StateAgrees canRead m5 (cpuStep s4 i_li4) := by
  subst hoff
  have hpc_m2 : s4.pc.toNat % 2 = 0 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact pc_mod2 base hba hwin _ (by decide) (by decide)
  have hwin2 : RAMWindow s4.pc 2 := by
    rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 2) (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → RAMWindow s4.pc 4 := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hwin.offset (size := 4) (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = false → canReadSpan canRead s4.pc 2 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 2 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s4.pc) 4 = true → canReadSpan canRead s4.pc 4 = true := by
    intro _; rw [hpc]; cases isEl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact fetch_map_28 _ base himgRead hpad hwin _ 4 (by decide)
  have hread2 : readValue s4.mem s4.pc 2 = 0x4511#16 := by
    rw [hpc]; cases isEl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [img_read2 himg 24 (by simp [forkTextBytes]), lh0_18]
    · simp only [↓reduceIte]; rw [img_read2 himg 22 (by simp [forkTextBytes]), lh1_16]
  have hrvc : isRVC 0x4511#16 = true := by decide
  have hdec := dec_li4 m4 hboard
  let exp : instruction := .Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hret := retire_gpr_expanded m4 s4 hagree hboard 2 i_li4 exp 10#5 4#64
    (by simp [executeSupported, executeScalar, exp, sign_extend, Sail.BitVec.signExtend])
    (by
      have hrg := hagree.regs.next (cpuAdvance s4 2).pc
      have hexec := exec_ITYPE (setNextPC m4 (cpuAdvance s4 2).pc) s4 hrg
        ((4#6 : BitVec 6).signExtend 12) 0#5 10#5 .ADDI
      have h0 : s4.reg 0#5 = 0#64 := rfl
      have hz : zreg = .Regidx 0#5 := rfl
      dsimp only [exp]; rw [hz]
      simpa [h0, show ((4#6 : BitVec 6).signExtend 12).signExtend 64 = 4#64 from by decide] using hexec)
  obtain ⟨m5, hm5, hb5, hag5⟩ := hret
  refine ⟨m5, stepScalar_rvc m4 m5 s4 hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x4511#16 hread2 hrvc i_li4 hdec hm5, hb5, ?_⟩
  rw [cpuStep_li4]; exact hag5

private theorem step_ret_at {canRead : Addr → Nat → Bool} (isEl : Bool)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off ≤ forkTextBytes isEl - 2)
    (hlh : lHalf isEl off = 0x8082#16)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hwin : RAMWindow base 28) (hba : base.toNat % 4 = 0)
    (himg : ∀ i < forkTextBytes isEl, s.mem (base + BitVec.ofNat 64 i) = linkedByte isEl i)
    (himgRead : ∀ q, Within base.toNat (forkTextBytes isEl) q → canRead q 1 = true)
    (hpad : isEl = true → canRead (base + 26#64) 1 = true ∧ canRead (base + 27#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (heven : off % 2 = 0) (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i_jr) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s i_jr) := by
  have hft : forkTextBytes isEl ≤ 28 := by cases isEl <;> simp [forkTextBytes]
  have hpc_m2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2 base hba hwin off (by omega) heven
  have hwin2 : RAMWindow s.pc 2 := by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega)
  have hft2 : 2 ≤ forkTextBytes isEl := by cases isEl <;> simp [forkTextBytes]
  have aligned4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → off + 4 ≤ 28 := by
    intro hal
    have hm4 : s.pc.toNat % 4 = 0 := by
      have hmod : (s.pc.toNat : Int).tmod 4 = 0 := by
        simpa [is_aligned_vaddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast] using hal
      rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _),
        show (4 : Int) = ((4 : Nat) : Int) from rfl, ← Int.natCast_emod] at hmod
      exact Int.ofNat.inj hmod
    have hno := hwin.noWrap
    have hoff_lt : off < 2 ^ 64 := by omega
    have hlt : base.toNat + off < 2 ^ 64 := by omega
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hlt] at hm4
    omega
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro hal
    have h4 := aligned4 hal
    rw [hpc]; exact hwin.offset (k := off) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := by
    intro _; rw [hpc]; exact fetch_map_28 isEl base himgRead hpad hwin off 2 (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := by
    intro hal
    have h4 := aligned4 hal
    rw [hpc]; exact fetch_map_28 isEl base himgRead hpad hwin off 4 h4
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, img_read2 himg off (by omega), hlh]
  have hrvc : isRVC 0x8082#16 = true := by decide
  have hdec := dec_jr m hboard
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hz : zreg = .Regidx 0#5 := rfl
  have hret := retire_jump_expanded m s hagree hboard 2 i_jr exp (s.reg 1#5)
    (by simp [executeSupported, executeScalar, exp, zeros])
    (by
      have hbd := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
      have hrg := hagree.regs.next (cpuAdvance s 2).pc
      have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s hrg hbd 1#5 0#5
        (cpuAdvance s 2).pc (lookup_setNextPC m _) hra
      simpa [exp, hz] using hexec)
  obtain ⟨m', hm', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s hagree hboard hpc_m2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc i_jr hdec hm', hb', ?_⟩
  rw [cpuStep_jr]; exact hag'

/-! ### Full Execution Theorem & Contract Proofs -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (noOv : Bool)
    (hno_spec : if noOv = true then prodNat m a < 2 ^ 64 else 2 ^ 64 ≤ prodNat m a)
    (hentry : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) :
    ∃ f evs,
      SailWalk e.canRead e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := if noOv = true then Status.OK else Status.INVALID_OVERFLOW
          after := f.cpu.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := if noOv = true then 8 else 6 } ∧
      (noOv = true → ∀ p, f.cpu.mem p =
        store64Mem m (addr a.out) (BitVec.ofNat 64 (prodNat m a)) p) ∧
      (noOv = false → ∀ p, f.cpu.mem p = m p) ∧
      (∀ p, ¬spec.writable m a p → f.cpu.mem p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f ∧
      Contract.dataBytes e false evs =
        (([⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩,
           ⟨false, addr (a.config + limitOffset a.fork), 8⟩].flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
      Contract.dataBytes e true evs =
        (if noOv = true then
          ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
            fun p => !decide (Contract.stack e p) && !decide (Contract.image e p))
         else []) := by
  obtain ⟨hfk_or, hcfg_al, hcfg_fit, hout_al, hout_fit, _hapart⟩ := hentry
  obtain ⟨v, hv_mem, hv_fk, htb, heoff, hbd, hvw, hpl, himgR, hrw', _hex⟩ := hfmatch
  let isEl := decide (a.fork = .electra)
  have helec_eq : decide (v.imageIdx ≠ 0) = isEl := variant_imageIdx_eq hv_mem hv_fk
  have hboard0 : ScalarBoard e.sail := hbd ▸ hadm.board
  have hview0 : StateAgrees e.canRead e.sail e.cpu := hvw ▸ hadm.view
  obtain ⟨hwin, hba, himg_s0, hpad⟩ :
      RAMWindow e.base 28 ∧ e.base.toNat % 4 = 0 ∧
      (∀ i < forkTextBytes isEl, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte isEl i) ∧
      (isEl = true → e.canRead (e.base + 26#64) 1 = true ∧ e.canRead (e.base + 27#64) 1 = true) := by
    rw [helec_eq] at hpl; exact hpl ▸ hadm.placed
  have himgR' : ∀ p, Within e.base.toNat (forkTextBytes isEl) p → e.canRead p 1 = true := by
    intro p hp; rw [helec_eq] at himgR; exact (himgR ▸ hadm.imageRead) p hp
  have himgRead_s : ∀ q, Within e.base.toNat (forkTextBytes isEl) q → e.canRead q 1 = true := himgR'
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [heoff] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.config := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.out := by
    simpa [argsList, addr, Lantern.Reference.addr] using hadm.argRegs 1 (by simp [argsList])
  have hmem0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hreq_fit : Fits (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB; omega
  have hreq_al : (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) % 8 = 0 := by
    unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB; omega
  have hlim_fit : Fits (a.config + limitOffset a.fork) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit
    unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK
    rcases hfk_or with h | h <;> simp [h] <;> omega
  have hlim_al : (a.config + limitOffset a.fork) % 8 = 0 := by
    unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK
    rcases hfk_or with h | h <;> simp [h] <;> omega
  have hperm_req : ∀ j < 8, e.canRead (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by unfold Fits at hreq_fit; omega)]
    change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hreq_fit; omega)]
    unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
  have hperm_lim : ∀ j < 8, e.canRead (addr (a.config + limitOffset a.fork) + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat _ j (by unfold Fits at hlim_fit; omega)]
    change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega)]
    unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
    rcases hfk_or with h | h <;> simp [h] <;> omega
  have hperm_o : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    apply (hadm.writePerm _ _).1
    rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
    change Within a.out 8 (addr (a.out + j))
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
    omega
  -- Step 0 (off 0): ld a2, 320(a0)
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_ld_req isEl e.sail e.cpu e.base a hreq_fit hreq_al
    hview0 hboard0 hwin hba himg_s0 himgRead_s hpad hrw' hpc0 ha0 hperm_req
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i_ld_req := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq, cpuStep_ld_req, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_ld_req, cpuPut_mem, cpuAdvance_mem]
  have hs1_a0 : s1.reg 10#5 = addr a.config := by
    rw [hs1_eq, cpuStep_ld_req, cpuPut_reg]; simp [ha0]
  have hs1_a1 : s1.reg 11#5 = addr a.out := by
    rw [hs1_eq, cpuStep_ld_req, cpuPut_reg]; simp [ha1]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (maxRequestBlocksDeneb m a) := by
    rw [hs1_eq, cpuStep_ld_req, cpuPut_reg]
    simp only [ha0]
    rw [show addr a.config + 320#64 = addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) from by
      simpa [CONFIG_MAX_REQUEST_BLOCKS_DENEB] using
        addr_add_nat a.config 320 (by unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB at hreq_fit; omega)]
    have hm_eq : e.cpu.mem = m := funext hmem0
    rw [hm_eq, read64Mem_eq_ofNat_u64At m _ hreq_fit]; rfl
  have hs1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [hs1_eq, cpuStep_ld_req, cpuPut_reg]; simp
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 := by rw [hs1_eq, cpuStep_ld_req, cpuPut_reg]; simp
  have hs1_pres : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs1_eq, cpuStep_ld_req, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 12#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases h0 : BitVec.ofNat 5 r = 0#5 <;> simp [h0, hne, CPU.reg] <;> rfl
  -- Step 1 (off 4): ld a3, 920(a0)  (or c.ld a3, 208(a0))
  obtain ⟨m2, hm2, hb2, hag2⟩ :
      ∃ m2, stepScalar.run m1 = .ok (some (i_lim isEl)) m2 ∧
        ScalarBoard m2 ∧ StateAgrees e.canRead m2 (cpuStep s1 (i_lim isEl)) := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel]
      have hfit' : Fits (a.config + CONFIG_MAX_BLOBS_PER_BLOCK) 8 := by simpa [limitOffset, hfk] using hlim_fit
      have hal' : (a.config + CONFIG_MAX_BLOBS_PER_BLOCK) % 8 = 0 := by simpa [limitOffset, hfk] using hlim_al
      have hperm' : ∀ j < 8, e.canRead (addr (a.config + CONFIG_MAX_BLOBS_PER_BLOCK) + BitVec.ofNat 64 j) 1 = true := by
        simpa [limitOffset, hfk] using hperm_lim
      exact step_ld_den m1 s1 e.base a hfit' hal' hag1 hb1 hwin hba (by simpa [hel, hs1_mem] using himg_s0)
        (by simpa [hel] using himgRead_s) hrw' hs1_pc hs1_a0 hperm'
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel]
      have hfit' : Fits (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA) 8 := by simpa [limitOffset, hfk] using hlim_fit
      have hal' : (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA) % 8 = 0 := by simpa [limitOffset, hfk] using hlim_al
      have hperm' : ∀ j < 8, e.canRead (addr (a.config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA) + BitVec.ofNat 64 j) 1 = true := by
        simpa [limitOffset, hfk] using hperm_lim
      exact step_cld_el m1 s1 e.base a hfit' hal' hag1 hb1 hwin hba (by simpa [hel, hs1_mem] using himg_s0)
        (by simpa [hel] using himgRead_s) (hpad hel) hrw' hs1_pc hs1_a0 hperm'
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 (i_lim isEl) := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (if isEl then 6 else 8) := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq ⊢
      rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_pc, cpuAdvance_pc,
        hs1_pc, BitVec.add_assoc]; rfl
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq ⊢
      rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_pc, cpuAdvance_pc,
        hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.cpu.mem := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_mem, cpuAdvance_mem, hs1_mem]
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_a0 : s2.reg 10#5 = addr a.config := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_reg]; simp [hs1_a0]
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_reg]; simp [hs1_a0]
  have hs2_a1 : s2.reg 11#5 = addr a.out := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_reg]; simp [hs1_a1]
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_reg]; simp [hs1_a1]
  have hs2_a2 : s2.reg 12#5 = BitVec.ofNat 64 (maxRequestBlocksDeneb m a) := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_reg]; simp [hs1_a2]
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_reg]; simp [hs1_a2]
  have hs2_a3 : s2.reg 13#5 = BitVec.ofNat 64 (maxBlobsPerBlock m a) := by
    have hm_eq : e.cpu.mem = m := funext hmem0
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq
      rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_reg]
      simp only [hs1_a0, hs1_mem, hm_eq]
      rw [show addr a.config + 920#64 = addr (a.config + limitOffset a.fork) from by
        have hfit' : a.config + 920 < 2 ^ 64 := by
          have := hlim_fit; unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK at this; simp [hfk] at this; omega
        simpa [limitOffset, hfk, CONFIG_MAX_BLOBS_PER_BLOCK] using addr_add_nat a.config 920 hfit']
      rw [read64Mem_eq_ofNat_u64At m _ hlim_fit]; rfl
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq
      rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_reg]
      simp only [hs1_a0, hs1_mem, hm_eq]
      rw [show addr a.config + 208#64 = addr (a.config + limitOffset a.fork) from by
        have hfit' : a.config + 208 < 2 ^ 64 := by
          have := hlim_fit; unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA at this; simp [hfk] at this; omega
        simpa [limitOffset, hfk, CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA] using addr_add_nat a.config 208 hfit']
      rw [read64Mem_eq_ofNat_u64At m _ hlim_fit]; rfl
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_reg]; simp [hs1_ra]
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_reg]; simp [hs1_ra]
  have hs2_sp : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_reg]; simp [hs1_sp]
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_reg]; simp [hs1_sp]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne : BitVec.ofNat 5 r ≠ 13#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim false = i_ld_den from rfl, cpuStep_ld_den, cpuPut_reg]
      simp [hne0, hne, hs1_pres r hr]
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel] at hs2_eq; rw [hs2_eq, show i_lim true = i_cld_el from rfl, cpuStep_cld_el, cpuPut_reg]
      simp [hne0, hne, hs1_pres r hr]
  -- Step 2 (off 6/8): mulhu a4, a2, a3
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_mulhu isEl m2 s2 e.base (if isEl then 6 else 8) rfl
    hag2 hb2 hwin hba (hs2_mem ▸ himg_s0) himgRead_s hpad hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i_mulhu := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (if isEl then 10 else 12) := by
    rw [hs3_eq, cpuStep_mulhu, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc]
    cases isEl <;> rfl
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_mulhu, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_a1 : s3.reg 11#5 = addr a.out := by rw [hs3_eq, cpuStep_mulhu, cpuPut_reg]; simp [hs2_a1]
  have hs3_a2 : s3.reg 12#5 = BitVec.ofNat 64 (maxRequestBlocksDeneb m a) := by
    rw [hs3_eq, cpuStep_mulhu, cpuPut_reg]; simp [hs2_a2]
  have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (maxBlobsPerBlock m a) := by
    rw [hs3_eq, cpuStep_mulhu, cpuPut_reg]; simp [hs2_a3]
  have hreq_nat : (BitVec.ofNat 64 (maxRequestBlocksDeneb m a)).toNat = maxRequestBlocksDeneb m a := by
    dsimp only [maxRequestBlocksDeneb]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMaxRequestBlobSidecars.u64At_lt m _)]
  have hlim_nat : (BitVec.ofNat 64 (maxBlobsPerBlock m a)).toNat = maxBlobsPerBlock m a := by
    dsimp only [maxBlobsPerBlock]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMaxRequestBlobSidecars.u64At_lt m _)]
  have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 (prodNat m a / 2 ^ 64) := by
    rw [hs3_eq, cpuStep_mulhu, cpuPut_reg]
    simp only [hs2_a2, hs2_a3, hreq_nat, hlim_nat]; rfl
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_eq, cpuStep_mulhu, cpuPut_reg]; simp [hs2_ra]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by rw [hs3_eq, cpuStep_mulhu, cpuPut_reg]; simp [hs2_sp]
  have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs3_eq, cpuStep_mulhu, cpuPut_reg]
    have hne : BitVec.ofNat 5 r ≠ 14#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp [lp64dPreservedRegs] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    simp [hne0, hne, hs2_pres r hr]
  -- Step 3 (off 10/12): c.bnez a4, +12
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_bnez isEl m3 s3 e.base (if isEl then 10 else 12) rfl
    hag3 hb3 hwin hba (hs3_mem ▸ himg_s0) himgRead_s hpad hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i_bnez := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_mem : s4.mem = e.cpu.mem := by
    rw [hs4_eq, cpuStep_bnez]; by_cases h : s3.reg 14#5 ≠ 0#64 <;> simp [h, hs3_mem]
  have hs4_reg : ∀ r, s4.reg r = s3.reg r := by
    intro r; rw [hs4_eq, cpuStep_bnez]
    by_cases h : s3.reg 14#5 ≠ 0#64 <;> simp [h] <;> rfl
  have hs4_a1 : s4.reg 11#5 = addr a.out := (hs4_reg _).trans hs3_a1
  have hs4_a2 : s4.reg 12#5 = BitVec.ofNat 64 (maxRequestBlocksDeneb m a) := (hs4_reg _).trans hs3_a2
  have hs4_a3 : s4.reg 13#5 = BitVec.ofNat 64 (maxBlobsPerBlock m a) := (hs4_reg _).trans hs3_a3
  have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := (hs4_reg _).trans hs3_ra
  have hs4_sp : s4.reg 2#5 = e.cpu.reg 2#5 := (hs4_reg _).trans hs3_sp
  have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) :=
    fun r hr => (hs4_reg _).trans (hs3_pres r hr)
  have hzero_iff := high_zero_iff (maxRequestBlocksDeneb m a) (maxBlobsPerBlock m a)
    (ComputeMaxRequestBlobSidecars.u64At_lt m _) (ComputeMaxRequestBlobSidecars.u64At_lt m _)
  have hacc0 : dataAccessesAt e.cpu i_ld_req = [⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩] := by
    simp [dataAccessesAt, ha0]
    simpa [CONFIG_MAX_REQUEST_BLOCKS_DENEB] using
      addr_add_nat a.config 320 (by unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB at hreq_fit; omega)
  have hacc1 : dataAccessesAt s1 (i_lim isEl) = [⟨false, addr (a.config + limitOffset a.fork), 8⟩] := by
    rcases hfk_or with hfk | hfk
    · have hel : isEl = false := by simp [isEl, hfk]
      rw [hel, show i_lim false = i_ld_den from rfl]
      simp [dataAccessesAt, hs1_a0]
      have hfit' : a.config + 920 < 2 ^ 64 := by
        have := hlim_fit; unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK at this; simp [hfk] at this; omega
      simpa [limitOffset, hfk, CONFIG_MAX_BLOBS_PER_BLOCK] using addr_add_nat a.config 920 hfit'
    · have hel : isEl = true := by simp [isEl, hfk]
      rw [hel, show i_lim true = i_cld_el from rfl]
      simp [dataAccessesAt, hs1_a0]
      have hfit' : a.config + 208 < 2 ^ 64 := by
        have := hlim_fit; unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA at this; simp [hfk] at this; omega
      simpa [limitOffset, hfk, CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA] using addr_add_nat a.config 208 hfit'
  have hacc2 : dataAccessesAt s2 i_mulhu = [] := rfl
  have hacc3 : dataAccessesAt s3 i_bnez = [] := rfl
  cases noOv
  · -- Overflow path (6 steps)
    simp only [Bool.false_eq_true, ↓reduceIte] at hno_spec
    have hne0 : s3.reg 14#5 ≠ 0#64 := by
      rw [hs3_a4]; intro heq; have := hzero_iff.mp heq; unfold prodNat at hno_spec; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (if isEl then 22 else 24) := by
      rw [hs4_eq, cpuStep_bnez, ite_eq_left hne0, hs3_pc, BitVec.add_assoc]
      cases isEl <;> rfl
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_li4 isEl m4 s4 e.base (if isEl then 22 else 24) rfl
      hag4 hb4 hwin hba (hs4_mem ▸ himg_s0) himgRead_s hpad hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i_li4 := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (if isEl then 24 else 26) := by
      rw [hs5_eq, cpuStep_li4, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]
      cases isEl <;> rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_li4, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a0 : s5.reg 10#5 = 4#64 := by rw [hs5_eq, cpuStep_li4, cpuPut_reg]; rfl
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuStep_li4, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuStep_li4, cpuPut_reg]; simp [hs4_sp]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_li4, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [hne0, hne, hs4_pres r hr]
    have hra_even : (s5.reg 1#5).toNat % 2 = 0 := by rw [hs5_ra]; exact hadm.raEven
    have hlh_ret : lHalf isEl (if isEl then 24 else 26) = 0x8082#16 := by
      cases isEl
      · exact lh0_1a
      · exact lh1_18
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_ret_at isEl m5 s5 e.base (if isEl then 24 else 26)
      (by cases isEl <;> simp [forkTextBytes]) hlh_ret hag5 hb5 hwin hba (hs5_mem ▸ himg_s0)
      himgRead_s hpad hs5_pc (by cases isEl <;> decide) hra_even
    obtain ⟨f, hf_eq⟩ : ∃ f : CPU, f = cpuStep s5 i_jr := ⟨_, rfl⟩
    rw [← hf_eq] at hag6
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_req, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (i_lim isEl), none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_mulhu, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_bnez, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_li4, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_jr, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m6 f evs :=
      .step rfl hm1 hs1_eq hag1
        (.step (by cases isEl <;> rfl) hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3
            (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5
                (.last rfl hm6 hf_eq hag6)))))
    have hf_mem : ∀ p, f.mem p = m p := fun p => by
      rw [hf_eq, cpuStep_jr]; exact (congrFun hs5_mem p).trans (hmem0 p)
    have hreads_eq : Contract.dataBytes e false evs =
        (([⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩,
           ⟨false, addr (a.config + limitOffset a.fork), 8⟩].flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      dsimp only [Contract.dataBytes, evs]; rw [hacc0, hacc1, hacc2, hacc3]; simp [dataAccessesAt]
    have hwrites_eq : Contract.dataBytes e true evs = [] := by
      dsimp only [Contract.dataBytes, evs]; rw [hacc0, hacc1, hacc2, hacc3]; simp [dataAccessesAt]
    have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp
      rw [hreads_eq, List.mem_filter] at hp
      have hp1 := hp.1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [addr_add_nat _ j (by unfold Fits at hreq_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hreq_fit; omega)]
        unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
      · rw [addr_add_nat _ j (by unfold Fits at hlim_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega)]
        unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
        rcases hfk_or with h | h <;> simp [h] <;> omega
    have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp; rw [hwrites_eq] at hp; cases hp
    have hstatus : (f.reg 10).toNat = Status.INVALID_OVERFLOW := by
      rw [hf_eq, cpuStep_jr]; change (s5.reg 10#5).toNat = 4; rw [hs5_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hproj : Contract.project e f evs =
        { status := Status.INVALID_OVERFLOW
          after := f.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 6 } := by
      dsimp only [Contract.project]
      rw [hstatus, hcalls, hstk]; rfl
    have hret : Contract.Returned e ⟨m6, f⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hf_eq, cpuStep_jr]; exact hs5_ra
      · intro r hr; rw [hf_eq, cpuStep_jr]; exact hs5_pres r hr
    exact ⟨⟨m6, f⟩, evs, hwalk, hproj, fun h => by simp at h, fun _ => hf_mem,
      fun p _ => hf_mem p, hreads_in, hwrites_in, hret, hreads_eq, hwrites_eq⟩
  · -- Non-overflow path (8 steps)
    simp only [↓reduceIte] at hno_spec
    have heq0 : s3.reg 14#5 = 0#64 := by rw [hs3_a4]; exact hzero_iff.mpr hno_spec
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (if isEl then 12 else 14) := by
      rw [hs4_eq, cpuStep_bnez, ite_eq_right (by simp [heq0]), cpuAdvance_pc, hs3_pc, BitVec.add_assoc]
      cases isEl <;> rfl
    obtain ⟨m5, hm5, hb5, hag5⟩ := step_mul isEl m4 s4 e.base (if isEl then 12 else 14) rfl
      hag4 hb4 hwin hba (hs4_mem ▸ himg_s0) himgRead_s hpad hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i_mul := ⟨_, rfl⟩
    rw [← hs5_eq] at hag5
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (if isEl then 16 else 18) := by
      rw [hs5_eq, cpuStep_mul, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc]
      cases isEl <;> rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq, cpuStep_mul, cpuPut_mem, cpuAdvance_mem, hs4_mem]
    have hs5_a1 : s5.reg 11#5 = addr a.out := by rw [hs5_eq, cpuStep_mul, cpuPut_reg]; simp [hs4_a1]
    have hs5_a2 : s5.reg 12#5 = BitVec.ofNat 64 (prodNat m a) := by
      rw [hs5_eq, cpuStep_mul, cpuPut_reg]
      simp only [hs4_a2, hs4_a3, hreq_nat, hlim_nat]
      change BitVec.ofNat 64 (prodNat m a % 2 ^ 64) = _
      rw [Nat.mod_eq_of_lt hno_spec]
    have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_eq, cpuStep_mul, cpuPut_reg]; simp [hs4_ra]
    have hs5_sp : s5.reg 2#5 = e.cpu.reg 2#5 := by rw [hs5_eq, cpuStep_mul, cpuPut_reg]; simp [hs4_sp]
    have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs5_eq, cpuStep_mul, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 12#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [hne0, hne, hs4_pres r hr]
    -- Step 5 (off 16/18): c.sd a2, 0(a1)
    obtain ⟨m6, hm6, hb6, hag6⟩ := step_csd isEl m5 s5 e.base a (if isEl then 16 else 18) rfl
      hout_fit hout_al hag5 hb5 hwin hba (hs5_mem ▸ himg_s0) himgRead_s hpad hrw' hs5_pc hs5_a1 hperm_o
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i_csd := ⟨_, rfl⟩
    rw [← hs6_eq] at hag6
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (if isEl then 18 else 20) := by
      rw [hs6_eq, cpuStep_csd, cpuAdvance_pc, hs5_pc, BitVec.add_assoc]
      cases isEl <;> rfl
    have hs6_mem : ∀ p, s6.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (prodNat m a)) p := by
      intro p
      rw [hs6_eq, cpuStep_csd]; dsimp only
      rw [hs5_a1, hs5_a2]
      have h1 : ∀ q, s5.mem q = m q := fun q => (congrFun hs5_mem q).trans (hmem0 q)
      simp only [store64Mem, h1]
    have hs6_img : ∀ i < forkTextBytes isEl, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte isEl i := by
      intro i hi
      rw [hs6_mem, store64Mem_outside m a.out _ hout_fit _]
      · exact (hmem0 _).symm.trans (himg_s0 i hi)
      · intro hw
        apply hadm.dataApart _ hw
        unfold Contract.image Within
        have hno := hwin.noWrap
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hft : forkTextBytes isEl ≤ 28 := by cases isEl <;> simp [forkTextBytes]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64)]
        rw [hnat, htb, helec_eq]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
    have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_eq, cpuStep_csd_reg, hs5_ra]
    have hs6_sp : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_eq, cpuStep_csd_reg, hs5_sp]
    have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs6_eq, cpuStep_csd_reg]; exact hs5_pres r hr
    -- Step 6 (off 18/20): c.li a0, 0
    obtain ⟨m7, hm7, hb7, hag7⟩ := step_li0 isEl m6 s6 e.base (if isEl then 18 else 20) rfl
      hag6 hb6 hwin hba hs6_img himgRead_s hpad hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i_li0 := ⟨_, rfl⟩
    rw [← hs7_eq] at hag7
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (if isEl then 20 else 22) := by
      rw [hs7_eq, cpuStep_li0, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc]
      cases isEl <;> rfl
    have hs7_mem : s7.mem = s6.mem := by rw [hs7_eq, cpuStep_li0, cpuPut_mem, cpuAdvance_mem]
    have hs7_a0 : s7.reg 10#5 = 0#64 := by rw [hs7_eq, cpuStep_li0, cpuPut_reg]; rfl
    have hs7_ra : s7.reg 1#5 = e.cpu.reg 1#5 := by rw [hs7_eq, cpuStep_li0, cpuPut_reg]; simp [hs6_ra]
    have hs7_sp : s7.reg 2#5 = e.cpu.reg 2#5 := by rw [hs7_eq, cpuStep_li0, cpuPut_reg]; simp [hs6_sp]
    have hs7_pres : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hs7_eq, cpuStep_li0, cpuPut_reg]
      have hne : BitVec.ofNat 5 r ≠ 10#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp [lp64dPreservedRegs] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp [hne0, hne, hs6_pres r hr]
    -- Step 7 (off 20/22): c.jr ra
    have hra_even : (s7.reg 1#5).toNat % 2 = 0 := by rw [hs7_ra]; exact hadm.raEven
    have hlh_ret : lHalf isEl (if isEl then 20 else 22) = 0x8082#16 := by
      cases isEl
      · exact lh0_16
      · exact lh1_14
    obtain ⟨m8, hm8, hb8, hag8⟩ := step_ret_at isEl m7 s7 e.base (if isEl then 20 else 22)
      (by cases isEl <;> simp [forkTextBytes]) hlh_ret hag7 hb7 hwin hba (hs7_mem ▸ hs6_img)
      himgRead_s hpad hs7_pc (by cases isEl <;> decide) hra_even
    obtain ⟨f, hf_eq⟩ : ∃ f : CPU, f = cpuStep s7 i_jr := ⟨_, rfl⟩
    rw [← hf_eq] at hag8
    let evs : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld_req, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (i_lim isEl), none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_mulhu, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_bnez, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_mul, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_csd, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_li0, none⟩,
       ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_jr, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu m8 f evs :=
      .step rfl hm1 hs1_eq hag1
        (.step (by cases isEl <;> rfl) hm2 hs2_eq hag2
          (.step rfl hm3 hs3_eq hag3
            (.step rfl hm4 hs4_eq hag4
              (.step rfl hm5 hs5_eq hag5
                (.step rfl hm6 hs6_eq hag6
                  (.step rfl hm7 hs7_eq hag7
                    (.last rfl hm8 hf_eq hag8)))))))
    have hf_mem : ∀ p, f.mem p = store64Mem m (addr a.out) (BitVec.ofNat 64 (prodNat m a)) p := by
      intro p; rw [hf_eq, cpuStep_jr]; exact (congrFun hs7_mem p).trans (hs6_mem p)
    have hacc5 : dataAccessesAt s5 i_csd = [⟨true, addr a.out, 8⟩] := by
      simp [dataAccessesAt, hs5_a1]
    have hreads_eq : Contract.dataBytes e false evs =
        (([⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩,
           ⟨false, addr (a.config + limitOffset a.fork), 8⟩].flatMap DataAccess.addresses).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      dsimp only [Contract.dataBytes, evs]; rw [hacc0, hacc1, hacc2, hacc3, hacc5]; simp [dataAccessesAt]
    have hwrites_eq : Contract.dataBytes e true evs =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      dsimp only [Contract.dataBytes, evs]; rw [hacc0, hacc1, hacc2, hacc3, hacc5]; simp [dataAccessesAt]
    have hreads_in : ∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p := by
      intro p hp
      rw [hreads_eq, List.mem_filter] at hp
      have hp1 := hp.1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [addr_add_nat _ j (by unfold Fits at hreq_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hreq_fit; omega)]
        unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
      · rw [addr_add_nat _ j (by unfold Fits at hlim_fit; omega)]
        change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega)]
        unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
        rcases hfk_or with h | h <;> simp [h] <;> omega
    have hwrites_in : ∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p := by
      intro p hp
      rw [hwrites_eq, List.mem_filter] at hp
      have hp1 := hp.1
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩
      rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
      change Within a.out 8 (addr (a.out + j))
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
      omega
    have hunch : ∀ p, ¬spec.writable m a p → f.mem p = m p := by
      intro p hnw
      rw [hf_mem p, store64Mem_outside m a.out _ hout_fit p hnw]
    have hstatus : (f.reg 10).toNat = Status.OK := by
      rw [hf_eq, cpuStep_jr]; change (s7.reg 10#5).toNat = 0; rw [hs7_a0]; rfl
    have hcalls : Contract.calls e evs = [] := by simp [Contract.calls, evs]
    have hstk : Contract.stackUse e evs = 0 := by
      simp [Contract.stackUse, evs, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
      have hlt := (e.cpu.reg 2#5).isLt; omega
    have hproj : Contract.project e f evs =
        { status := Status.OK
          after := f.mem
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := 8 } := by
      dsimp only [Contract.project]
      rw [hstatus, hcalls, hstk]; rfl
    have hret : Contract.Returned e ⟨m8, f⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hf_eq, cpuStep_jr]; exact hs7_ra
      · intro r hr; rw [hf_eq, cpuStep_jr]; exact hs7_pres r hr
    exact ⟨⟨m8, f⟩, evs, hwalk, hproj, fun _ => hf_mem, fun h => by simp at h,
      hunch, hreads_in, hwrites_in, hret, hreads_eq, hwrites_eq⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hfmatch⟩
  by_cases hlt : prodNat m a < 2 ^ 64
  · obtain ⟨f, evs, hwalk, hproj, hmem_ok, _, hunch, hr, hw, hret, _, _⟩ :=
      eval_fn e m a true hlt hent hfix hadm hfmatch
    have hexec : e.execRun e.sail e.cpu f.sail f.cpu evs := by
      rcases hfmatch with ⟨v, _, _, _, _, _, _, _, _, _, hex⟩
      rw [hex]; exact hwalk
    refine ⟨⟨f, Contract.project e f.cpu evs, evs, hexec, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj'⟩
    have hexec' : SailWalk e.canRead e.sail e.cpu f'.sail f'.cpu evs' := by
      rcases hfmatch with ⟨v, _, _, _, _, _, _, _, _, _, hex⟩
      rw [hex] at hw'; exact hw'
    obtain ⟨hm_eq, hcpu_eq, rfl⟩ := SailWalk.unique hwalk hexec'
    have hf_eq : f' = f := by cases f; cases f'; cases hm_eq; cases hcpu_eq; rfl
    subst hf_eq
    rw [hproj', hproj]
    refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
      fun p hnw _ _ => hunch p hnw,
      fun hne => by simp [Status.OK] at hne, fun _ => rfl,
      (fun c hc => by cases hc), by dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]; exact Nat.le_refl _,
      by simp [stepBound], rfl⟩, hret⟩
    dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]
    rw [result_no_overflow hent.1 hlt]
    refine ⟨rfl, hlt, ?_⟩
    have hm : f'.cpu.mem = store64Mem m (addr a.out) (BitVec.ofNat 64 (prodNat m a)) :=
      funext (hmem_ok rfl)
    rw [hm, u64At_store64Mem m a.out _ hent.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · have hge : 2 ^ 64 ≤ prodNat m a := by omega
    obtain ⟨f, evs, hwalk, hproj, _, hmem_ov, hunch, hr, hw, hret, _, _⟩ :=
      eval_fn e m a false hge hent hfix hadm hfmatch
    have hexec : e.execRun e.sail e.cpu f.sail f.cpu evs := by
      rcases hfmatch with ⟨v, _, _, _, _, _, _, _, _, _, hex⟩
      rw [hex]; exact hwalk
    refine ⟨⟨f, Contract.project e f.cpu evs, evs, hexec, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj'⟩
    have hexec' : SailWalk e.canRead e.sail e.cpu f'.sail f'.cpu evs' := by
      rcases hfmatch with ⟨v, _, _, _, _, _, _, _, _, _, hex⟩
      rw [hex] at hw'; exact hw'
    obtain ⟨hm_eq, hcpu_eq, rfl⟩ := SailWalk.unique hwalk hexec'
    have hf_eq : f' = f := by cases f; cases f'; cases hm_eq; cases hcpu_eq; rfl
    subst hf_eq
    rw [hproj', hproj]
    refine ⟨⟨?_, fun p hp => Or.inl (hw p hp), fun p hp => Or.inl (hr p hp),
      fun p hnw _ _ => hunch p hnw,
      (fun _ p hs => by cases hs), fun _ => rfl,
      (fun c hc => by cases hc), by dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]; exact Nat.le_refl _,
      by simp [stepBound], rfl⟩, hret⟩
    dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]
    rw [result_overflow hge]; rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨⟨hfix₁, hadm₁⟩, hfmatch₁⟩ ⟨⟨hfix₂, hadm₂⟩, hfmatch₂⟩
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
  have hw₁' : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ := by
    rcases hfmatch₁ with ⟨v, _, _, _, _, _, _, _, _, _, hex⟩; rw [hex] at hw₁; exact hw₁
  have hw₂' : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ := by
    rcases hfmatch₂ with ⟨v, _, _, _, _, _, _, _, _, _, hex⟩; rw [hex] at hw₂; exact hw₂
  have hreq_eq : u64At m₁ (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) =
      u64At m₂ (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) := by
    have hfit : Fits (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) 8 := by
      have := hent₁.2.2.1; unfold Fits CONFIG_SIZE at this; unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB; omega
    have hbyte : ∀ j < 8, m₁ (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j)) =
        m₂ (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j)) := by
      intro j hj
      apply hpub
      · change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
        dsimp only [Within, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
        unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
      · exact id
    simp only [u64At, readLE, byteAt]
    have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
    have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
    have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 from rfl, h1]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 2 from rfl, h2]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 2 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 3 from rfl, h3]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 3 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 4 from rfl, h4]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 4 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 5 from rfl, h5]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 5 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 6 from rfl, h6]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 6 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 7 from rfl, h7]
  have hlim_eq : u64At m₁ (a.config + limitOffset a.fork) =
      u64At m₂ (a.config + limitOffset a.fork) := by
    have hfit : Fits (a.config + limitOffset a.fork) 8 := by
      have := hent₁.2.2.1; unfold Fits CONFIG_SIZE at this
      unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK
      rcases hent₁.1 with h | h <;> simp [h] <;> omega
    have hbyte : ∀ j < 8, m₁ (addr (a.config + limitOffset a.fork + j)) =
        m₂ (addr (a.config + limitOffset a.fork + j)) := by
      intro j hj
      apply hpub
      · change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
        dsimp only [Within, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
        unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
        rcases hent₁.1 with h | h <;> simp [h] <;> omega
      · exact id
    simp only [u64At, readLE, byteAt]
    have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
    have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
    have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, show a.config + limitOffset a.fork + 1 = a.config + limitOffset a.fork + 1 from rfl, h1]
    rw [show a.config + limitOffset a.fork + 1 + 1 = a.config + limitOffset a.fork + 2 from rfl, h2]
    rw [show a.config + limitOffset a.fork + 2 + 1 = a.config + limitOffset a.fork + 3 from rfl, h3]
    rw [show a.config + limitOffset a.fork + 3 + 1 = a.config + limitOffset a.fork + 4 from rfl, h4]
    rw [show a.config + limitOffset a.fork + 4 + 1 = a.config + limitOffset a.fork + 5 from rfl, h5]
    rw [show a.config + limitOffset a.fork + 5 + 1 = a.config + limitOffset a.fork + 6 from rfl, h6]
    rw [show a.config + limitOffset a.fork + 6 + 1 = a.config + limitOffset a.fork + 7 from rfl, h7]
  have hprod_eq : prodNat m₁ a = prodNat m₂ a := by
    unfold prodNat maxRequestBlocksDeneb maxBlobsPerBlock
    rw [hreq_eq, hlim_eq]
  by_cases hlt : prodNat m₁ a < 2 ^ 64
  · have hlt₂ : prodNat m₂ a < 2 ^ 64 := hprod_eq ▸ hlt
    obtain ⟨f₁', evs₁', hdw₁', hproj₁, _, _, _, _, _, _, hr₁_eq, hw₁_eq⟩ :=
      eval_fn e₁ m₁ a true hlt hent₁ hfix₁ hadm₁ hfmatch₁
    obtain ⟨f₂', evs₂', hdw₂', hproj₂, _, _, _, _, _, _, hr₂_eq, hw₂_eq⟩ :=
      eval_fn e₂ m₂ a true hlt₂ hent₂ hfix₂ hadm₂ hfmatch₂
    obtain ⟨_, hcpu₁, rfl⟩ := SailWalk.unique hw₁' hdw₁'
    obtain ⟨_, hcpu₂, rfl⟩ := SailWalk.unique hw₂' hdw₂'
    have hf₁_eq : f₁ = f₁' := by cases f₁; cases f₁'; cases hcpu₁; congr <;> exact (SailWalk.unique hw₁' hdw₁').1
    rw [hr₁, hr₂]
    have hc₁ : f₁.cpu = f₁'.cpu := hcpu₁
    have hc₂ : f₂.cpu = f₂'.cpu := hcpu₂
    rw [hc₁, hc₂, hproj₁, hproj₂]
    simp only [hr₁_eq, hr₂_eq, hw₁_eq, hw₂_eq, hfilt_eq, and_self]
  · have hge₁ : 2 ^ 64 ≤ prodNat m₁ a := by omega
    have hge₂ : 2 ^ 64 ≤ prodNat m₂ a := hprod_eq ▸ hge₁
    obtain ⟨f₁', evs₁', hdw₁', hproj₁, _, _, _, _, _, _, hr₁_eq, hw₁_eq⟩ :=
      eval_fn e₁ m₁ a false hge₁ hent₁ hfix₁ hadm₁ hfmatch₁
    obtain ⟨f₂', evs₂', hdw₂', hproj₂, _, _, _, _, _, _, hr₂_eq, hw₂_eq⟩ :=
      eval_fn e₂ m₂ a false hge₂ hent₂ hfix₂ hadm₂ hfmatch₂
    obtain ⟨_, hcpu₁, rfl⟩ := SailWalk.unique hw₁' hdw₁'
    obtain ⟨_, hcpu₂, rfl⟩ := SailWalk.unique hw₂' hdw₂'
    rw [hr₁, hr₂, hcpu₁, hcpu₂, hproj₁, hproj₂]
    simp only [hr₁_eq, hr₂_eq, hw₁_eq, hw₂_eq, hfilt_eq, and_self]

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

private def nvArgs : Args := ⟨.deneb, 0x80020000, 0x80030000⟩
private def nvBase : Addr := 0x80001000#64
private def nvRa : Addr := 0x80010000#64
private def nvSp : Addr := 0x80040000#64

private def nvCanRead : Addr → Nat → Bool := fun p n =>
  if n == 1 then
    decide ((0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28) ∨
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + CONFIG_SIZE) ∨
      (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8))
  else false

private def nvCanWrite : Addr → Nat → Bool := fun p n =>
  if n == 1 then decide (0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8)
  else false

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28 then linkedByte false (p.toNat - 0x80001000)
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
  (List.range 28).map (0x80001000 + ·) ++
  (List.range CONFIG_SIZE).map (0x80020000 + ·) ++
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
      refine ⟨pairwise_range_map 0x80001000 28, pairwise_range_map 0x80020000 CONFIG_SIZE, fun x hx y hy => ?_⟩
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
      simp; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hx hy
      rcases hy with ⟨j, hj, rfl⟩
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · simp; omega
      · simp; unfold CONFIG_SIZE at hi; omega
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28) ∨
        (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + CONFIG_SIZE) ∨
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
      textBytes := forkTextBytes false
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 28 ∧ nvBase.toNat % 4 = 0 ∧
        (∀ i < forkTextBytes false, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte false i) ∧
        (false = true → nvCanRead (nvBase + 26#64) 1 = true ∧ nvCanRead (nvBase + 27#64) 1 = true)
      imageRead := ∀ p, Within nvBase.toNat (forkTextBytes false) p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : RAMWindow nvBase 28 ∧ nvBase.toNat % 4 = 0 ∧
      (∀ i < forkTextBytes false, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte false i) ∧
      (false = true → nvCanRead (nvBase + 26#64) 1 = true ∧ nvCanRead (nvBase + 27#64) 1 = true) := by
    refine ⟨by decide, by decide, fun i hi => ?_, fun h => by cases h⟩
    have hi28 : i < 28 := by simpa [forkTextBytes] using hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80001000 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 28 := by omega
    simp [nvCpu, nvMem, hnat, hc]
  have hv : ⟨none, .mainnet, some .deneb, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .deneb, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => by
      have ha' : (0x80001000 ≤ a.toNat ∧ a.toNat < 0x80001000 + 28) ∨
          (0x80020000 ≤ a.toNat ∧ a.toNat < 0x80020000 + CONFIG_SIZE) ∨
          (0x80030000 ≤ a.toNat ∧ a.toNat < 0x80030000 + 8) := by
        simpa [e, nvCanRead] using ha
      rcases ha' with h | h | h
      · exact ⟨by omega, by omega⟩
      · unfold CONFIG_SIZE at h; exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩, rfl⟩
  refine ⟨e, nvMem, nvArgs, ⟨Or.inl rfl, by decide, by unfold Fits CONFIG_SIZE nvArgs; decide,
    by decide, by unfold Fits nvArgs; decide, by unfold Apart CONFIG_SIZE nvArgs; decide⟩,
    ⟨⟨⟨_, hv, him⟩, ?_⟩, ⟨_, hv, rfl, him⟩⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase, forkTextBytes, Bool.false_eq_true, ↓reduceIte] at hp
        have : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28 := by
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
        change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 at hp
        change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 28 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, nvCpu] at hp; omega
      readPerm := fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + CONFIG_SIZE at hp
        dsimp only [e, nvCanRead]
        simp [hp.1, hp.2]
      writePerm := fun p hp => by
        change 0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + 8 at hp
        dsimp only [e, nvCanRead, nvCanWrite]
        simp [hp.1, hp.2] }

end Lantern.RISCV64.lantern_compute_max_request_blob_sidecars
