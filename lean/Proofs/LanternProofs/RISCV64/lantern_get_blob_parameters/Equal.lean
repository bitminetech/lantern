import LanternProofs.RISCV64.SeenAddBits.Retire
import LanternReference.GetBlobParameters
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_blob_parametersImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_get_blob_parameters` on RISC-V (`RV64GC`, LP64D)
against `Lantern.Reference.GetBlobParameters.spec` over the pinned `LeanRV64D` Sail model
(`stepScalar`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_blob_parameters

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_blob_parameters
open Lantern.Reference
open Lantern.Reference.GetBlobParameters
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetBlobParameters.spec
abbrev argsList := Lantern.Reference.GetBlobParameters.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 202

/-! ### Linked Image & Decoded Instructions -/

private theorem bytes0_size : bytes0.size = 64 := by decide

/-- Linked byte at offset `i`, resolving the 2 local relocations:
    - `+0x0a` `R_RISCV_RVC_JUMP` -> `.local+0x2c`: `0xc301` → `0xc30d` (`c.beqz a4, +34`)
    - `+0x18` `R_RISCV_BRANCH` -> `.local+0x0a`: `0x0056e063` → `0xfe56e9e3` (`bltu a3, t0, -14`) -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if i = 0x0a then 0x0d
    else if i = 0x18 then 0xe3
    else if i = 0x19 then 0xe9
    else if i = 0x1b then 0xfe
    else raw
  BitVec.ofNat 8 patched.toNat

private def halfAt (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def wordAt (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

-- Decoded RV64GC instructions (`bytes0` linked):
private abbrev i00 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3))
private abbrev i02 : instruction := .Make_instruction_L (.LOAD (0x190#12, .Regidx 11#5, .Regidx 14#5, false, 8))
private abbrev i06 : instruction := .Make_instruction_I (.ITYPE (0x198#12, .Regidx 11#5, .Regidx 15#5, .ADDI))
private abbrev i0a : instruction := .Make_instruction_C (.C_BEQZ (17#8, .Cregidx 6#3))
private abbrev i0c : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 14#5))
private abbrev i0e : instruction := .Make_instruction_S (.SHIFTIOP (4#6, .Regidx 14#5, .Regidx 16#5, .SLLI))
private abbrev i12 : instruction := .Make_instruction_C (.C_ADD (.Regidx 16#5, .Regidx 15#5))
private abbrev i14 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 16#5, .Regidx 5#5, false, 8))
private abbrev i18 : instruction := .Make_instruction_B (.BTYPE (0x1ff2#13, .Regidx 5#5, .Regidx 13#5, .BLTU))
private abbrev i1c : instruction := .Make_instruction_L (.LOAD (8#12, .Regidx 16#5, .Regidx 6#5, false, 8))
private abbrev i20 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8))
private abbrev i24 : instruction := .Make_instruction_S (.STORE (8#12, .Regidx 6#5, .Regidx 12#5, 8))
private abbrev i28 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev i2a : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private abbrev i2c : instruction := .Make_instruction_L (.LOAD (0x50#12, .Regidx 11#5, .Regidx 5#5, false, 8))
private abbrev i30 : instruction := .Make_instruction_L (.LOAD (0xd0#12, .Regidx 11#5, .Regidx 6#5, false, 8))

private theorem lh_00 : halfAt 0x00 = 0x6114#16 := by decide
private theorem lw_02 : wordAt 0x02 = 0x1905b703#32 := by decide
private theorem nrvc_02 : isRVC (halfAt 0x02) = false := by decide
private theorem lw_06 : wordAt 0x06 = 0x19858793#32 := by decide
private theorem nrvc_06 : isRVC (halfAt 0x06) = false := by decide
private theorem lh_0a : halfAt 0x0a = 0xc30d#16 := by decide
private theorem lh_0c : halfAt 0x0c = 0x177d#16 := by decide
private theorem lw_0e : wordAt 0x0e = 0x00471813#32 := by decide
private theorem nrvc_0e : isRVC (halfAt 0x0e) = false := by decide
private theorem lh_12 : halfAt 0x12 = 0x983e#16 := by decide
private theorem lw_14 : wordAt 0x14 = 0x00083283#32 := by decide
private theorem nrvc_14 : isRVC (halfAt 0x14) = false := by decide
private theorem lw_18 : wordAt 0x18 = 0xfe56e9e3#32 := by decide
private theorem nrvc_18 : isRVC (halfAt 0x18) = false := by decide
private theorem lw_1c : wordAt 0x1c = 0x00883303#32 := by decide
private theorem nrvc_1c : isRVC (halfAt 0x1c) = false := by decide
private theorem lw_20 : wordAt 0x20 = 0x00563023#32 := by decide
private theorem nrvc_20 : isRVC (halfAt 0x20) = false := by decide
private theorem lw_24 : wordAt 0x24 = 0x00663423#32 := by decide
private theorem nrvc_24 : isRVC (halfAt 0x24) = false := by decide
private theorem lh_28 : halfAt 0x28 = 0x4501#16 := by decide
private theorem lh_2a : halfAt 0x2a = 0x8082#16 := by decide
private theorem lw_2c : wordAt 0x2c = 0x0505b283#32 := by decide
private theorem nrvc_2c : isRVC (halfAt 0x2c) = false := by decide
private theorem lw_30 : wordAt 0x30 = 0x0d05b303#32 := by decide
private theorem nrvc_30 : isRVC (halfAt 0x30) = false := by decide
private theorem lw_34 : wordAt 0x34 = 0x00563023#32 := by decide
private theorem nrvc_34 : isRVC (halfAt 0x34) = false := by decide
private theorem lw_38 : wordAt 0x38 = 0x00663423#32 := by decide
private theorem nrvc_38 : isRVC (halfAt 0x38) = false := by decide
private theorem lh_3c : halfAt 0x3c = 0x4501#16 := by decide
private theorem lh_3e : halfAt 0x3e = 0x8082#16 := by decide

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6114#16).run m = .ok i00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x1905b703#32).run m = .ok i02 m := by
  unfold ext_decode encdec_backwards i02
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x19858793#32).run m = .ok i06 m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc30d#16).run m = .ok i0a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0a
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_0c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x177d#16).run m = .ok i0c m := by
  unfold ext_decode_compressed encdec_compressed_backwards i0c
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00471813#32).run m = .ok i0e m := by
  unfold ext_decode encdec_backwards i0e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x983e#16).run m = .ok i12 m := by
  unfold ext_decode_compressed i12
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_14 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00083283#32).run m = .ok i14 m := by
  unfold ext_decode encdec_backwards i14
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_18 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfe56e9e3#32).run m = .ok i18 m := by
  unfold ext_decode encdec_backwards i18
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00883303#32).run m = .ok i1c m := by
  unfold ext_decode encdec_backwards i1c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00563023#32).run m = .ok i20 m := by
  unfold ext_decode encdec_backwards i20
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00663423#32).run m = .ok i24 m := by
  unfold ext_decode encdec_backwards i24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_28 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i28 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i28
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_2a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i2a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i2a
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_2c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0505b283#32).run m = .ok i2c m := by
  unfold ext_decode encdec_backwards i2c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_30 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0d05b303#32).run m = .ok i30 m := by
  unfold ext_decode encdec_backwards i30
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

/-! ### Contract Machine Setup -/

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Placed (base : Addr) (s : CPU) : Prop :=
  RAMWindow base 64 ∧ base.toNat % 4 = 0 ∧
  ∀ i < 64, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, _)) =>
      [{ write := false, address := s.reg 10#5, bytes := 8 }]
  | .Make_instruction_L (.LOAD (0x190#12, .Regidx 11#5, _, false, 8)) =>
      [{ write := false, address := s.reg 11#5 + 0x190#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 16#5, _, false, 8)) =>
      [{ write := false, address := s.reg 16#5, bytes := 8 }]
  | .Make_instruction_L (.LOAD (8#12, .Regidx 16#5, _, false, 8)) =>
      [{ write := false, address := s.reg 16#5 + 8#64, bytes := 8 }]
  | .Make_instruction_S (.STORE (0#12, _, .Regidx 12#5, 8)) =>
      [{ write := true, address := s.reg 12#5, bytes := 8 }]
  | .Make_instruction_S (.STORE (8#12, _, .Regidx 12#5, 8)) =>
      [{ write := true, address := s.reg 12#5 + 8#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (0x50#12, .Regidx 11#5, _, false, 8)) =>
      [{ write := false, address := s.reg 11#5 + 0x50#64, bytes := 8 }]
  | .Make_instruction_L (.LOAD (0xd0#12, .Regidx 11#5, _, false, 8)) =>
      [{ write := false, address := s.reg 11#5 + 0xd0#64, bytes := 8 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_L (.LOAD (0x190#12, .Regidx 11#5, .Regidx 14#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 14#5 (read64Mem s.mem (s.reg 11#5 + 0x190#64))
  | .Make_instruction_I (.ITYPE (0x198#12, .Regidx 11#5, .Regidx 15#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 15#5 (s.reg 11#5 + 0x198#64)
  | .Make_instruction_C (.C_BEQZ (17#8, .Cregidx 6#3)) =>
      { s with pc := if s.reg 14#5 = 0#64 then s.pc + 34#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xffffffffffffffff#64)
  | .Make_instruction_S (.SHIFTIOP (4#6, .Regidx 14#5, .Regidx 16#5, .SLLI)) =>
      cpuPut (cpuAdvance s 4) 16#5 (s.reg 14#5 <<< 4)
  | .Make_instruction_C (.C_ADD (.Regidx 16#5, .Regidx 15#5)) =>
      cpuPut (cpuAdvance s 2) 16#5 (s.reg 16#5 + s.reg 15#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 16#5, .Regidx 5#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 16#5))
  | .Make_instruction_B (.BTYPE (0x1ff2#13, .Regidx 5#5, .Regidx 13#5, .BLTU)) =>
      { s with pc := if (s.reg 13#5).toNat < (s.reg 5#5).toNat then s.pc + 0xfffffffffffffff2#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_L (.LOAD (8#12, .Regidx 16#5, .Regidx 6#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 16#5 + 8#64))
  | .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5) (s.reg 5#5) }
  | .Make_instruction_S (.STORE (8#12, .Regidx 6#5, .Regidx 12#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + 8#64) (s.reg 6#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | .Make_instruction_L (.LOAD (0x50#12, .Regidx 11#5, .Regidx 5#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 5#5 (read64Mem s.mem (s.reg 11#5 + 0x50#64))
  | .Make_instruction_L (.LOAD (0xd0#12, .Regidx 11#5, .Regidx 6#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 6#5 (read64Mem s.mem (s.reg 11#5 + 0xd0#64))
  | _ => s

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) : Prop :=
  e.textBytes = 64 ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Placed e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat 64 p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ### Generic Execution & Memory Helpers -/

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr}
    (hWin : RAMWindow base 64)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (off k : Nat) (hk : off + k ≤ 64) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAdd]
  apply hImgRead
  unfold Within
  have hNoWrap := hWin.noWrap
  have h1 : off + j < 2 ^ 64 := by omega
  have h2 : base.toNat + (off + j) < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

private theorem pc_align4_iff (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 64) (off : Nat) (hoff : off < 64) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = decide (off % 4 = 0) := by
  have hNoWrap := hWin.noWrap
  have hPcNat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat]
  have ht : (Int.ofNat (base.toNat + off)).tmod (↑(4 : Nat) : Int) = Int.ofNat ((base.toNat + off) % 4) := rfl
  rw [ht]
  have hpc_mod : (base.toNat + off) % 4 = off % 4 := by omega
  rw [hpc_mod]
  by_cases h : off % 4 = 0
  · simp [h]
  · simp [h]; omega

private theorem pc_mod2_at (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 64) (off : Nat) (hoff : off < 64) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hNoWrap := hWin.noWrap
  have h1 : off < 2 ^ 64 := by omega
  have h2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

private theorem halfAt_eq_readValue {s : CPU} {base : Addr}
    (hMem : ∀ i < 64, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ 64) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 = halfAt off := by
  rw [readValue_code_2 s base 64 linkedByte off hoff hMem]
  rfl

private theorem wordAt_eq_readValue {s : CPU} {base : Addr}
    (hMem : ∀ i < 64, s.mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ 64) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 = wordAt off := by
  rw [readValue_code_4 s base 64 linkedByte off hoff hMem]
  rfl

private theorem placed_write64 {base : Addr} {s : CPU} {a : Addr} {v : BitVec 64}
    (hplaced : Placed base s) (hno : ∀ j < 8, ¬Within base.toNat 64 (a + BitVec.ofNat 64 j)) :
    Placed base { s with mem := store64Mem s.mem a v } := by
  refine ⟨hplaced.1, hplaced.2.1, fun i hi => ?_⟩
  have hin : Within base.toNat 64 (base + BitVec.ofNat 64 i) := by
    unfold Within
    have hnw := hplaced.1.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hne : ∀ j < 8, base + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hno j hj
    rw [← heq]
    exact hin
  have hm := hplaced.2.2 i hi
  simp only [store64Mem]
  rw [ite_eq_right (hne 7 (by omega)), ite_eq_right (hne 6 (by omega)), ite_eq_right (hne 5 (by omega)),
    ite_eq_right (hne 4 (by omega)), ite_eq_right (hne 3 (by omega)), ite_eq_right (hne 2 (by omega)),
    ite_eq_right (hne 1 (by omega)), ite_eq_right (by simpa using hne 0 (by omega))]
  exact hm

private theorem u64At_store64Mem_disjoint (m : Lantern.Reference.Memory) (a0 a1 : Nat)
    (v0 v1 : BitVec 64) (hdisj : a0 + 8 ≤ a1) (hf0 : Fits a0 8) (hf1 : Fits a1 8) :
    u64At (store64Mem (store64Mem m (addr a0) v0) (addr a1) v1) a0 = v0.toNat := by
  have h0 := u64At_store64Mem m a0 v0 hf0
  have hout : ∀ j < 8, byteAt (store64Mem (store64Mem m (addr a0) v0) (addr a1) v1) (a0 + j) =
      byteAt (store64Mem m (addr a0) v0) (a0 + j) := fun j hj => by
    unfold byteAt
    rw [store64Mem_outside _ a1 v1 hf1 _ (by
      unfold Within
      simp only [Lantern.Reference.addr]
      unfold Fits at *
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)]
  have hrec : ∀ w off, off + w ≤ 8 →
      readLE (store64Mem (store64Mem m (addr a0) v0) (addr a1) v1) (a0 + off) w =
      readLE (store64Mem m (addr a0) v0) (a0 + off) w := by
    intro w; induction w with
    | zero => intro _ _; rfl
    | succ w ihw =>
      intro off hoffw
      simp only [readLE]
      have h1 := hout off (by omega)
      have h2 := ihw (off + 1) (by omega)
      rw [Nat.add_assoc, h1, h2]
  unfold u64At at h0 ⊢
  exact (hrec 8 0 (by omega)).trans h0

private theorem holdsU64_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hf : Fits a 8) :
    HoldsU64 (store64Mem m (addr a) v) a v.toNat :=
  ⟨v.isLt, u64At_store64Mem m a v hf⟩

private theorem holdsU64_store64Mem_disjoint (m : Lantern.Reference.Memory) (a0 a1 : Nat)
    (v0 v1 : BitVec 64) (hdisj : a0 + 8 ≤ a1) (hf0 : Fits a0 8) (hf1 : Fits a1 8) :
    HoldsU64 (store64Mem (store64Mem m (addr a0) v0) (addr a1) v1) a0 v0.toNat :=
  ⟨v0.isLt, u64At_store64Mem_disjoint m a0 a1 v0 v1 hdisj hf0 hf1⟩

private theorem mem_eq_of_writable_disjoint {m : Lantern.Reference.Memory} {a0 a1 : Nat}
    {v0 v1 : BitVec 64} (hf0 : Fits a0 8) (hf1 : Fits a1 8)
    {p : Address} (hp0 : ¬Within a0 8 p) (hp1 : ¬Within a1 8 p) :
    store64Mem (store64Mem m (addr a0) v0) (addr a1) v1 p = m p := by
  rw [store64Mem_outside _ a1 v1 hf1 p hp1, store64Mem_outside _ a0 v0 hf0 p hp0]

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (v : Addr) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

private theorem cpuAdvance_reg (s : CPU) (k : Nat) (r : Reg) :
    (cpuAdvance s k).reg r = s.reg r := rfl

private theorem cpuPut_reg_self (s : CPU) (d : Reg) (v : Addr) (hne : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [hne]

private theorem lp64dPreserved_ne (r : Nat) (hr : r ∈ lp64dPreservedRegs) (d : Reg)
    (hd : d = 5#5 ∨ d = 6#5 ∨ d = 10#5 ∨ d = 13#5 ∨ d = 14#5 ∨ d = 15#5 ∨ d = 16#5) :
    BitVec.ofNat 5 r ≠ d := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Per-Instruction Step Lemmas -/

private theorem retireStore {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s 4).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl


  · have hw : SystemRegistersAgree next written := fun r _ => by rw [hregs]
    exact ((SystemRegistersAgree.setNextPC m pc).trans hw).trans (SystemRegistersAgree.setPC _ _)

private def StableStep (m : SailMachine) (i : instruction) (v : SailMachine) : Prop :=
  stepScalar.run m = .ok (some i) v ∧ SystemRegistersAgree m v

private def StableWalk (cr : Addr → Nat → Bool) (u : SailMachine) (s : CPU)
    (v : SailMachine) (f : CPU) (es : List Event) :=
  SailWalk cr u s v f es ∧ SystemRegistersAgree u v

private theorem StableWalk.step {cr : Addr → Nat → Bool} {m m1 m' : SailMachine}
    {s s1 s' : CPU} {i : instruction} {evs : List Event}
    (ret : instRet i = false) (run : StableStep m i m1)
    (eq : s1 = cpuStep s i) (ag : StateAgrees cr m1 s1) (rest : StableWalk cr m1 s1 m' s' evs) :
    StableWalk cr m s m' s' (⟨s.pc,s.reg 2#5,dataAccessesAt s i,none⟩ :: evs) :=
  ⟨GenericSailWalk.step ret run.1 eq ag rest.1,run.2.trans rest.2⟩

private theorem StableWalk.last {cr : Addr → Nat → Bool} {m m' : SailMachine}
    {s s' : CPU} {i : instruction}
    (ret : instRet i = true) (run : StableStep m i m')
    (eq : s' = cpuStep s i) (ag : StateAgrees cr m' s') :
    StableWalk cr m s m' s' [⟨s.pc,s.reg 2#5,dataAccessesAt s i,none⟩] :=
  ⟨GenericSailWalk.last ret run.1 eq ag,run.2⟩

private theorem step_00 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x00)
    (hwinE : RAMWindow (s.reg 10#5) 8)
    (halE : (s.reg 10#5).toNat % 8 = 0)
    (hmapE : canReadSpan canRead (s.reg 10#5) 8 = true) :
    let s1 := cpuStep s i00
    ∃ m1, StableStep m i00 m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, false, 8))
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x00 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x6114#16 := by rw [hpc, halfAt_eq_readValue hMem 0x00 (by decide), lh_00]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i00).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i00, exp]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 10#5))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hram1 := hagree.ram.of_mem_eq (after := next) rfl
    have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    simpa [exp, h0, BitVec.add_zero] using
      execute_LOAD8_RAM next s 10#5 13#5 0#12 hb1 hr1 hram1
        (by simpa [h0, BitVec.add_zero] using hwinE)
        (by simpa [h0, BitVec.add_zero] using halE)
        (by simpa [h0, BitVec.add_zero] using hmapE)
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retireGprExpanded hagree hboard 2 i00 exp 13#5 (read64Mem s.mem (s.reg 10#5)) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0x00) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 0x00) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x00 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x00 4 (by decide))
    0x6114#16 hread2 (by decide) i00 (dec_00 m hboard) hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_load8_base {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 64) (heven : off % 2 = 0)
    (imm : BitVec 12) (rs1 rd : Reg)
    (inst : instruction) (hinst : inst = .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)))
    (w : BitVec 32) (hw : wordAt off = w) (hnrvc : isRVC (halfAt off) = false)
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0)
    (hmap : canReadSpan canRead (s.reg rs1 + imm.signExtend 64) 8 = true) :
    let s1 := cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
    ∃ m1, StableStep m inst m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  subst hinst
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hread4 : readValue s.mem s.pc 4 = w := by rw [hpc, wordAt_eq_readValue hMem off hoff, hw]
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_eq_readValue hMem off (by omega), hnrvc]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)))).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hram1 := hagree.ram.of_mem_eq (after := next) rfl
    exact execute_LOAD8_RAM next s rs1 rd imm hb1 hr1 hram1 hwin hal hmap
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retireGpr hagree hboard 4 _ rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead off 4 hoff)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact codeSpan_ok hWin hImgRead (off + 2) 2 (by omega))
    w hread4 hnrvc' _ hdec hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_06 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x06) :
    let s1 := cpuStep s i06
    ∃ m1, StableStep m i06 m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x06 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x19858793#32 := by rw [hpc, wordAt_eq_readValue hMem 0x06 (by decide), lw_06]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, halfAt_eq_readValue hMem 0x06 (by decide), nrvc_06]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i06).run next = .ok (.Retire_Success ()) (writeGpr next 15#5 (s.reg 11#5 + 0x198#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hse : (0x198#12 : BitVec 12).signExtend 64 = 0x198#64 := rfl
    simpa [i06, hse] using exec_ITYPE next s hr1 0x198#12 11#5 15#5 .ADDI
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retireGpr hagree hboard 4 i06 15#5 (s.reg 11#5 + 0x198#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0x06) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x06 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x06 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact codeSpan_ok hWin hImgRead 0x08 2 (by decide))
    0x19858793#32 hread4 hnrvc i06 (dec_06 m hboard) hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_0a {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0a) :
    let s1 := cpuStep s i0a
    ∃ m1, StableStep m i0a m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_B (.BTYPE (34#13, zreg, .Regidx 14#5, .BEQ))
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x0a (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xc30d#16 := by rw [hpc, halfAt_eq_readValue hMem 0x0a (by decide), lh_0a]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i0a).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i0a, exp]
    simp [creg2reg_idx, sign_extend, Sail.BitVec.signExtend]
    rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ())
      (if decide (s.reg 14#5 = 0#64) then setNextPC next (s.pc + 34#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BEQ next s hr1 hb1 14#5 0#5 34#13 (by decide) hpc2
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have h34 : (34#13 : BitVec 13).signExtend 64 = 34#64 := by decide
    have hz : zreg = .Regidx 0#5 := rfl
    simp only [exp, hz]; rw [h34] at he
    have heq_cond : (s.reg 14#5 = s.reg 0#5) ↔ (s.reg 14#5 = 0#64) := by rw [h0]
    by_cases hc : s.reg 14#5 = 0#64
    · simp only [hc, decide_true, ↓reduceIte]; simpa [heq_cond.mpr hc] using he
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      simpa [mt heq_cond.mp hc] using he
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retire_branch_expanded_system m s hagree hboard 2 i0a exp (decide (s.reg 14#5 = 0#64)) (s.pc + 34#64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0x0a) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 0x0a) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x0a 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x0a 4 (by decide))
    0xc30d#16 hread2 (by decide) i0a (dec_0a m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 14#5 = 0#64) = true then s.pc + 34#64 else (cpuAdvance s 2).pc } = cpuStep s i0a := by
    simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_0c {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0c) :
    let s1 := cpuStep s i0c
    ∃ m1, StableStep m i0c m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_I (.ITYPE (0xfff#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x0c (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x177d#16 := by rw [hpc, halfAt_eq_readValue hMem 0x0c (by decide), lh_0c]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i0c).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i0c, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + 0xffffffffffffffff#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hse : (0xfff#12 : BitVec 12).signExtend 64 = 0xffffffffffffffff#64 := by decide
    simpa [exp, hse] using exec_ITYPE next s hr1 0xfff#12 14#5 14#5 .ADDI
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retireGprExpanded hagree hboard 2 i0c exp 14#5 (s.reg 14#5 + 0xffffffffffffffff#64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0x0c) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 0x0c) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x0c 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x0c 4 (by decide))
    0x177d#16 hread2 (by decide) i0c (dec_0c m hboard) hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_0e {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x0e) :
    let s1 := cpuStep s i0e
    ∃ m1, StableStep m i0e m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x0e (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00471813#32 := by rw [hpc, wordAt_eq_readValue hMem 0x0e (by decide), lw_0e]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, halfAt_eq_readValue hMem 0x0e (by decide), nrvc_0e]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i0e).run next = .ok (.Retire_Success ()) (writeGpr next 16#5 (s.reg 14#5 <<< 4)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    simpa [i0e] using exec_SHIFTIOP next s hr1 4#6 14#5 16#5 .SLLI
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retireGpr hagree hboard 4 i0e 16#5 (s.reg 14#5 <<< 4) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0x0e) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x0e 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x0e 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact codeSpan_ok hWin hImgRead 0x10 2 (by decide))
    0x00471813#32 hread4 hnrvc i0e (dec_0e m hboard) hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_12 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x12) :
    let s1 := cpuStep s i12
    ∃ m1, StableStep m i12 m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 15#5, .Regidx 16#5, .Regidx 16#5, .ADD))
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x12 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x983e#16 := by rw [hpc, halfAt_eq_readValue hMem 0x12 (by decide), lh_12]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i12).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 16#5 (s.reg 16#5 + s.reg 15#5)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    simpa [exp] using exec_RTYPE next s hr1 15#5 16#5 16#5 .ADD
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retireGprExpanded hagree hboard 2 i12 exp 16#5 (s.reg 16#5 + s.reg 15#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0x12) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 0x12) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x12 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x12 4 (by decide))
    0x983e#16 hread2 (by decide) i12 (dec_12 m hboard) hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_18 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0x18) :
    let s1 := cpuStep s i18
    ∃ m1, StableStep m i18 m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin 0x18 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0xfe56e9e3#32 := by rw [hpc, wordAt_eq_readValue hMem 0x18 (by decide), lw_18]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by rw [hpc, halfAt_eq_readValue hMem 0x18 (by decide), nrvc_18]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i18).run next = .ok (.Retire_Success ())
      (if decide ((s.reg 13#5).toNat < (s.reg 5#5).toNat) then setNextPC next (s.pc + 0xfffffffffffffff2#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have hse : (0x1ff2#13 : BitVec 13).signExtend 64 = 0xfffffffffffffff2#64 := by decide
    have heven : Sail.BitVec.access (s.pc + (0x1ff2#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
      rw [hse]
      have h1 : (0xfffffffffffffff2#64 : Addr).toNat = 0xfffffffffffffff2 := by decide
      have hlsb : (s.pc + 0xfffffffffffffff2#64).toNat % 2 = 0 := by
        rw [BitVec.toNat_add, h1, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, hpc2]
      have hb0 : (s.pc + 0xfffffffffffffff2#64)[0] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hlsb]
        decide
      exact congrArg BitVec.ofBool hb0
    have he := exec_BLTU next s hr1 hb1.bare 0x1ff2#13 5#5 13#5 heven
    rw [hse] at he
    by_cases hc : (s.reg 13#5).toNat < (s.reg 5#5).toNat
    · simp only [hc, decide_true, ↓reduceIte]; simpa [i18, hc] using he
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [i18, hc] using he
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retire_branch_system m s hagree hboard 4 i18 (decide ((s.reg 13#5).toNat < (s.reg 5#5).toNat)) (s.pc + 0xfffffffffffffff2#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0x18) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x18 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead 0x18 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact codeSpan_ok hWin hImgRead 0x1a 2 (by decide))
    0xfe56e9e3#32 hread4 hnrvc i18 (dec_18 m hboard) hret
  have hcpu : { s with pc := if decide ((s.reg 13#5).toNat < (s.reg 5#5).toNat) = true then s.pc + 0xfffffffffffffff2#64 else (cpuAdvance s 4).pc } = cpuStep s i18 := by
    simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_store8_base {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 64) (heven : off % 2 = 0)
    (imm : BitVec 12) (src : Reg)
    (inst : instruction) (hinst : inst = .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx 12#5, 8)))
    (w : BitVec 32) (hw : wordAt off = w) (hnrvc : isRVC (halfAt off) = false)
    (hdec : (ext_decode w).run m = .ok inst m)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 12#5 + imm.signExtend 64) 8)
    (hal : (s.reg 12#5 + imm.signExtend 64).toNat % 8 = 0) :
    let a := s.reg 12#5 + imm.signExtend 64
    let s1 := { cpuAdvance s 4 with mem := store64Mem s.mem a (s.reg src) }
    ∃ m1, StableStep m inst m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  subst hinst
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) heven
  have hread4 : readValue s.mem s.pc 4 = w := by rw [hpc, wordAt_eq_readValue hMem off hoff, hw]
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_eq_readValue hMem off (by omega), hnrvc]
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ := retireStore m s hagree hboard src 12#5 imm hwin hal
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead off 4 hoff)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead off 2 (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact codeSpan_ok hWin hImgRead (off + 2) 2 (by omega))
    w hread4 hnrvc' _ hdec hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_ret0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off = 0x28 ∨ off = 0x3c)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let s1 := cpuStep s i28
    ∃ m1, StableStep m i28 m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc, halfAt_eq_readValue hMem off (by rcases hoff with rfl | rfl <;> decide)]
    rcases hoff with rfl | rfl <;> first | exact lh_28 | exact lh_3c
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i28).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i28, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    simpa [exp, hz, h0] using exec_ITYPE next s hr1 0#12 0#5 10#5 .ADDI
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retireGprExpanded hagree hboard 2 i28 exp 10#5 0#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by rcases hoff with rfl | rfl <;> decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) (by rcases hoff with rfl | rfl <;> decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead off 2 (by rcases hoff with rfl | rfl <;> decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead off 4 (by rcases hoff with rfl | rfl <;> decide))
    0x4501#16 hread2 (by decide) i28 (dec_28 m hboard) hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

private theorem step_ret {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hoff : off = 0x2a ∨ off = 0x3e)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed base s)
    (hImgRead : ∀ p, Within base.toNat 64 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    let s1 := cpuStep s i2a
    ∃ m1, StableStep m i2a m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1; have hBase4 := hplaced.2.1; have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, halfAt_eq_readValue hMem off (by rcases hoff with rfl | rfl <;> decide)]
    rcases hoff with rfl | rfl <;> first | exact lh_2a | exact lh_3e
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i2a).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i2a, exp]; simp [zeros]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc := lookup_setNextPC m (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz] using run_JALR_zero next s hr1 hb1 1#5 0#5 (cpuAdvance s 2).pc hlink hra
  obtain ⟨m1, hret, hboard1, hagree1, sys⟩ :=
    SeenAddBits.retire_jump_expanded_system m s hagree hboard 2 i2a exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by rcases hoff with rfl | rfl <;> decide))
    (fun ha => by
      rcases hoff with rfl | rfl
      · exfalso
        have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
          rw [hpc, pc_align4_iff base hBase4 hWin 0x2a (by decide)]; decide
        rw [hna] at ha; exact Bool.false_ne_true ha
      · exfalso
        have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
          rw [hpc, pc_align4_iff base hBase4 hWin 0x3e (by decide)]; decide
        rw [hna] at ha; exact Bool.false_ne_true ha)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead off 2 (by rcases hoff with rfl | rfl <;> decide))
    (fun ha => by
      rcases hoff with rfl | rfl <;>
        (exfalso; have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
          rw [hpc, pc_align4_iff base hBase4 hWin _ (by decide)]; decide
         rw [hna] at ha; exact Bool.false_ne_true ha))
    0x8082#16 hread2 (by decide) i2a (dec_2a m hboard) hret
  exact ⟨m1, ⟨hstep,sys⟩, hboard1, hagree1⟩

/-! ### Reference Trace Helpers & Epilogue/Loop Simulation -/

def loopAccesses (m : Lantern.Reference.Memory) (a : Args) : Nat → List DataAccess
  | 0 =>
      [⟨false, addr (a.config + electraForkEpochOffset), 8⟩,
       ⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
       ⟨true, addr a.out, 8⟩,
       ⟨true, addr (a.out + 8), 8⟩]
  | k + 1 =>
      if blobEntryEpoch m a.config k ≤ u64At m a.epoch then
        [⟨false, addr (a.config + blobScheduleOffset + 16 * k), 8⟩,
         ⟨false, addr (a.config + blobScheduleOffset + 16 * k + 8), 8⟩,
         ⟨true, addr a.out, 8⟩,
         ⟨true, addr (a.out + 8), 8⟩]
      else
        [⟨false, addr (a.config + blobScheduleOffset + 16 * k), 8⟩] ++ loopAccesses m a k

def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat
  | 0 => 7
  | k + 1 =>
      if blobEntryEpoch m a.config k ≤ u64At m a.epoch then 11
      else 6 + loopSteps m a k

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ k, loopSteps m a k ≤ 6 * k + 7
  | 0 => by simp [loopSteps]
  | k + 1 => by
    unfold loopSteps; split
    · omega
    · have := loopSteps_le m a k; omega

def addrAt (base : Addr) (off : Nat) := base + BitVec.ofNat 64 off

def loopPCs (b : Addr) (m : Lantern.Reference.Memory) (a : Args) : Nat → List Addr
  | 0 => [10,44,48,52,56,60,62].map (addrAt b)
  | k + 1 =>
    [10,12,14,18,20,24].map (addrAt b) ++
      if blobEntryEpoch m a.config k ≤ u64At m a.epoch then [28,32,36,40,42].map (addrAt b)
      else loopPCs b m a k

def pcs (b : Addr) (m : Lantern.Reference.Memory) (a : Args) :=
  [0,2,6].map (addrAt b) ++ loopPCs b m a (blobScheduleCount m a.config)

private theorem eval_epilogue {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (off : Nat) (hoff : off = 0x20 ∨ off = 0x34)
    (m_s : SailMachine) (s : CPU) (v0 v1 : Nat) (hv0 : v0 < 2 ^ 64) (hv1 : v1 < 2 ^ 64)
    (hagree : StateAgrees canRead m_s s) (hboard : ScalarBoard m_s)
    (hplaced : Placed e.base s)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (hfit_o : Fits a.out 16)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat 64 p)
    (hwr0 : RAMWindow (addr a.out) 8) (hwr8 : RAMWindow (addr (a.out + 8)) 8)
    (hal_o : a.out % 8 = 0)
    (hpc : s.pc = e.base + BitVec.ofNat 64 off)
    (hmem_m : ∀ p, s.mem p = m p)
    (hx1 : s.reg 1#5 = e.cpu.reg 1#5) (hx2 : s.reg 2#5 = e.cpu.reg 2#5)
    (hx12 : s.reg 12#5 = addr a.out)
    (hx5 : s.reg 5#5 = BitVec.ofNat 64 v0) (hx6 : s.reg 6#5 = BitVec.ofNat 64 v1)
    (hsaved : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hra : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∃ m' f evs, StableWalk canRead m_s s m' f evs ∧
      evs.length = 4 ∧ ScalarBoard m' ∧ evs.map Event.pc = [off,off+4,off+8,off+10].map (addrAt e.base) ∧
      (f.reg 10#5).toNat = Status.OK ∧
      Returned e ⟨m', f⟩ ∧
      HoldsU64 f.mem a.out v0 ∧
      HoldsU64 f.mem (a.out + 8) v1 ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      evs.flatMap Event.accesses = [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩] ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  have hfit_o0 : Fits a.out 8 := by unfold Fits at *; omega
  have hfit_o8 : Fits (a.out + 8) 8 := by unfold Fits at *; omega
  have hadd8 : addr a.out + 8#64 = addr (a.out + 8) := addr_add_nat a.out 8 (by unfold Fits at *; omega)
  have hal_o0 : (addr a.out).toNat % 8 = 0 := by
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; exact hal_o
  have hal_o8 : (addr (a.out + 8)).toNat % 8 = 0 := by
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega

  have hw_20 : wordAt off = 0x00563023#32 := by rcases hoff with rfl | rfl <;> first | exact lw_20 | exact lw_34
  have hnr_20 : isRVC (halfAt off) = false := by rcases hoff with rfl | rfl <;> first | exact nrvc_20 | exact nrvc_34
  have hdec_20 : (ext_decode 0x00563023#32).run m_s = .ok i20 m_s := dec_20 m_s hboard
  let s1 := cpuStep s i20
  have hs1_eq : s1 = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64) (s.reg 5#5) } := by
    simp [s1, cpuStep]
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_store8_base m_s s e.base off
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    0#12 5#5 i20 rfl 0x00563023#32 hw_20 hnr_20 hdec_20 hagree hboard hplaced hImgRead hpc
    (by simpa [BitVec.add_zero, hx12] using hwr0)
    (by simpa [BitVec.add_zero, hx12] using hal_o0)
  rw [← hs1_eq] at hag1
  have hap0 : ∀ j < 8, ¬Within e.base.toNat 64 (s.reg 12#5 + BitVec.ofNat 64 j) := fun j hj => by
    rw [hx12, addr_add_nat a.out j (by unfold Fits at *; omega)]
    exact hdataApart _ (by
      unfold spec GetBlobParameters.spec GetBlobParameters.writable Within
      simp only [Lantern.Reference.addr]
      unfold Fits at *
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  have hpl1 : Placed e.base s1 := by
    have h0 := @placed_write64 e.base s (s.reg 12#5) (s.reg 5#5) hplaced hap0
    refine ⟨h0.1, h0.2.1, fun i hi => ?_⟩
    have hmem : s1.mem = store64Mem s.mem (s.reg 12#5) (s.reg 5#5) := by simp [s1, cpuStep]
    rw [hmem]; exact h0.2.2 i hi
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (off + 4) := by
    simp only [s1, cpuStep, cpuAdvance, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = store64Mem s.mem (addr a.out) (BitVec.ofNat 64 v0) := by
    simp [s1, cpuStep, hx12, hx5]

  have hw_24 : wordAt (off + 4) = 0x00663423#32 := by rcases hoff with rfl | rfl <;> first | exact lw_24 | exact lw_38
  have hnr_24 : isRVC (halfAt (off + 4)) = false := by rcases hoff with rfl | rfl <;> first | exact nrvc_24 | exact nrvc_38
  have hdec_24 : (ext_decode 0x00663423#32).run m1 = .ok i24 m1 := dec_24 m1 hb1
  let s2 := cpuStep s1 i24
  have hs2_eq : s2 = { cpuAdvance s1 4 with mem := store64Mem s1.mem (s1.reg 12#5 + (8#12 : BitVec 12).signExtend 64) (s1.reg 6#5) } := rfl
  have hs1_x12 : s1.reg 12#5 = addr a.out := hx12
  have hs1_x6 : s1.reg 6#5 = BitVec.ofNat 64 v1 := hx6
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_store8_base m1 s1 e.base (off + 4)
    (by rcases hoff with rfl | rfl <;> decide) (by rcases hoff with rfl | rfl <;> decide)
    8#12 6#5 i24 rfl 0x00663423#32 hw_24 hnr_24 hdec_24 hag1 hb1 hpl1 hImgRead hs1_pc
    (by simpa [hs1_x12, hadd8] using hwr8)
    (by simpa [hs1_x12, hadd8] using hal_o8)
  rw [← hs2_eq] at hag2
  have hap8 : ∀ j < 8, ¬Within e.base.toNat 64 (addr (a.out + 8) + BitVec.ofNat 64 j) := fun j hj => by
    rw [addr_add_nat (a.out + 8) j (by unfold Fits at *; omega)]
    exact hdataApart _ (by
      unfold spec GetBlobParameters.spec GetBlobParameters.writable Within
      simp only [Lantern.Reference.addr]
      unfold Fits at *
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  have hpl2 : Placed e.base s2 := by
    have h8 := @placed_write64 e.base s1 (addr (a.out + 8)) (s1.reg 6#5) hpl1 hap8
    refine ⟨h8.1, h8.2.1, fun i hi => ?_⟩
    have hmem : s2.mem = store64Mem s1.mem (addr (a.out + 8)) (s1.reg 6#5) := by
      simp [s2, cpuStep, hs1_x12, hadd8]
    rw [hmem]; exact h8.2.2 i hi
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (off + 8) := by
    simp only [s2, cpuStep, cpuAdvance, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = store64Mem (store64Mem s.mem (addr a.out) (BitVec.ofNat 64 v0)) (addr (a.out + 8)) (BitVec.ofNat 64 v1) := by
    simp [s2, cpuStep, hs1_mem, hs1_x12, hs1_x6, hadd8]

  let s3 := cpuStep s2 i28
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_ret0 m2 s2 e.base (off + 8)
    (by rcases hoff with rfl | rfl; left; rfl; right; rfl) hag2 hb2 hpl2 hImgRead hs2_pc
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (off + 10) := by
    simp only [s3, cpuStep, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl3 : Placed e.base s3 := ⟨hpl2.1, hpl2.2.1, fun i hi => by
    change (cpuPut (cpuAdvance s2 2) 10#5 0#64).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl2.2.2 i hi⟩
  have hs3_x1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s2 2) 10#5 0#64).reg 1#5 = _; rw [cpuPut_reg_ne _ _ _ _ (by decide)]; exact hx1

  let f := cpuStep s3 i2a
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_ret m3 s3 e.base (off + 10)
    (by rcases hoff with rfl | rfl; left; rfl; right; rfl) hag3 hb3 hpl3 hImgRead hs3_pc (by rw [hs3_x1]; exact hra)

  have hwalk : StableWalk canRead m_s s m4 f
      [⟨s.pc, s.reg 2#5, dataAccessesAt s i20, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i24, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i28, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i2a, none⟩] :=
    StableWalk.step (by rfl) hm1 rfl hag1
      (StableWalk.step (by rfl) hm2 rfl hag2
        (StableWalk.step (by rfl) hm3 rfl hag3
          (StableWalk.last (by rfl) hm4 rfl hag4)))

  have hf_mem : f.mem = store64Mem (store64Mem m (addr a.out) (BitVec.ofNat 64 v0)) (addr (a.out + 8)) (BitVec.ofNat 64 v1) := by
    funext p
    change s3.mem p = _
    change s2.mem p = _
    rw [hs2_mem]
    have hm_fn : s.mem = m := funext hmem_m
    rw [hm_fn]

  refine ⟨m4, f, _, hwalk, rfl, hb4, by simp only [List.map_cons,List.map_nil,hpc,hs1_pc,hs2_pc,hs3_pc,addrAt], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (s3.reg 10#5).toNat = Status.OK
    change ((cpuPut (cpuAdvance s2 2) 10#5 0#64).reg 10#5).toNat = Status.OK
    rw [cpuPut_reg]; simp [Status.OK]
  · refine ⟨?_, ?_⟩
    · change s3.reg 1#5 = _; exact hs3_x1
    · intro r hr
      change s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      change (cpuPut (cpuAdvance s2 2) 10#5 0#64).reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      rw [cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne r hr 10#5 (by decide))]
      exact hsaved r hr
  · rw [hf_mem]
    have h0 := holdsU64_store64Mem_disjoint m a.out (a.out + 8) (BitVec.ofNat 64 v0) (BitVec.ofNat 64 v1)
      (by omega) hfit_o0 hfit_o8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv0] at h0
    exact h0
  · rw [hf_mem]
    have h8 := holdsU64_store64Mem (store64Mem m (addr a.out) (BitVec.ofNat 64 v0)) (a.out + 8) (BitVec.ofNat 64 v1) hfit_o8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv1] at h8
    exact h8
  · intro p hp
    rw [hf_mem]
    exact mem_eq_of_writable_disjoint hfit_o0 hfit_o8
      (fun h => hp (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega))
      (fun h => hp (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega))
  · simp [dataAccessesAt, hx12, hs1_x12, hadd8]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> exact ⟨rfl, hx2⟩

private theorem eval_loop_zero {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (hfit_c : Fits a.config configSize) (hfit_o : Fits a.out 16)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat 64 p)
    (hwr0 : RAMWindow (addr a.out) 8) (hwr8 : RAMWindow (addr (a.out + 8)) 8)
    (hrd_cfg : ∀ off, off + 8 ≤ configSize → RAMWindow (addr (a.config + off)) 8 ∧ canReadSpan canRead (addr (a.config + off)) 8 = true)
    (hal_c : a.config % 8 = 0) (hal_o : a.out % 8 = 0)
    (hra : (e.cpu.reg 1#5).toNat % 2 = 0)
    (m_s : SailMachine) (s : CPU)
    (hagree : StateAgrees canRead m_s s) (hboard : ScalarBoard m_s)
    (hplaced : Placed e.base s) (hpc : s.pc = e.base + BitVec.ofNat 64 0x0a)
    (hmem_m : ∀ p, s.mem p = m p)
    (hx1 : s.reg 1#5 = e.cpu.reg 1#5) (hx2 : s.reg 2#5 = e.cpu.reg 2#5)
    (hx11 : s.reg 11#5 = addr a.config) (hx12 : s.reg 12#5 = addr a.out)
    (_hx13 : s.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch))
    (hx14 : s.reg 14#5 = 0#64)
    (_hx15 : s.reg 15#5 = addr (a.config + blobScheduleOffset))
    (hsaved : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m' f evs, StableWalk canRead m_s s m' f evs ∧
      evs.length = loopSteps m a 0 ∧ ScalarBoard m' ∧ evs.map Event.pc = loopPCs e.base m a 0 ∧
      (f.reg 10#5).toNat = Status.OK ∧
      Returned e ⟨m', f⟩ ∧
      HoldsU64 f.mem a.out (scanSchedule m a.config (u64At m a.epoch) 0).1 ∧
      HoldsU64 f.mem (a.out + 8) (scanSchedule m a.config (u64At m a.epoch) 0).2 ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      evs.flatMap Event.accesses = loopAccesses m a 0 ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
    have hfit80 : Fits (a.config + electraForkEpochOffset) 8 := by unfold Fits configSize electraForkEpochOffset at *; omega
    have hfit208 : Fits (a.config + maxBlobsPerBlockElectraOffset) 8 := by unfold Fits configSize maxBlobsPerBlockElectraOffset at *; omega
    have haddr80 : addr a.config + 0x50#64 = addr (a.config + electraForkEpochOffset) :=
      addr_add_nat a.config electraForkEpochOffset (by unfold Fits configSize electraForkEpochOffset at *; omega)
    have haddr208 : addr a.config + 0xd0#64 = addr (a.config + maxBlobsPerBlockElectraOffset) :=
      addr_add_nat a.config maxBlobsPerBlockElectraOffset (by unfold Fits configSize maxBlobsPerBlockElectraOffset at *; omega)
    have hal80 : (addr (a.config + electraForkEpochOffset)).toNat % 8 = 0 := by
      simp [addr, Lantern.Reference.addr, electraForkEpochOffset, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits configSize at *; omega : a.config + 80 < 2 ^ 64)]; omega
    have hal208 : (addr (a.config + maxBlobsPerBlockElectraOffset)).toNat % 8 = 0 := by
      simp [addr, Lantern.Reference.addr, maxBlobsPerBlockElectraOffset, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits configSize at *; omega : a.config + 208 < 2 ^ 64)]; omega
    have hr80 := hrd_cfg electraForkEpochOffset (by unfold configSize electraForkEpochOffset; omega)
    have hr208 := hrd_cfg maxBlobsPerBlockElectraOffset (by unfold configSize maxBlobsPerBlockElectraOffset; omega)

    let s1 := cpuStep s i0a
    obtain ⟨m1, hm1, hb1, hag1⟩ := step_0a m_s s e.base hagree hboard hplaced hImgRead hpc
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x2c := by
      simp only [s1, cpuStep, hx14, ↓reduceIte, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hpl1 : Placed e.base s1 := ⟨hplaced.1, hplaced.2.1, hplaced.2.2⟩

    let s2 := cpuStep s1 i2c
    have hs2_eq : s2 = cpuPut (cpuAdvance s1 4) 5#5 (read64Mem s1.mem (s1.reg 11#5 + (0x50#12 : BitVec 12).signExtend 64)) := rfl
    have hse80 : (0x50#12 : BitVec 12).signExtend 64 = 0x50#64 := by decide
    have hs1_x11 : s1.reg 11#5 = addr a.config := hx11
    obtain ⟨m2, hm2, hb2, hag2⟩ := step_load8_base m1 s1 e.base 0x2c (by decide) (by decide)
      0x50#12 11#5 5#5 i2c rfl 0x0505b283#32 lw_2c nrvc_2c (dec_2c m1 hb1)
      hag1 hb1 hpl1 hImgRead hs1_pc
      (by rw [hs1_x11, hse80, haddr80]; exact hr80.1)
      (by rw [hs1_x11, hse80, haddr80]; exact hal80)
      (by rw [hs1_x11, hse80, haddr80]; exact hr80.2)
    rw [← hs2_eq] at hag2
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x30 := by
      simp only [s2, cpuStep, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hpl2 : Placed e.base s2 := ⟨hpl1.1, hpl1.2.1, fun i hi => by
      change (cpuPut (cpuAdvance s1 4) 5#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl1.2.2 i hi⟩
    have hs1_mem_m : s1.mem = m := funext hmem_m
    have hs2_x5 : s2.reg 5#5 = BitVec.ofNat 64 (u64At m (a.config + electraForkEpochOffset)) := by
      rw [hs2_eq, cpuPut_reg]
      simp only [↓reduceIte]
      rw [hs1_x11, hse80, haddr80, hs1_mem_m]
      exact read64Mem_eq_ofNat_u64At m _ hfit80

    let s3 := cpuStep s2 i30
    have hse208 : (0xd0#12 : BitVec 12).signExtend 64 = 0xd0#64 := by decide
    have hs3_eq : s3 = cpuPut (cpuAdvance s2 4) 6#5 (read64Mem s2.mem (s2.reg 11#5 + (0xd0#12 : BitVec 12).signExtend 64)) := rfl
    have hs2_x11 : s2.reg 11#5 = addr a.config := by
      rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide)]; exact hs1_x11
    obtain ⟨m3, hm3, hb3, hag3⟩ := step_load8_base m2 s2 e.base 0x30 (by decide) (by decide)
      0xd0#12 11#5 6#5 i30 rfl 0x0d05b303#32 lw_30 nrvc_30 (dec_30 m2 hb2)
      hag2 hb2 hpl2 hImgRead hs2_pc
      (by rw [hs2_x11, hse208, haddr208]; exact hr208.1)
      (by rw [hs2_x11, hse208, haddr208]; exact hal208)
      (by rw [hs2_x11, hse208, haddr208]; exact hr208.2)
    rw [← hs3_eq] at hag3
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x34 := by
      simp only [s3, cpuStep, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hpl3 : Placed e.base s3 := ⟨hpl2.1, hpl2.2.1, fun i hi => by
      change (cpuPut (cpuAdvance s2 4) 6#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl2.2.2 i hi⟩
    have hs3_mem_m : ∀ p, s3.mem p = m p := fun p => hmem_m p
    have hs3_x1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hx1
    have hs3_x2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hx2
    have hs3_x12 : s3.reg 12#5 = addr a.out := by
      rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hx12
    have hs3_x5 : s3.reg 5#5 = BitVec.ofNat 64 (u64At m (a.config + electraForkEpochOffset)) := by
      rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide)]; exact hs2_x5
    have hs2_mem_m : s2.mem = m := funext hmem_m
    have hs3_x6 : s3.reg 6#5 = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
      rw [hs3_eq, cpuPut_reg]
      simp only [↓reduceIte]
      rw [hs2_x11, hse208, haddr208, hs2_mem_m]
      exact read64Mem_eq_ofNat_u64At m _ hfit208
    have hs3_saved : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      change (cpuPut _ 6#5 _).reg (BitVec.ofNat 5 r) = _
      rw [cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne r hr 6#5 (by decide))]
      change (cpuPut _ 5#5 _).reg (BitVec.ofNat 5 r) = _
      rw [cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne r hr 5#5 (by decide))]
      exact hsaved r hr

    obtain ⟨m', f, evs_ep, hwalk_ep, hlen_ep, board, pc_ep, hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, hacc_ep, hev_ep⟩ :=
      eval_epilogue e m a 0x34 (Or.inr rfl) m3 s3 _ _ (SailData.Mem.u64At_lt m _) (SailData.Mem.u64At_lt m _)
        hag3 hb3 hpl3 hImgRead hfit_o hdataApart hwr0 hwr8 hal_o hs3_pc hs3_mem_m
        hs3_x1 hs3_x2 hs3_x12 hs3_x5 hs3_x6 hs3_saved hra

    let evs :=
      [⟨s.pc, s.reg 2#5, dataAccessesAt s i0a, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i2c, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i30, none⟩] ++ evs_ep
    have hwalk : StableWalk canRead m_s s m' f evs :=
      StableWalk.step (by rfl) hm1 rfl hag1
        (StableWalk.step (by rfl) hm2 rfl hag2
          (StableWalk.step (by rfl) hm3 rfl hag3 hwalk_ep))
    refine ⟨m', f, evs, hwalk, by simp [evs, hlen_ep, loopSteps], board, by simp only [evs,List.map_cons,List.map_nil,List.cons_append,List.nil_append,hpc,hs1_pc,hs2_pc,pc_ep,addrAt,loopPCs], hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, ?_, ?_⟩
    · simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc_ep, loopAccesses]
      simp [dataAccessesAt, hs1_x11, hs2_x11, haddr80, haddr208]
    · intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl) | hev
      · exact ⟨rfl, hx2⟩
      · exact ⟨rfl, hx2⟩
      · exact ⟨rfl, by rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide)]; exact hx2⟩
      · exact hev_ep ev hev


private theorem eval_loop_succ_hit {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (hfit_o : Fits a.out 16)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat 64 p)
    (hwr0 : RAMWindow (addr a.out) 8) (hwr8 : RAMWindow (addr (a.out + 8)) 8)
    (hal_o : a.out % 8 = 0)
    (hra : (e.cpu.reg 1#5).toNat % 2 = 0)
    (k : Nat)
    (hfit_lim : Fits (a.config + blobScheduleOffset + 16 * k + 8) 8)
    (haddr_lim : addr (a.config + blobScheduleOffset + 16 * k) + 8#64 = addr (a.config + blobScheduleOffset + 16 * k + 8))
    (hal_lim : (addr (a.config + blobScheduleOffset + 16 * k + 8)).toNat % 8 = 0)
    (hr_lim : RAMWindow (addr (a.config + (blobScheduleOffset + 16 * k + 8))) 8 ∧
      canReadSpan canRead (addr (a.config + (blobScheduleOffset + 16 * k + 8))) 8 = true)
    (m6 : SailMachine) (s6 : CPU)
    (hag6 : StateAgrees canRead m6 s6) (hb6 : ScalarBoard m6) (hpl6 : Placed e.base s6)
    (hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x1c)
    (hs6_mem_m : ∀ p, s6.mem p = m p)
    (hs6_x1 : s6.reg 1#5 = e.cpu.reg 1#5) (hs6_x2 : s6.reg 2#5 = e.cpu.reg 2#5)
    (hs6_x12 : s6.reg 12#5 = addr a.out)
    (hs6_x16 : s6.reg 16#5 = addr (a.config + blobScheduleOffset + 16 * k))
    (hs6_x5 : s6.reg 5#5 = BitVec.ofNat 64 (blobEntryEpoch m a.config k))
    (hs6_saved : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m' f evs, StableWalk canRead m6 s6 m' f evs ∧
      evs.length = 5 ∧ ScalarBoard m' ∧ evs.map Event.pc = [28,32,36,40,42].map (addrAt e.base) ∧
      (f.reg 10#5).toNat = Status.OK ∧
      Returned e ⟨m', f⟩ ∧
      HoldsU64 f.mem a.out (blobEntryEpoch m a.config k) ∧
      HoldsU64 f.mem (a.out + 8) (blobEntryLimit m a.config k) ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (a.config + blobScheduleOffset + 16 * k + 8), 8⟩,
         ⟨true, addr a.out, 8⟩,
         ⟨true, addr (a.out + 8), 8⟩] ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  let s7 := cpuStep s6 i1c
  have hs7_eq : s7 = cpuPut (cpuAdvance s6 4) 6#5 (read64Mem s6.mem (s6.reg 16#5 + (8#12 : BitVec 12).signExtend 64)) := rfl
  have hse8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := by decide
  obtain ⟨m7, hm7, hb7, hag7⟩ := step_load8_base m6 s6 e.base 0x1c (by decide) (by decide)
    8#12 16#5 6#5 i1c rfl 0x00883303#32 lw_1c nrvc_1c (dec_1c m6 hb6)
    hag6 hb6 hpl6 hImgRead hs6_pc
    (by rw [hs6_x16, hse8, haddr_lim]; simpa only [Nat.add_assoc] using hr_lim.1)
    (by rw [hs6_x16, hse8, haddr_lim]; exact hal_lim)
    (by rw [hs6_x16, hse8, haddr_lim]; simpa only [Nat.add_assoc] using hr_lim.2)
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 0x20 := by
    simp only [s7, cpuStep, cpuPut_pc, cpuAdvance_pc, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl7 : Placed e.base s7 := ⟨hpl6.1, hpl6.2.1, fun i hi => by
    change (cpuPut (cpuAdvance s6 4) 6#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl6.2.2 i hi⟩
  have hs7_mem_m : ∀ p, s7.mem p = m p := fun p => hs6_mem_m p
  have hs7_x1 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs6_x1
  have hs7_x2 : s7.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs6_x2
  have hs7_x12 : s7.reg 12#5 = addr a.out := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs6_x12
  have hs7_x5 : s7.reg 5#5 = BitVec.ofNat 64 (blobEntryEpoch m a.config k) := by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs6_x5
  have hs6_mem_m' : s6.mem = m := funext hs6_mem_m
  have hs7_x6 : s7.reg 6#5 = BitVec.ofNat 64 (blobEntryLimit m a.config k) := by
    rw [hs7_eq, cpuPut_reg_self _ _ _ (by decide), hs6_x16, hse8, haddr_lim, hs6_mem_m']
    exact read64Mem_eq_ofNat_u64At m _ hfit_lim
  have hs7_saved : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    rw [hs7_eq, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne r hr 6#5 (by decide)), cpuAdvance_reg]
    exact hs6_saved r hr
  obtain ⟨m', f, evs_ep, hwalk_ep, hlen_ep, board, pc_ep, hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, hacc_ep, hev_ep⟩ :=
    eval_epilogue e m a 0x20 (Or.inl rfl) m7 s7 _ _ (SailData.Mem.u64At_lt m _) (SailData.Mem.u64At_lt m _)
      hag7 hb7 hpl7 hImgRead hfit_o hdataApart hwr0 hwr8 hal_o hs7_pc hs7_mem_m
      hs7_x1 hs7_x2 hs7_x12 hs7_x5 hs7_x6 hs7_saved hra
  refine ⟨m', f, ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i1c, none⟩ :: evs_ep,
    StableWalk.step (by rfl) hm7 rfl hag7 hwalk_ep, by simp [hlen_ep], board, by simp only [List.map_cons,hs6_pc,pc_ep,addrAt,List.map_nil], hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, ?_, ?_⟩
  · simp only [List.flatMap_cons, hacc_ep, dataAccessesAt, hs6_x16, haddr_lim]
    simp
  · intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | hev
    · exact ⟨rfl, hs6_x2⟩
    · exact hev_ep ev hev

private theorem eval_loop_succ_0a {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (k : Nat) (hk : k + 1 ≤ blobScheduleMax)
    (m_s : SailMachine) (s : CPU)
    (hagree : StateAgrees canRead m_s s) (hboard : ScalarBoard m_s)
    (hplaced : Placed e.base s) (hpc : s.pc = e.base + BitVec.ofNat 64 0x0a)
    (hmem_m : ∀ p, s.mem p = m p)
    (hx1 : s.reg 1#5 = e.cpu.reg 1#5) (hx2 : s.reg 2#5 = e.cpu.reg 2#5)
    (hx11 : s.reg 11#5 = addr a.config) (hx12 : s.reg 12#5 = addr a.out)
    (hx13 : s.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch))
    (hx14 : s.reg 14#5 = BitVec.ofNat 64 (k + 1))
    (hx15 : s.reg 15#5 = addr (a.config + blobScheduleOffset))
    (hsaved : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m1 s1 ev1,
      (∀ m' f tail, StableWalk canRead m1 s1 m' f tail → StableWalk canRead m_s s m' f (ev1 :: tail)) ∧
      ev1.target = none ∧ ev1.pc = e.base + BitVec.ofNat 64 10 ∧ ev1.sp = e.cpu.reg 2#5 ∧ ev1.accesses = [] ∧
      StateAgrees canRead m1 s1 ∧ ScalarBoard m1 ∧ Placed e.base s1 ∧
      s1.pc = e.base + BitVec.ofNat 64 0x0c ∧ (∀ p, s1.mem p = m p) ∧
      s1.reg 1#5 = e.cpu.reg 1#5 ∧ s1.reg 2#5 = e.cpu.reg 2#5 ∧
      s1.reg 11#5 = addr a.config ∧ s1.reg 12#5 = addr a.out ∧
      s1.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) ∧
      s1.reg 14#5 = BitVec.ofNat 64 (k + 1) ∧
      s1.reg 15#5 = addr (a.config + blobScheduleOffset) ∧
      (∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  unfold blobScheduleMax at hk
  let s1 := cpuStep s i0a
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_0a m_s s e.base hagree hboard hplaced hImgRead hpc
  have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at this
  have hs1_eq : s1 = cpuAdvance s 2 := by simp [s1, cpuStep, hx14, hne0]; rfl
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x0c := by
    rw [hs1_eq, cpuAdvance_pc, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl1 : Placed e.base s1 := ⟨hplaced.1, hplaced.2.1, hplaced.2.2⟩
  have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by rw [hs1_eq, cpuAdvance_reg]
  have hs1_mem_m : ∀ p, s1.mem p = m p := fun p => by
    rw [hs1_eq]; simp only [cpuAdvance_mem]; exact hmem_m p
  exact ⟨m1, s1, ⟨s.pc, s.reg 2#5, dataAccessesAt s i0a, none⟩,
    fun _ _ _ htail => StableWalk.step (by rfl) hm1 rfl hag1 htail,
    rfl, hpc, hx2, by simp [dataAccessesAt], hag1, hb1, hpl1, hs1_pc, hs1_mem_m,
    by rw [hs1_reg]; exact hx1, by rw [hs1_reg]; exact hx2,
    by rw [hs1_reg]; exact hx11, by rw [hs1_reg]; exact hx12,
    by rw [hs1_reg]; exact hx13, by rw [hs1_reg]; exact hx14,
    by rw [hs1_reg]; exact hx15, fun r hr => by rw [hs1_reg]; exact hsaved r hr⟩

private theorem eval_loop_succ_0c {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (k : Nat) (_hk : k + 1 ≤ blobScheduleMax)
    (m1 : SailMachine) (s1 : CPU)
    (hag1 : StateAgrees canRead m1 s1) (hb1 : ScalarBoard m1)
    (hpl1 : Placed e.base s1) (hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x0c)
    (hs1_mem_m : ∀ p, s1.mem p = m p)
    (hs1_x1 : s1.reg 1#5 = e.cpu.reg 1#5) (hs1_x2 : s1.reg 2#5 = e.cpu.reg 2#5)
    (hs1_x11 : s1.reg 11#5 = addr a.config) (hs1_x12 : s1.reg 12#5 = addr a.out)
    (hs1_x13 : s1.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch))
    (hs1_x14 : s1.reg 14#5 = BitVec.ofNat 64 (k + 1))
    (hs1_x15 : s1.reg 15#5 = addr (a.config + blobScheduleOffset))
    (hs1_saved : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m2 s2 ev2,
      (∀ m' f tail, StableWalk canRead m2 s2 m' f tail → StableWalk canRead m1 s1 m' f (ev2 :: tail)) ∧
      ev2.target = none ∧ ev2.pc = e.base + BitVec.ofNat 64 12 ∧ ev2.sp = e.cpu.reg 2#5 ∧ ev2.accesses = [] ∧
      StateAgrees canRead m2 s2 ∧ ScalarBoard m2 ∧ Placed e.base s2 ∧
      s2.pc = e.base + BitVec.ofNat 64 0x0e ∧ (∀ p, s2.mem p = m p) ∧
      s2.reg 1#5 = e.cpu.reg 1#5 ∧ s2.reg 2#5 = e.cpu.reg 2#5 ∧
      s2.reg 11#5 = addr a.config ∧ s2.reg 12#5 = addr a.out ∧
      s2.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) ∧
      s2.reg 14#5 = BitVec.ofNat 64 k ∧
      s2.reg 15#5 = addr (a.config + blobScheduleOffset) ∧
      (∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  let s2 := cpuStep s1 i0c
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 2) 14#5 (s1.reg 14#5 + 0xffffffffffffffff#64) := rfl
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_0c m1 s1 e.base hag1 hb1 hpl1 hImgRead hs1_pc
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x0e := by
    simp only [s2, cpuStep, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl2 : Placed e.base s2 := ⟨hpl1.1, hpl1.2.1, fun i hi => by
    change (cpuPut (cpuAdvance s1 2) 14#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl1.2.2 i hi⟩
  have hs2_x14 : s2.reg 14#5 = BitVec.ofNat 64 k := by
    rw [hs2_eq, cpuPut_reg_self _ _ _ (by decide), hs1_x14]
    have h1 : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by rw [← BitVec.ofNat_add]
    have h2 : (1#64 : Addr) + 0xffffffffffffffff#64 = 0#64 := by decide
    rw [h1, BitVec.add_assoc, h2, BitVec.add_zero]
  have hs2_reg_ne : ∀ r, r ≠ 14#5 → s2.reg r = s1.reg r := fun r hr => by
    rw [hs2_eq, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs2_mem_m : ∀ p, s2.mem p = m p := fun p => by
    rw [hs2_eq]; simp only [cpuPut_mem, cpuAdvance_mem]; exact hs1_mem_m p
  exact ⟨m2, s2, ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i0c, none⟩,
    fun _ _ _ htail => StableWalk.step (by rfl) hm2 rfl hag2 htail,
    rfl, hs1_pc, hs1_x2, by simp [dataAccessesAt], hag2, hb2, hpl2, hs2_pc, hs2_mem_m,
    by rw [hs2_reg_ne _ (by decide)]; exact hs1_x1,
    by rw [hs2_reg_ne _ (by decide)]; exact hs1_x2,
    by rw [hs2_reg_ne _ (by decide)]; exact hs1_x11,
    by rw [hs2_reg_ne _ (by decide)]; exact hs1_x12,
    by rw [hs2_reg_ne _ (by decide)]; exact hs1_x13,
    hs2_x14,
    by rw [hs2_reg_ne _ (by decide)]; exact hs1_x15,
    fun r hr => by rw [hs2_reg_ne _ (lp64dPreserved_ne r hr 14#5 (by decide))]; exact hs1_saved r hr⟩

private theorem eval_loop_succ_head3 {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (k : Nat) (hk : k + 1 ≤ blobScheduleMax)
    (m_s : SailMachine) (s : CPU)
    (hagree : StateAgrees canRead m_s s) (hboard : ScalarBoard m_s)
    (hplaced : Placed e.base s) (hpc : s.pc = e.base + BitVec.ofNat 64 0x0a)
    (hmem_m : ∀ p, s.mem p = m p)
    (hx1 : s.reg 1#5 = e.cpu.reg 1#5) (hx2 : s.reg 2#5 = e.cpu.reg 2#5)
    (hx11 : s.reg 11#5 = addr a.config) (hx12 : s.reg 12#5 = addr a.out)
    (hx13 : s.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch))
    (hx14 : s.reg 14#5 = BitVec.ofNat 64 (k + 1))
    (hx15 : s.reg 15#5 = addr (a.config + blobScheduleOffset))
    (hsaved : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m3 s3 evs3,
      (∀ m' f tail, StableWalk canRead m3 s3 m' f tail → StableWalk canRead m_s s m' f (evs3 ++ tail)) ∧
      evs3.length = 3 ∧ evs3.map Event.pc = [10,12,14].map (addrAt e.base) ∧
      evs3.flatMap Event.accesses = [] ∧
      (∀ ev ∈ evs3, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      StateAgrees canRead m3 s3 ∧
      ScalarBoard m3 ∧
      Placed e.base s3 ∧
      s3.pc = e.base + BitVec.ofNat 64 0x12 ∧
      (∀ p, s3.mem p = m p) ∧
      s3.reg 1#5 = e.cpu.reg 1#5 ∧
      s3.reg 2#5 = e.cpu.reg 2#5 ∧
      s3.reg 11#5 = addr a.config ∧
      s3.reg 12#5 = addr a.out ∧
      s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) ∧
      s3.reg 14#5 = BitVec.ofNat 64 k ∧
      s3.reg 15#5 = addr (a.config + blobScheduleOffset) ∧
      s3.reg 16#5 = BitVec.ofNat 64 (16 * k) ∧
      (∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  unfold blobScheduleMax at hk
  obtain ⟨m1, s1, ev1, hw1, ht1, pc1, hsp1, hacc1, hag1, hb1, hpl1, hs1_pc, hs1_mem_m,
    hs1_x1, hs1_x2, hs1_x11, hs1_x12, hs1_x13, hs1_x14, hs1_x15, hs1_saved⟩ :=
    eval_loop_succ_0a e m a hImgRead k hk m_s s hagree hboard hplaced hpc hmem_m
      hx1 hx2 hx11 hx12 hx13 hx14 hx15 hsaved
  obtain ⟨m2, s2, ev2, hw2, ht2, pc2, hsp2, hacc2, hag2, hb2, hpl2, hs2_pc, hs2_mem_m,
    hs2_x1, hs2_x2, hs2_x11, hs2_x12, hs2_x13, hs2_x14, hs2_x15, hs2_saved⟩ :=
    eval_loop_succ_0c e m a hImgRead k hk m1 s1 hag1 hb1 hpl1 hs1_pc hs1_mem_m
      hs1_x1 hs1_x2 hs1_x11 hs1_x12 hs1_x13 hs1_x14 hs1_x15 hs1_saved

  let s3 := cpuStep s2 i0e
  have hs3_eq : s3 = cpuPut (cpuAdvance s2 4) 16#5 (s2.reg 14#5 <<< 4) := rfl
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_0e m2 s2 e.base hag2 hb2 hpl2 hImgRead hs2_pc
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x12 := by
    simp only [s3, cpuStep, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl3 : Placed e.base s3 := ⟨hpl2.1, hpl2.2.1, fun i hi => by
    change (cpuPut (cpuAdvance s2 4) 16#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl2.2.2 i hi⟩
  have hs3_x16 : s3.reg 16#5 = BitVec.ofNat 64 (16 * k) := by
    rw [hs3_eq, cpuPut_reg_self _ _ _ (by decide)]
    rw [hs2_x14]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64)]
    omega
  have hs3_reg_ne : ∀ r, r ≠ 16#5 → s3.reg r = s2.reg r := fun r hr16 => by
    rw [hs3_eq, cpuPut_reg_ne _ _ _ _ hr16, cpuAdvance_reg]
  have hs3_mem_m : ∀ p, s3.mem p = m p := fun p => by
    rw [hs3_eq]; simp only [cpuPut_mem, cpuAdvance_mem]; exact hs2_mem_m p

  let evs3 : List Event := [ev1, ev2, ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i0e, none⟩]
  refine ⟨m3, s3, evs3, ?_, rfl, by simp only [evs3,List.map_cons,List.map_nil,addrAt,pc1,pc2,hs2_pc], ?_, ?_, hag3, hb3, hpl3, hs3_pc, hs3_mem_m,
    by rw [hs3_reg_ne _ (by decide)]; exact hs2_x1,
    by rw [hs3_reg_ne _ (by decide)]; exact hs2_x2,
    by rw [hs3_reg_ne _ (by decide)]; exact hs2_x11,
    by rw [hs3_reg_ne _ (by decide)]; exact hs2_x12,
    by rw [hs3_reg_ne _ (by decide)]; exact hs2_x13,
    by rw [hs3_reg_ne _ (by decide)]; exact hs2_x14,
    by rw [hs3_reg_ne _ (by decide)]; exact hs2_x15,
    hs3_x16,
    fun r hr => by rw [hs3_reg_ne _ (lp64dPreserved_ne r hr 16#5 (by decide))]; exact hs2_saved r hr⟩
  · intro m' f tail htail
    exact hw1 _ _ _ (hw2 _ _ _ (StableWalk.step (by rfl) hm3 rfl hag3 htail))
  · simp [evs3, hacc1, hacc2, dataAccessesAt]
  · intro ev hev
    simp only [evs3, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact ⟨ht1, hsp1⟩
    · exact ⟨ht2, hsp2⟩
    · exact ⟨rfl, hs2_x2⟩

private theorem eval_loop_succ_head {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (hfit_c : Fits a.config configSize)
    (hrd_cfg : ∀ off, off + 8 ≤ configSize → RAMWindow (addr (a.config + off)) 8 ∧ canReadSpan canRead (addr (a.config + off)) 8 = true)
    (hal_c : a.config % 8 = 0)
    (k : Nat) (hk : k + 1 ≤ blobScheduleMax)
    (m_s : SailMachine) (s : CPU)
    (hagree : StateAgrees canRead m_s s) (hboard : ScalarBoard m_s)
    (hplaced : Placed e.base s) (hpc : s.pc = e.base + BitVec.ofNat 64 0x0a)
    (hmem_m : ∀ p, s.mem p = m p)
    (hx1 : s.reg 1#5 = e.cpu.reg 1#5) (hx2 : s.reg 2#5 = e.cpu.reg 2#5)
    (hx11 : s.reg 11#5 = addr a.config) (hx12 : s.reg 12#5 = addr a.out)
    (hx13 : s.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch))
    (hx14 : s.reg 14#5 = BitVec.ofNat 64 (k + 1))
    (hx15 : s.reg 15#5 = addr (a.config + blobScheduleOffset))
    (hsaved : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m5 s5 evs5,
      (∀ m' f tail, StableWalk canRead m5 s5 m' f tail → StableWalk canRead m_s s m' f (evs5 ++ tail)) ∧
      evs5.length = 5 ∧ evs5.map Event.pc = [10,12,14,18,20].map (addrAt e.base) ∧
      evs5.flatMap Event.accesses = [⟨false, addr (a.config + blobScheduleOffset + 16 * k), 8⟩] ∧
      (∀ ev ∈ evs5, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      StateAgrees canRead m5 s5 ∧
      ScalarBoard m5 ∧
      Placed e.base s5 ∧
      s5.pc = e.base + BitVec.ofNat 64 0x18 ∧
      (∀ p, s5.mem p = m p) ∧
      s5.reg 1#5 = e.cpu.reg 1#5 ∧
      s5.reg 2#5 = e.cpu.reg 2#5 ∧
      s5.reg 11#5 = addr a.config ∧
      s5.reg 12#5 = addr a.out ∧
      s5.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) ∧
      s5.reg 14#5 = BitVec.ofNat 64 k ∧
      s5.reg 15#5 = addr (a.config + blobScheduleOffset) ∧
      s5.reg 16#5 = addr (a.config + blobScheduleOffset + 16 * k) ∧
      s5.reg 5#5 = BitVec.ofNat 64 (blobEntryEpoch m a.config k) ∧
      (∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) := by
  unfold blobScheduleMax at hk
  have hfit_ep : Fits (a.config + blobScheduleOffset + 16 * k) 8 := by
    unfold Fits configSize blobScheduleOffset at *; omega
  have haddr_ep : addr (a.config + blobScheduleOffset) + BitVec.ofNat 64 (16 * k) =
      addr (a.config + blobScheduleOffset + 16 * k) :=
    addr_add_nat (a.config + blobScheduleOffset) (16 * k) (by unfold Fits configSize blobScheduleOffset at *; omega)
  have hal_ep : (addr (a.config + blobScheduleOffset + 16 * k)).toNat % 8 = 0 := by
    simp [addr, Lantern.Reference.addr, blobScheduleOffset, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits configSize at *; omega : a.config + 408 + 16 * k < 2 ^ 64)]; omega
  have hr_ep := hrd_cfg (blobScheduleOffset + 16 * k) (by unfold configSize blobScheduleOffset; omega)

  obtain ⟨m3, s3, evs3, hwalk3, hlen3, pcs3, hacc3, hev3, hag3, hb3, hpl3, hs3_pc, hs3_mem_m,
    hs3_x1, hs3_x2, hs3_x11, hs3_x12, hs3_x13, hs3_x14, hs3_x15, hs3_x16, hs3_saved⟩ :=
    eval_loop_succ_head3 e m a hImgRead k hk m_s s hagree hboard hplaced hpc hmem_m
      hx1 hx2 hx11 hx12 hx13 hx14 hx15 hsaved

  let s4 := cpuStep s3 i12
  have hs4_eq : s4 = cpuPut (cpuAdvance s3 2) 16#5 (s3.reg 16#5 + s3.reg 15#5) := rfl
  obtain ⟨m4, hm4, hb4, hag4⟩ := step_12 m3 s3 e.base hag3 hb3 hpl3 hImgRead hs3_pc
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 0x14 := by
    simp only [s4, cpuStep, cpuPut_pc, cpuAdvance_pc, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl4 : Placed e.base s4 := ⟨hpl3.1, hpl3.2.1, fun i hi => by
    change (cpuPut (cpuAdvance s3 2) 16#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl3.2.2 i hi⟩
  have hs4_x16 : s4.reg 16#5 = addr (a.config + blobScheduleOffset + 16 * k) := by
    rw [hs4_eq, cpuPut_reg_self _ _ _ (by decide), hs3_x16, hs3_x15, BitVec.add_comm, haddr_ep]
  have hs4_reg_ne : ∀ r, r ≠ 16#5 → s4.reg r = s3.reg r := fun r hr16 => by
    rw [hs4_eq, cpuPut_reg_ne _ _ _ _ hr16, cpuAdvance_reg]

  have hse0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := by decide
  let s5 := cpuStep s4 i14
  have hs5_eq : s5 = cpuPut (cpuAdvance s4 4) 5#5 (read64Mem s4.mem (s4.reg 16#5 + (0#12 : BitVec 12).signExtend 64)) := by
    simp [s5, cpuStep]
  obtain ⟨m5, hm5, hb5, hag5⟩ := step_load8_base m4 s4 e.base 0x14 (by decide) (by decide)
    0#12 16#5 5#5 i14 rfl 0x00083283#32 lw_14 nrvc_14 (dec_14 m4 hb4)
    hag4 hb4 hpl4 hImgRead hs4_pc
    (by rw [hs4_x16, hse0, BitVec.add_zero, Nat.add_assoc]; exact hr_ep.1)
    (by rw [hs4_x16, hse0, BitVec.add_zero]; exact hal_ep)
    (by rw [hs4_x16, hse0, BitVec.add_zero, Nat.add_assoc]; exact hr_ep.2)
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 0x18 := by
    simp only [s5, cpuStep, cpuPut_pc, cpuAdvance_pc, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl5 : Placed e.base s5 := ⟨hpl4.1, hpl4.2.1, fun i hi => by
    change (cpuPut (cpuAdvance s4 4) 5#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl4.2.2 i hi⟩
  have hs4_mem_m : s4.mem = m := funext hs3_mem_m
  have hs5_x5 : s5.reg 5#5 = BitVec.ofNat 64 (blobEntryEpoch m a.config k) := by
    rw [hs5_eq, cpuPut_reg_self _ _ _ (by decide), hs4_x16, hse0, BitVec.add_zero, hs4_mem_m]
    exact read64Mem_eq_ofNat_u64At m _ hfit_ep
  have hs5_reg_ne : ∀ r, r ≠ 5#5 → r ≠ 16#5 → s5.reg r = s3.reg r := fun r hr5 hr16 => by
    rw [hs5_eq, cpuPut_reg_ne _ _ _ _ hr5, cpuAdvance_reg, hs4_reg_ne r hr16]

  let evs5 : List Event := evs3 ++
    [⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i12, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i14, none⟩]
  refine ⟨m5, s5, evs5, ?_, by simp [evs5, hlen3], by simp only [evs5,List.map_cons,List.map_nil,addrAt,List.map_append,pcs3,List.cons_append,List.nil_append,hs3_pc,hs4_pc], ?_, ?_, hag5, hb5, hpl5, hs5_pc, hs3_mem_m,
    by rw [hs5_reg_ne 1#5 (by decide) (by decide)]; exact hs3_x1,
    by rw [hs5_reg_ne 2#5 (by decide) (by decide)]; exact hs3_x2,
    by rw [hs5_reg_ne 11#5 (by decide) (by decide)]; exact hs3_x11,
    by rw [hs5_reg_ne 12#5 (by decide) (by decide)]; exact hs3_x12,
    by rw [hs5_reg_ne 13#5 (by decide) (by decide)]; exact hs3_x13,
    by rw [hs5_reg_ne 14#5 (by decide) (by decide)]; exact hs3_x14,
    by rw [hs5_reg_ne 15#5 (by decide) (by decide)]; exact hs3_x15,
    by rw [hs5_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs4_x16],
    hs5_x5, fun r hr => by
      rw [hs5_reg_ne _ (lp64dPreserved_ne r hr 5#5 (by decide)) (lp64dPreserved_ne r hr 16#5 (by decide))]
      exact hs3_saved r hr⟩
  · intro m' f tail htail
    rw [show evs5 ++ tail = evs3 ++ ([⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i12, none⟩,
      ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i14, none⟩] ++ tail) from by simp [evs5, List.append_assoc]]
    exact hwalk3 m' f _
      (StableWalk.step (by rfl) hm4 rfl hag4
        (StableWalk.step (by rfl) hm5 rfl hag5 htail))
  · simp [evs5, hacc3, dataAccessesAt, hs4_x16]
  · intro ev hev
    simp only [evs5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with h3 | rfl | rfl
    · exact hev3 ev h3
    · exact ⟨rfl, hs3_x2⟩
    · exact ⟨rfl, by rw [hs4_reg_ne 2#5 (by decide)]; exact hs3_x2⟩

private theorem eval_loop_succ {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (hfit_c : Fits a.config configSize) (hfit_o : Fits a.out 16)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat 64 p)
    (hwr0 : RAMWindow (addr a.out) 8) (hwr8 : RAMWindow (addr (a.out + 8)) 8)
    (hrd_cfg : ∀ off, off + 8 ≤ configSize → RAMWindow (addr (a.config + off)) 8 ∧ canReadSpan canRead (addr (a.config + off)) 8 = true)
    (hal_c : a.config % 8 = 0) (hal_o : a.out % 8 = 0)
    (hra : (e.cpu.reg 1#5).toNat % 2 = 0)
    (k : Nat) (hk : k + 1 ≤ blobScheduleMax)
    (ih : ∀ m_s : SailMachine, ∀ s : CPU,
      StateAgrees canRead m_s s → ScalarBoard m_s → Placed e.base s →
      s.pc = e.base + BitVec.ofNat 64 0x0a → (∀ p, s.mem p = m p) →
      s.reg 1#5 = e.cpu.reg 1#5 → s.reg 2#5 = e.cpu.reg 2#5 →
      s.reg 11#5 = addr a.config → s.reg 12#5 = addr a.out →
      s.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) →
      s.reg 14#5 = BitVec.ofNat 64 k →
      s.reg 15#5 = addr (a.config + blobScheduleOffset) →
      (∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ m' f evs, StableWalk canRead m_s s m' f evs ∧
        evs.length = loopSteps m a k ∧ ScalarBoard m' ∧ evs.map Event.pc = loopPCs e.base m a k ∧
        (f.reg 10#5).toNat = Status.OK ∧
        Returned e ⟨m', f⟩ ∧
        HoldsU64 f.mem a.out (scanSchedule m a.config (u64At m a.epoch) k).1 ∧
        HoldsU64 f.mem (a.out + 8) (scanSchedule m a.config (u64At m a.epoch) k).2 ∧
        (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
        evs.flatMap Event.accesses = loopAccesses m a k ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5))
    (m_s : SailMachine) (s : CPU)
    (hagree : StateAgrees canRead m_s s) (hboard : ScalarBoard m_s)
    (hplaced : Placed e.base s) (hpc : s.pc = e.base + BitVec.ofNat 64 0x0a)
    (hmem_m : ∀ p, s.mem p = m p)
    (hx1 : s.reg 1#5 = e.cpu.reg 1#5) (hx2 : s.reg 2#5 = e.cpu.reg 2#5)
    (hx11 : s.reg 11#5 = addr a.config) (hx12 : s.reg 12#5 = addr a.out)
    (hx13 : s.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch))
    (hx14 : s.reg 14#5 = BitVec.ofNat 64 (k + 1))
    (hx15 : s.reg 15#5 = addr (a.config + blobScheduleOffset))
    (hsaved : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m' f evs, StableWalk canRead m_s s m' f evs ∧
      evs.length = loopSteps m a (k + 1) ∧ ScalarBoard m' ∧ evs.map Event.pc = loopPCs e.base m a (k + 1) ∧
      (f.reg 10#5).toNat = Status.OK ∧
      Returned e ⟨m', f⟩ ∧
      HoldsU64 f.mem a.out (scanSchedule m a.config (u64At m a.epoch) (k + 1)).1 ∧
      HoldsU64 f.mem (a.out + 8) (scanSchedule m a.config (u64At m a.epoch) (k + 1)).2 ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      evs.flatMap Event.accesses = loopAccesses m a (k + 1) ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) := by
  unfold blobScheduleMax at hk
  have hfit_lim : Fits (a.config + blobScheduleOffset + 16 * k + 8) 8 := by
    unfold Fits configSize blobScheduleOffset at *; omega
  have haddr_lim : addr (a.config + blobScheduleOffset + 16 * k) + 8#64 =
      addr (a.config + blobScheduleOffset + 16 * k + 8) :=
    addr_add_nat (a.config + blobScheduleOffset + 16 * k) 8 (by unfold Fits configSize blobScheduleOffset at *; omega)
  have hal_lim : (addr (a.config + blobScheduleOffset + 16 * k + 8)).toNat % 8 = 0 := by
    simp [addr, Lantern.Reference.addr, blobScheduleOffset, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits configSize at *; omega : a.config + 408 + 16 * k + 8 < 2 ^ 64)]; omega
  have hr_lim := hrd_cfg (blobScheduleOffset + 16 * k + 8) (by unfold configSize blobScheduleOffset; omega)

  obtain ⟨m5, s5, evs5, hwalk5, hlen5, pcs5, hacc5, hev5, hag5, hb5, hpl5, hs5_pc, hs5_mem_m,
    hs5_x1, hs5_x2, hs5_x11, hs5_x12, hs5_x13, hs5_x14, hs5_x15, hs5_x16, hs5_x5, hs5_saved⟩ :=
    eval_loop_succ_head e m a hImgRead hfit_c hrd_cfg hal_c k hk m_s s hagree hboard hplaced hpc hmem_m
      hx1 hx2 hx11 hx12 hx13 hx14 hx15 hsaved

  let s6 := cpuStep s5 i18
  obtain ⟨m6, hm6, hb6, hag6⟩ := step_18 m5 s5 e.base hag5 hb5 hpl5 hImgRead hs5_pc
  have hs6_regs : ∀ r, s6.reg r = s5.reg r := fun r => by simp only [s6, cpuStep, CPU.reg]
  have hs6_x1 : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_regs]; exact hs5_x1
  have hs6_x2 : s6.reg 2#5 = e.cpu.reg 2#5 := by rw [hs6_regs]; exact hs5_x2
  have hs6_x11 : s6.reg 11#5 = addr a.config := by rw [hs6_regs]; exact hs5_x11
  have hs6_x12 : s6.reg 12#5 = addr a.out := by rw [hs6_regs]; exact hs5_x12
  have hs6_x13 : s6.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs6_regs]; exact hs5_x13
  have hs6_x14 : s6.reg 14#5 = BitVec.ofNat 64 k := by rw [hs6_regs]; exact hs5_x14
  have hs6_x15 : s6.reg 15#5 = addr (a.config + blobScheduleOffset) := by rw [hs6_regs]; exact hs5_x15
  have hs6_x16 : s6.reg 16#5 = addr (a.config + blobScheduleOffset + 16 * k) := by rw [hs6_regs]; exact hs5_x16
  have hs6_x5 : s6.reg 5#5 = BitVec.ofNat 64 (blobEntryEpoch m a.config k) := by rw [hs6_regs]; exact hs5_x5
  have hs6_saved : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    rw [hs6_regs]; exact hs5_saved r hr
  have hs6_mem_m : ∀ p, s6.mem p = m p := hs5_mem_m
  have hpl6 : Placed e.base s6 := ⟨hpl5.1, hpl5.2.1, hpl5.2.2⟩
  have hbltu_iff : (s5.reg 13#5).toNat < (s5.reg 5#5).toNat ↔ ¬(blobEntryEpoch m a.config k ≤ u64At m a.epoch) := by
    have hlt_ep : blobEntryEpoch m a.config k < 2 ^ 64 := SailData.Mem.u64At_lt m _
    rw [hs5_x13, hs5_x5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (SailData.Mem.u64At_lt m _), Nat.mod_eq_of_lt hlt_ep]
    omega

  by_cases hcond : blobEntryEpoch m a.config k ≤ u64At m a.epoch
  · have hnot_lt : ¬((s5.reg 13#5).toNat < (s5.reg 5#5).toNat) := fun h => (hbltu_iff.mp h) hcond
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x1c := by
      simp only [s6, cpuStep, hnot_lt, ↓reduceIte, cpuAdvance_pc, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨m', f, evs_hit, hwalk_hit, hlen_hit, board, pc_hit, hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, hacc_hit, hev_hit⟩ :=
      eval_loop_succ_hit e m a hImgRead hfit_o hdataApart hwr0 hwr8 hal_o hra k hfit_lim haddr_lim hal_lim hr_lim
        m6 s6 hag6 hb6 hpl6 hs6_pc hs6_mem_m hs6_x1 hs6_x2 hs6_x12 hs6_x16 hs6_x5 hs6_saved
    have hscan : scanSchedule m a.config (u64At m a.epoch) (k + 1) =
        (blobEntryEpoch m a.config k, blobEntryLimit m a.config k) := by
      simp only [scanSchedule, hcond, ↓reduceIte]
    rw [hscan]
    let evs := evs5 ++ (⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i18, none⟩ :: evs_hit)
    have hwalk : StableWalk canRead m_s s m' f evs :=
      hwalk5 m' f _ (StableWalk.step (by rfl) hm6 rfl hag6 hwalk_hit)
    refine ⟨m', f, evs, hwalk, by simp [evs, hlen5, hlen_hit, loopSteps, hcond], board, by simp only [evs,List.map_append,pcs5,List.map_cons,List.map_nil,List.cons_append,List.nil_append,pc_hit,hs5_pc,addrAt,loopPCs,hcond,↓reduceIte], hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, ?_, ?_⟩
    · simp only [evs, List.flatMap_append, List.flatMap_cons, hacc5, hacc_hit, loopAccesses, hcond, ↓reduceIte]
      simp [dataAccessesAt]
    · intro ev hev
      simp only [evs, List.mem_append, List.mem_cons] at hev
      rcases hev with h5 | rfl | hev
      · exact hev5 ev h5
      · exact ⟨rfl, hs5_x2⟩
      · exact hev_hit ev hev
  · have hlt : (s5.reg 13#5).toNat < (s5.reg 5#5).toNat := hbltu_iff.mpr hcond
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 0x0a := by
      simp only [s6, cpuStep, hlt, ↓reduceIte, hs5_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    obtain ⟨m', f, evs_rec, hwalk_rec, hlen_rec, board, pc_rec, hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, hacc_rec, hev_rec⟩ :=
      ih m6 s6 hag6 hb6 hpl6 hs6_pc hs6_mem_m
        hs6_x1 hs6_x2 hs6_x11 hs6_x12 hs6_x13 hs6_x14 hs6_x15 hs6_saved
    have hscan : scanSchedule m a.config (u64At m a.epoch) (k + 1) =
        scanSchedule m a.config (u64At m a.epoch) k := by
      simp only [scanSchedule, hcond, ↓reduceIte]
    rw [hscan]
    let evs := evs5 ++ (⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i18, none⟩ :: evs_rec)
    have hwalk : StableWalk canRead m_s s m' f evs :=
      hwalk5 m' f _ (StableWalk.step (by rfl) hm6 rfl hag6 hwalk_rec)
    refine ⟨m', f, evs, hwalk, by simp [evs, hlen5, hlen_rec, loopSteps, hcond]; omega, board, by simp only [evs,List.map_append,pcs5,List.map_cons,List.map_nil,List.cons_append,List.nil_append,pc_rec,hs5_pc,addrAt,loopPCs,hcond,↓reduceIte], hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, ?_, ?_⟩
    · simp only [evs, List.flatMap_append, List.flatMap_cons, hacc5, hacc_rec, loopAccesses, hcond, ↓reduceIte]
      simp [dataAccessesAt]
    · intro ev hev
      simp only [evs, List.mem_append, List.mem_cons] at hev
      rcases hev with h5 | rfl | hev
      · exact hev5 ev h5
      · exact ⟨rfl, hs5_x2⟩
      · exact hev_rec ev hev

private theorem eval_loop {canRead : Addr → Nat → Bool}
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImgRead : ∀ p, Within e.base.toNat 64 p → canRead p 1 = true)
    (hfit_c : Fits a.config configSize) (hfit_o : Fits a.out 16)
    (hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat 64 p)
    (hwr0 : RAMWindow (addr a.out) 8) (hwr8 : RAMWindow (addr (a.out + 8)) 8)
    (hrd_cfg : ∀ off, off + 8 ≤ configSize → RAMWindow (addr (a.config + off)) 8 ∧ canReadSpan canRead (addr (a.config + off)) 8 = true)
    (hal_c : a.config % 8 = 0) (hal_o : a.out % 8 = 0)
    (hra : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ k, k ≤ blobScheduleMax → ∀ m_s : SailMachine, ∀ s : CPU,
      StateAgrees canRead m_s s →
      ScalarBoard m_s →
      Placed e.base s →
      s.pc = e.base + BitVec.ofNat 64 0x0a →
      (∀ p, s.mem p = m p) →
      s.reg 1#5 = e.cpu.reg 1#5 →
      s.reg 2#5 = e.cpu.reg 2#5 →
      s.reg 11#5 = addr a.config →
      s.reg 12#5 = addr a.out →
      s.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) →
      s.reg 14#5 = BitVec.ofNat 64 k →
      s.reg 15#5 = addr (a.config + blobScheduleOffset) →
      (∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ m' f evs, StableWalk canRead m_s s m' f evs ∧
        evs.length = loopSteps m a k ∧ ScalarBoard m' ∧ evs.map Event.pc = loopPCs e.base m a k ∧
        (f.reg 10#5).toNat = Status.OK ∧
        Returned e ⟨m', f⟩ ∧
        HoldsU64 f.mem a.out (scanSchedule m a.config (u64At m a.epoch) k).1 ∧
        HoldsU64 f.mem (a.out + 8) (scanSchedule m a.config (u64At m a.epoch) k).2 ∧
        (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
        evs.flatMap Event.accesses = loopAccesses m a k ∧
        (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5)
  | 0, _, m_s, s, hagree, hboard, hplaced, hpc, hmem_m, hx1, hx2, hx11, hx12, hx13, hx14, hx15, hsaved =>
      eval_loop_zero e m a hImgRead hfit_c hfit_o hdataApart hwr0 hwr8 hrd_cfg hal_c hal_o hra
        m_s s hagree hboard hplaced hpc hmem_m hx1 hx2 hx11 hx12 hx13 hx14 hx15 hsaved
  | k + 1, hk, m_s, s, hagree, hboard, hplaced, hpc, hmem_m, hx1, hx2, hx11, hx12, hx13, hx14, hx15, hsaved =>
      eval_loop_succ e m a hImgRead hfit_c hfit_o hdataApart hwr0 hwr8 hrd_cfg hal_c hal_o hra
        k hk
        (eval_loop e m a hImgRead hfit_c hfit_o hdataApart hwr0 hwr8 hrd_cfg hal_c hal_o hra k (by omega))
        m_s s hagree hboard hplaced hpc hmem_m hx1 hx2 hx11 hx12 hx13 hx14 hx15 hsaved

/-! ### Top-Level Entry Simulation & Contract Theorems -/

theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (him : HasImage e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ m' f evs, e.execRun e.sail e.cpu m' f evs ∧
      evs.length = 3 + loopSteps m a (blobScheduleCount m a.config) ∧ ScalarBoard m' ∧ evs.map Event.pc = pcs e.base m a ∧
      evs.length ≤ stepBound m a ∧
      (f.reg 10#5).toNat = Status.OK ∧
      HoldsU64 f.mem a.out (scanSchedule m a.config (u64At m a.epoch) (blobScheduleCount m a.config)).1 ∧
      HoldsU64 f.mem (a.out + 8) (scanSchedule m a.config (u64At m a.epoch) (blobScheduleCount m a.config)).2 ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.epoch, 8⟩, ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] ++
        loopAccesses m a (blobScheduleCount m a.config) ∧
      (∀ ev ∈ evs, ev.target = none ∧ ev.sp = e.cpu.reg 2#5) ∧
      Returned e ⟨m', f⟩ ∧ SystemRegistersAgree e.sail m' := by
  have ⟨hal_e, hfit_e, hal_c, hfit_c, hal_o, hfit_o, _, _, hcnt, _hasc⟩ := hent
  obtain ⟨htb, hoff, hview, hboard0, hplaced0, hImgRead0, hRamW, hexec⟩ := him
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := by have h := hadm.view; rwa [hview] at h
  have hboard : ScalarBoard e.sail := by have h := hadm.board; rwa [hboard0] at h
  have hplaced : Placed e.base e.cpu := by have h := hadm.placed; rwa [hplaced0] at h
  have hImgRead : ∀ p, Within e.base.toNat 64 p → e.canRead p 1 = true := by have h := hadm.imageRead; rwa [hImgRead0] at h
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hoff]
  have hmem_m : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hx10 : e.cpu.reg 10#5 = addr a.epoch := by
    simpa [argsList, GetBlobParameters.argsList] using hadm.argRegs 0 (by simp [argsList, GetBlobParameters.argsList])
  have hx11 : e.cpu.reg 11#5 = addr a.config := by
    simpa [argsList, GetBlobParameters.argsList] using hadm.argRegs 1 (by simp [argsList, GetBlobParameters.argsList])
  have hx12 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList, GetBlobParameters.argsList] using hadm.argRegs 2 (by simp [argsList, GetBlobParameters.argsList])
  have hra : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  have hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat 64 p := fun p hw hi =>
    hadm.dataApart p hw (by unfold Contract.image; rw [htb]; exact hi)

  have hram_of_canReadSpan : ∀ {p : Addr} {n : Nat}, 0 < n → p.toNat + n ≤ 2 ^ 64 →
      canReadSpan e.canRead p n = true → RAMWindow p n := by
    intro p n hn hnw hc
    have hj : ∀ j < n, e.canRead (p + BitVec.ofNat 64 j) 1 = true := by
      clear hnw
      induction n generalizing p with
      | zero => omega
      | succ n ih =>
        intro j hj
        simp only [canReadSpan, Bool.and_eq_true] at hc
        cases j with
        | zero => simpa using hc.1
        | succ j =>
          rw [Nat.add_comm j 1, BitVec.ofNat_add, ← BitVec.add_assoc]
          exact ih (by omega) hc.2 j (by omega)
    have w0 := hRamW (p + 0#64) (hj 0 hn)
    have wL := hRamW (p + BitVec.ofNat 64 (n - 1)) (hj (n - 1) (by omega))
    rw [BitVec.add_zero] at w0
    have hL : (p + BitVec.ofNat 64 (n - 1)).toNat = p.toNat + (n - 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold RAMWindow at w0 wL ⊢; rw [hL] at wL; omega

  have hmapE : canReadSpan e.canRead (addr a.epoch) 8 = true := by
    apply canReadSpan_of 8
    intro j hj
    rw [addr_add_nat a.epoch j (by unfold Fits at *; omega)]
    exact hadm.readPerm _ (Or.inl (by
      unfold Within; simp only [Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]; omega))
  have hwinE : RAMWindow (addr a.epoch) 8 :=
    hram_of_canReadSpan (by decide) (by
      unfold Fits at *; simp only [Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hmapE
  have halE' : (addr a.epoch).toNat % 8 = 0 := by
    unfold Fits at hfit_e
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.epoch < 2 ^ 64)]
    exact hal_e

  have hrd_cfg : ∀ off, off + 8 ≤ configSize →
      RAMWindow (addr (a.config + off)) 8 ∧ canReadSpan e.canRead (addr (a.config + off)) 8 = true := by
    intro off hoff_c
    have hmap : canReadSpan e.canRead (addr (a.config + off)) 8 = true := by
      apply canReadSpan_of 8
      intro j hj
      rw [addr_add_nat (a.config + off) j (by unfold Fits configSize at *; omega)]
      exact hadm.readPerm _ (Or.inr (by
        unfold Within
        simp only [Lantern.Reference.addr, BitVec.toNat_ofNat]
        unfold Fits configSize at *
        rw [Nat.mod_eq_of_lt (by omega)]
        omega))
    have hwin : RAMWindow (addr (a.config + off)) 8 :=
      hram_of_canReadSpan (by decide) (by
        unfold Fits configSize at *; simp only [Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hmap
    exact ⟨hwin, hmap⟩

  have hfit_o0 : Fits a.out 8 := by unfold Fits at *; omega
  have hfit_o8 : Fits (a.out + 8) 8 := by unfold Fits at *; omega
  have hmap_o0 : canReadSpan e.canRead (addr a.out) 8 = true := by
    apply canReadSpan_of 8; intro j hj
    rw [addr_add_nat a.out j (by unfold Fits at *; omega)]
    exact (hadm.writePerm _ (by
      unfold spec GetBlobParameters.spec GetBlobParameters.writable Within; simp only [Lantern.Reference.addr]
      unfold Fits at *; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).1
  have hmap_o8 : canReadSpan e.canRead (addr (a.out + 8)) 8 = true := by
    apply canReadSpan_of 8; intro j hj
    rw [addr_add_nat (a.out + 8) j (by unfold Fits at *; omega)]
    exact (hadm.writePerm _ (by
      unfold spec GetBlobParameters.spec GetBlobParameters.writable Within; simp only [Lantern.Reference.addr]
      unfold Fits at *; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).1
  have hwr0 : RAMWindow (addr a.out) 8 :=
    hram_of_canReadSpan (by decide) (by
      unfold Fits at *; simp only [Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hmap_o0
  have hwr8 : RAMWindow (addr (a.out + 8)) 8 :=
    hram_of_canReadSpan (by decide) (by
      unfold Fits at *; simp only [Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hmap_o8

  let s1 := cpuStep e.cpu i00
  have hs1_eq : s1 = cpuPut (cpuAdvance e.cpu 2) 13#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5)) := rfl
  obtain ⟨m1, hm1, hb1, hag1⟩ := step_00 e.sail e.cpu e.base hagree0 hboard hplaced hImgRead hpc0
    (by simpa [hx10] using hwinE) (by simpa [hx10] using halE') (by simpa [hx10] using hmapE)
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 0x02 := by
    simp only [s1, cpuStep, cpuPut_pc, cpuAdvance_pc, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl1 : Placed e.base s1 := ⟨hplaced.1, hplaced.2.1, fun i hi => by
    change (cpuPut (cpuAdvance e.cpu 2) 13#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hplaced.2.2 i hi⟩
  have hs1_x2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]
  have hs1_x11 : s1.reg 11#5 = addr a.config := by
    rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hx11
  have hs1_x13 : s1.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    change (cpuPut (cpuAdvance e.cpu 2) 13#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5))).reg 13#5 = _
    rw [cpuPut_reg]; simp
    change read64Mem e.cpu.mem (e.cpu.reg 10#5) = _
    rw [hx10, show e.cpu.mem = m from funext hmem_m]
    exact read64Mem_eq_ofNat_u64At m _ hfit_e

  have hfit_cnt : Fits (a.config + blobScheduleCountOffset) 8 := by unfold Fits configSize blobScheduleCountOffset at *; omega
  have haddr_cnt : addr a.config + 0x190#64 = addr (a.config + blobScheduleCountOffset) :=
    addr_add_nat a.config blobScheduleCountOffset (by unfold Fits configSize blobScheduleCountOffset at *; omega)
  have hal_cnt : (addr (a.config + blobScheduleCountOffset)).toNat % 8 = 0 := by
    simp [addr, Lantern.Reference.addr, blobScheduleCountOffset, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits configSize at *; omega : a.config + 400 < 2 ^ 64)]; omega
  have hrcnt := hrd_cfg blobScheduleCountOffset (by unfold configSize blobScheduleCountOffset; omega)
  have haddr_sched : addr a.config + 0x198#64 = addr (a.config + blobScheduleOffset) :=
    addr_add_nat a.config blobScheduleOffset (by unfold Fits configSize blobScheduleOffset at *; omega)

  have hse190 : (0x190#12 : BitVec 12).signExtend 64 = 0x190#64 := by decide
  let s2 := cpuStep s1 i02
  have hs2_eq : s2 = cpuPut (cpuAdvance s1 4) 14#5 (read64Mem s1.mem (s1.reg 11#5 + (0x190#12 : BitVec 12).signExtend 64)) := rfl
  obtain ⟨m2, hm2, hb2, hag2⟩ := step_load8_base m1 s1 e.base 0x02 (by decide) (by decide)
    0x190#12 11#5 14#5 i02 rfl 0x1905b703#32 lw_02 nrvc_02 (dec_02 m1 hb1)
    hag1 hb1 hpl1 hImgRead hs1_pc
    (by rw [hs1_x11, hse190, haddr_cnt]; exact hrcnt.1)
    (by rw [hs1_x11, hse190, haddr_cnt]; exact hal_cnt)
    (by rw [hs1_x11, hse190, haddr_cnt]; exact hrcnt.2)
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 0x06 := by
    simp only [s2, cpuStep, cpuPut_pc, cpuAdvance_pc, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl2 : Placed e.base s2 := ⟨hpl1.1, hpl1.2.1, fun i hi => by
    change (cpuPut (cpuAdvance s1 4) 14#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl1.2.2 i hi⟩
  have hs1_mem_m : s1.mem = m := funext hmem_m
  have hs2_x14 : s2.reg 14#5 = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs2_eq, cpuPut_reg]; simp only [↓reduceIte]
    rw [hs1_x11, hse190, haddr_cnt, hs1_mem_m]
    exact read64Mem_eq_ofNat_u64At m _ hfit_cnt

  have hs2_x2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs1_x2
  let s3 := cpuStep s2 i06
  have hs3_eq : s3 = cpuPut (cpuAdvance s2 4) 15#5 (s2.reg 11#5 + (0x198#12 : BitVec 12).signExtend 64) := rfl
  obtain ⟨m3, hm3, hb3, hag3⟩ := step_06 m2 s2 e.base hag2 hb2 hpl2 hImgRead hs2_pc
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 0x0a := by
    simp only [s3, cpuStep, cpuPut_pc, cpuAdvance_pc, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpl3 : Placed e.base s3 := ⟨hpl2.1, hpl2.2.1, fun i hi => by
    change (cpuPut (cpuAdvance s2 4) 15#5 _).mem _ = _; simp only [cpuPut_mem, cpuAdvance_mem]; exact hpl2.2.2 i hi⟩
  have hs3_mem_m : ∀ p, s3.mem p = m p := hmem_m
  have hs3_x1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]
  have hs3_x2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs2_x2
  have hs3_x11 : s3.reg 11#5 = addr a.config := by
    rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs1_x11
  have hs3_x12 : s3.reg 12#5 = addr a.out := by
    rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs1_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hx12
  have hs3_x13 : s3.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg, hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs1_x13
  have hs3_x14 : s3.reg 14#5 = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs2_x14
  have hs3_x15 : s3.reg 15#5 = addr (a.config + blobScheduleOffset) := by
    rw [hs3_eq, cpuPut_reg]
    have hse198 : (0x198#12 : BitVec 12).signExtend 64 = 0x198#64 := by decide
    have hs2_x11 : s2.reg 11#5 = addr a.config := by
      rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (by decide), cpuAdvance_reg]; exact hs1_x11
    have h15 : (15#5 : Reg) ≠ 0#5 := by decide
    rw [hse198, hs2_x11, haddr_sched]
    simp [h15]
  have hs3_saved : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    rw [hs3_eq, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne r hr 15#5 (by decide)), cpuAdvance_reg]
    rw [hs2_eq, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne r hr 14#5 (by decide)), cpuAdvance_reg]
    rw [hs1_eq, cpuPut_reg_ne _ _ _ _ (lp64dPreserved_ne r hr 13#5 (by decide)), cpuAdvance_reg]

  obtain ⟨m', f, evs_lp, hwalk_lp, hlen_lp, board, pc_lp, hf_ok, hf_ret, hf_ho0, hf_ho8, hf_nw, hacc_lp, hev_lp⟩ :=
    eval_loop e m a hImgRead hfit_c hfit_o hdataApart hwr0 hwr8 hrd_cfg hal_c hal_o hra
      (blobScheduleCount m a.config) hcnt m3 s3 hag3 hb3 hpl3 hs3_pc hs3_mem_m
      hs3_x1 hs3_x2 hs3_x11 hs3_x12 hs3_x13 hs3_x14 hs3_x15 hs3_saved

  let evs :=
    [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i02, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i06, none⟩] ++ evs_lp
  have hwalk : StableWalk e.canRead e.sail e.cpu m' f evs :=
    StableWalk.step (by rfl) hm1 rfl hag1
      (StableWalk.step (by rfl) hm2 rfl hag2
        (StableWalk.step (by rfl) hm3 rfl hag3 hwalk_lp))
  have hwalk' : e.execRun e.sail e.cpu m' f evs := hexec ▸ hwalk.1
  have hle : evs.length ≤ stepBound m a := by
    have := loopSteps_le m a (blobScheduleCount m a.config)
    unfold blobScheduleMax at hcnt
    simp only [evs, List.length_append, List.length_cons, List.length_nil, hlen_lp, stepBound]
    omega
  refine ⟨m', f, evs, hwalk', by simp [evs, hlen_lp]; omega, board, by simp only [evs,List.map_append,List.map_cons,List.map_nil,hpc0,hs1_pc,hs2_pc,pc_lp,pcs,addrAt], hle, hf_ok, hf_ho0, hf_ho8, hf_nw, ?_, ?_, hf_ret,hwalk.2⟩
  · simp only [evs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc_lp]
    simp [dataAccessesAt, hx10, hs1_x11, haddr_cnt]
  · intro ev hev
    simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl) | hev
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, hs1_x2⟩
    · exact ⟨rfl, hs2_x2⟩
    · exact hev_lp ev hev

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent hadm
  have ⟨_, hfit_e, _, hfit_c, _, hfit_o, _, _, _, hasc⟩ := hent
  have hfix := hadm.1
  obtain ⟨m', f, evs, hwalk, _, _, _, hbound, hf_ok, hf_ho0, hf_ho8, hf_nw, hacc_tot, hcalls_sp, hf_ret, _⟩ :=
    eval_fn e m a hent hfix hadm.2
  have hexec_eq : e.execRun = SailWalk e.canRead := hfix.2.2.2.2.2.2.2
  have hres : spec.result m a (Contract.project e f evs).status (Contract.project e f evs).after := by
    dsimp only [spec, GetBlobParameters.spec, Contract.project]
    rw [result_iff_scan hasc]
    exact ⟨hf_ok, hf_ho0, hf_ho8⟩
  have haddr_within : ∀ (base off sz : Nat) (p : Address),
      Fits base sz → off + 8 ≤ sz →
      (∃ j < 8, p = addr (base + off) + BitVec.ofNat 64 j) →
      Within base sz p := by
    intro base off sz p hfit hoff ⟨j, hj, hp⟩
    subst hp
    rw [addr_add_nat (base + off) j (by unfold Fits at *; omega)]
    unfold Within
    simp only [Lantern.Reference.addr, BitVec.toNat_ofNat]
    unfold Fits at *
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hwrites : ∀ p, p ∈ Contract.dataBytes e true evs → spec.writable m a p := by
    intro p hp
    dsimp only [Contract.dataBytes] at hp
    simp only [List.mem_filter, List.mem_flatMap, hacc_tot, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, Bool.beq_eq_decide_eq, decide_eq_true_eq] at hp
    obtain ⟨⟨acc, ⟨hmem_acc, hwr⟩, hp_acc⟩, _⟩ := hp
    rcases hmem_acc with (rfl | rfl) | hlp
    · simp at hwr
    · simp at hwr
    · suffices h : ∀ k, k ≤ blobScheduleCount m a.config →
          ∀ acc ∈ loopAccesses m a k, acc.write = true → p ∈ acc.addresses → spec.writable m a p by
        exact h _ (Nat.le_refl _) acc hlp hwr hp_acc
      intro k hk acc ha hw hp_a
      induction k with
      | zero =>
        simp only [loopAccesses, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · simp at hw
        · simp at hw
        · exact haddr_within a.out 0 16 p hfit_o (by omega) (by
            unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
            obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, by simp⟩)
        · exact haddr_within a.out 8 16 p hfit_o (by omega) (by
            unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
            obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, rfl⟩)
      | succ k ih =>
        unfold loopAccesses at ha; split at ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · simp at hw
          · simp at hw
          · exact haddr_within a.out 0 16 p hfit_o (by omega) (by
              unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
              obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, by simp⟩)
          · exact haddr_within a.out 8 16 p hfit_o (by omega) (by
              unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
              obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, rfl⟩)
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | hrest
          · simp at hw
          · exact ih (by omega) hrest
  have hreads : ∀ p, p ∈ Contract.dataBytes e false evs → spec.readable m a p := by
    intro p hp
    dsimp only [Contract.dataBytes] at hp
    simp only [List.mem_filter, List.mem_flatMap, hacc_tot, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, Bool.beq_eq_decide_eq, decide_eq_true_eq] at hp
    obtain ⟨⟨acc, ⟨hmem_acc, hwr⟩, hp_acc⟩, _⟩ := hp
    rcases hmem_acc with (rfl | rfl) | hlp
    · left
      exact haddr_within a.epoch 0 8 p hfit_e (by omega) (by
        unfold DataAccess.addresses at hp_acc; simp only [List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc; exact ⟨j, hj, by simp⟩)
    · right
      exact haddr_within a.config blobScheduleCountOffset configSize p hfit_c
        (by unfold blobScheduleCountOffset configSize; omega) (by
        unfold DataAccess.addresses at hp_acc; simp only [List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc; exact ⟨j, hj, rfl⟩)
    · suffices h : ∀ k, k ≤ blobScheduleCount m a.config →
          ∀ acc ∈ loopAccesses m a k, acc.write = false → p ∈ acc.addresses → spec.readable m a p by
        exact h _ (Nat.le_refl _) acc hlp hwr hp_acc
      intro k hk acc ha hw hp_a
      induction k with
      | zero =>
        simp only [loopAccesses, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · right
          exact haddr_within a.config electraForkEpochOffset configSize p hfit_c
            (by unfold electraForkEpochOffset configSize; omega) (by
            unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
            obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, rfl⟩)
        · right
          exact haddr_within a.config maxBlobsPerBlockElectraOffset configSize p hfit_c
            (by unfold maxBlobsPerBlockElectraOffset configSize; omega) (by
            unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
            obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, rfl⟩)
        · simp at hw
        · simp at hw
      | succ k ih =>
        have hk_max : k + 1 ≤ blobScheduleMax := by have := hent.2.2.2.2.2.2.2.2.1; omega
        unfold loopAccesses at ha; split at ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · right
            exact haddr_within a.config (blobScheduleOffset + 16 * k) configSize p hfit_c
              (by unfold blobScheduleOffset blobScheduleMax configSize at *; omega) (by
              unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
              obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, by rw [Nat.add_assoc]⟩)
          · right
            exact haddr_within a.config (blobScheduleOffset + 16 * k + 8) configSize p hfit_c
              (by unfold blobScheduleOffset blobScheduleMax configSize at *; omega) (by
              unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
              obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, by simp only [Nat.add_assoc]⟩)
          · simp at hw
          · simp at hw
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | hrest
          · right
            exact haddr_within a.config (blobScheduleOffset + 16 * k) configSize p hfit_c
              (by unfold blobScheduleOffset blobScheduleMax configSize at *; omega) (by
              unfold DataAccess.addresses at hp_a; simp only [List.mem_map, List.mem_range] at hp_a
              obtain ⟨j, hj, rfl⟩ := hp_a; exact ⟨j, hj, by rw [Nat.add_assoc]⟩)
          · exact ih (by omega) hrest
  have hcalls_nil : Contract.calls e evs = [] := by
    dsimp only [Contract.calls]
    rw [List.filterMap_eq_nil_iff]
    intro ev hev; simp [(hcalls_sp ev hev).1]
  have hstk_zero : Contract.stackUse e evs = 0 :=
    stackUse_eq_zero_of_sp e evs (fun ev hev => (hcalls_sp ev hev).2)
  refine ⟨⟨⟨m', f⟩, Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj'⟩
  rw [hexec_eq] at hwalk hw'
  obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
  rw [hproj', ← hcpu]
  refine ⟨{
    result := hres
    writes := fun p hp => Or.inl (hwrites p hp)
    reads := fun p hp => Or.inl (hreads p hp)
    unchanged := fun p hnw_p _ _ => hf_nw p hnw_p
    rollback := fun hne _ _ => by exfalso; exact hne hres.1
    noFailedEffects := fun _ => rfl
    calls := fun c hc => by dsimp only [Contract.project] at hc; rw [hcalls_nil] at hc; simp at hc
    stack := by
      dsimp only [spec, GetBlobParameters.spec, stackBytes, Contract.project]
      rw [hstk_zero]
      exact Nat.zero_le _
    steps := by dsimp only [Contract.project]; exact hbound
    effects := rfl
  }, ?_⟩
  rcases f' with ⟨fSail', fCpu'⟩; dsimp at hcpu; subst hcpu; exact hf_ret

private theorem readLE_agree (m₁ m₂ : Lantern.Reference.Memory) (p : Nat) :
    ∀ w, (∀ i, i < w → byteAt m₁ (p + i) = byteAt m₂ (p + i)) →
      readLE m₁ p w = readLE m₂ p w
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 : byteAt m₁ p = byteAt m₂ p := by simpa using h 0 (by omega)
    have htail : readLE m₁ (p + 1) w = readLE m₂ (p + 1) w :=
      readLE_agree m₁ m₂ (p + 1) w fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show p + (i + 1) = p + 1 + i by omega] at this
    rw [h0, htail]

private theorem u64At_eq_of_readable {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (hagree : ∀ p, Within a 8 p → m₁ p = m₂ p) (hfit : Fits a 8) :
    u64At m₁ a = u64At m₂ a := by
  unfold u64At
  apply readLE_agree
  intro i hi
  unfold byteAt
  congr 1
  apply hagree
  unfold Within Fits at *
  simp only [Lantern.Reference.addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Contract.Env) (write : Bool)
    (evs₁ evs₂ : List Contract.Event)
    (hacc : evs₁.flatMap Contract.Event.accesses = evs₂.flatMap Contract.Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hbnd : e₁.bound = e₂.bound) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    Contract.dataBytes e₁ write evs₁ = Contract.dataBytes e₂ write evs₂ := by
  have himg : ∀ p, Contract.image e₁ p ↔ Contract.image e₂ p := fun p => by
    simp only [Contract.image, hbase, htb]
  have hstk : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := fun p => by
    simp only [Contract.stack, hsp, hbnd]
  unfold Contract.dataBytes
  rw [hacc]
  refine congrArg (List.filter · _) (funext fun p => ?_)
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
    decide_eq_decide.mpr (hstk p)
  have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
    decide_eq_decide.mpr (himg p)
  rw [hs, hi]

def controlExecution (e : Contract.Env) (f : Contract.Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ hadm₁ hadm₂ hpub hm_eq hex₁ hex₂
  rcases hadm₁ with ⟨hfix₁, hadm₁⟩
  rcases hadm₂ with ⟨hfix₂, hadm₂⟩
  rcases hex₁ with ⟨evs₁', hw₁', rfl⟩
  rcases hex₂ with ⟨evs₂', hw₂', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, _hra, hsp, _hreg⟩ := hpub
  have hexec₁ : e₁.execRun = SailWalk e₁.canRead := hfix₁.2.2.2.2.2.2.2
  have hexec₂ : e₂.execRun = SailWalk e₂.canRead := hfix₂.2.2.2.2.2.2.2
  rw [hexec₁] at hw₁'
  rw [hexec₂] at hw₂'
  obtain ⟨m₁', f₁', evs₁, hwalk₁, hlen₁, _, pc₁, _, _, _, _, _, hacc₁, hnil₁, _⟩ :=
    eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨m₂', f₂', evs₂, hwalk₂, hlen₂, _, pc₂, _, _, _, _, _, hacc₂, hnil₂, _⟩ :=
    eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  rw [hexec₁] at hwalk₁
  rw [hexec₂] at hwalk₂
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk₁ hw₁'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk₂ hw₂'
  have hfit_e : Fits a.epoch 8 := hent₁.2.1
  have hfit_c : Fits a.config configSize := hent₁.2.2.2.1
  have hep_eq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_readable (fun p hp => hm_eq p (Or.inl hp) False.elim) hfit_e
  have hcnt_eq : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config := by
    have hfit_cnt : Fits (a.config + blobScheduleCountOffset) 8 := by
      unfold Fits configSize blobScheduleCountOffset at *; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hm_eq p
      · right; unfold Within at hp ⊢; simp only [blobScheduleCountOffset, configSize] at *; omega
      · exact False.elim) hfit_cnt
  have hentry_eq : ∀ i, i < blobScheduleCount m₁ a.config →
      blobEntryEpoch m₁ a.config i = blobEntryEpoch m₂ a.config i := fun i hi => by
    have hcnt1 := hent₁.2.2.2.2.2.2.2.2.1
    have hfit_i : Fits (a.config + blobScheduleOffset + 16 * i) 8 := by
      unfold Fits configSize blobScheduleOffset blobScheduleMax at *; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hm_eq p
      · right; unfold Within at hp ⊢; simp only [blobScheduleOffset, blobScheduleMax, configSize] at *; omega
      · exact False.elim) hfit_i
  have eq : ∀ k, k ≤ blobScheduleCount m₁ a.config →
      loopPCs e₂.base m₁ a k = loopPCs e₂.base m₂ a k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [loopPCs,loopPCs,hentry_eq k hk,hep_eq,ih (by omega)]
  rw [pc₁,pc₂,pcs,pcs,hbase,eq _ (Nat.le_refl _),hcnt_eq]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ hadm₁ hadm₂ hpub hm_eq hex₁ hex₂
  rcases hadm₁ with ⟨hfix₁, hadm₁⟩
  rcases hadm₂ with ⟨hfix₂, hadm₂⟩
  rcases hex₁ with ⟨evs₁', hw₁', rfl⟩
  rcases hex₂ with ⟨evs₂', hw₂', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, _hra, hsp, _hreg⟩ := hpub
  have hexec₁ : e₁.execRun = SailWalk e₁.canRead := hfix₁.2.2.2.2.2.2.2
  have hexec₂ : e₂.execRun = SailWalk e₂.canRead := hfix₂.2.2.2.2.2.2.2
  rw [hexec₁] at hw₁'
  rw [hexec₂] at hw₂'
  obtain ⟨m₁', f₁', evs₁, hwalk₁, hlen₁, _, _, _, _, _, _, _, hacc₁, hnil₁, _⟩ :=
    eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨m₂', f₂', evs₂, hwalk₂, hlen₂, _, _, _, _, _, _, _, hacc₂, hnil₂, _⟩ :=
    eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  rw [hexec₁] at hwalk₁
  rw [hexec₂] at hwalk₂
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk₁ hw₁'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk₂ hw₂'
  have hfit_e : Fits a.epoch 8 := hent₁.2.1
  have hfit_c : Fits a.config configSize := hent₁.2.2.2.1
  have hep_eq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_readable (fun p hp => hm_eq p (Or.inl hp) False.elim) hfit_e
  have hcnt_eq : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config := by
    have hfit_cnt : Fits (a.config + blobScheduleCountOffset) 8 := by
      unfold Fits configSize blobScheduleCountOffset at *; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hm_eq p
      · right; unfold Within at hp ⊢; simp only [blobScheduleCountOffset, configSize] at *; omega
      · exact False.elim) hfit_cnt
  have hentry_eq : ∀ i, i < blobScheduleCount m₁ a.config →
      blobEntryEpoch m₁ a.config i = blobEntryEpoch m₂ a.config i := fun i hi => by
    have hcnt1 := hent₁.2.2.2.2.2.2.2.2.1
    have hfit_i : Fits (a.config + blobScheduleOffset + 16 * i) 8 := by
      unfold Fits configSize blobScheduleOffset blobScheduleMax at *; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hm_eq p
      · right; unfold Within at hp ⊢; simp only [blobScheduleOffset, blobScheduleMax, configSize] at *; omega
      · exact False.elim) hfit_i
  have hloop_eq : ∀ k, k ≤ blobScheduleCount m₁ a.config →
      loopAccesses m₁ a k = loopAccesses m₂ a k ∧ loopSteps m₁ a k = loopSteps m₂ a k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ k ihk =>
      intro hk
      have ih := ihk (by omega)
      have he_k := hentry_eq k hk
      simp only [loopAccesses, loopSteps, hep_eq, he_k]
      split
      · exact ⟨rfl, rfl⟩
      · rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
  have hlt := hloop_eq (blobScheduleCount m₁ a.config) (Nat.le_refl _)
  have hacc_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hacc₁, hacc₂, ← hcnt_eq, hlt.1]
  have hdb : ∀ b, Contract.dataBytes e₁ b evs₁ = Contract.dataBytes e₂ b evs₂ := fun b =>
    dataBytes_eq_of_accesses e₁ e₂ b evs₁ evs₂ hacc_eq hbase htb hsb hsp
  have hlen_eq : evs₁.length = evs₂.length := by
    rw [hlen₁, hlen₂, ← hcnt_eq, hlt.2]
  have hc₁ : Contract.calls e₁ evs₁ = [] := by
    dsimp only [Contract.calls]
    rw [List.filterMap_eq_nil_iff]
    intro ev hev; simp [(hnil₁ ev hev).1]
  have hc₂ : Contract.calls e₂ evs₂ = [] := by
    dsimp only [Contract.calls]
    rw [List.filterMap_eq_nil_iff]
    intro ev hev; simp [(hnil₂ ev hev).1]
  dsimp only [Contract.project]
  exact ⟨hdb false, hdb true, by rw [hc₁, hc₂], rfl, hlen_eq⟩

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80080000#64
private def wArgs : Args := ⟨0x80020000, 0x80030000, 0x80040000⟩

private def wRefMem : Lantern.Reference.Memory := fun a =>
  if 0x80001000 ≤ a.toNat ∧ a.toNat < 0x80001000 + 64 then
    linkedByte (a.toNat - 0x80001000)
  else 0#8

private def wRegFn : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => addr wArgs.epoch
  | 11#5 => addr wArgs.config
  | 12#5 => addr wArgs.out
  | _    => 0#64

private def wCPU : CPU :=
  { pc := wBase, regs := wRegFn, mem := wRefMem }

private def wCanRead (a : Addr) (n : Nat) : Bool :=
  n == 1 &&
  (((0x80001000 ≤ a.toNat && a.toNat < 0x80001000 + 64) ||
    (0x80020000 ≤ a.toNat && a.toNat < 0x80020000 + 8) ||
    (0x80030000 ≤ a.toNat && a.toNat < 0x80030000 + configSize)) ||
   (0x80040000 ≤ a.toNat && a.toNat < 0x80040000 + 16))

private def wCanWrite (a : Addr) (n : Nat) : Bool :=
  n == 1 && (0x80040000 ≤ a.toNat && a.toNat < 0x80040000 + 16)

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
    change (if base + n == k then some (linkedByte n)
      else (insertCode m base n).get? k) = _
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

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 64) 0x80020000 8) 0x80030000 configSize) 0x80040000 16

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((hCode | hE) | hC) | hO
  · have hMem : wRefMem p = linkedByte (p.toNat - 0x80001000) := by
      dsimp only [wRefMem]; simp [hCode]
    rw [hMem]
    have he : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
    have hc : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + configSize) := by
      dsimp [configSize]; omega
    have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 16) := by omega
    simp [hCode, he, hc, ho]
  · have hMem : wRefMem p = 0#8 := by
      have hR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 64) := by omega
      dsimp only [wRefMem]; simp [hR]
    rw [hMem]
    have hc : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + configSize) := by
      dsimp [configSize]; omega
    have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 16) := by omega
    simp [hE, hc, ho]
  · have hMem : wRefMem p = 0#8 := by
      have hR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 64) := by
        dsimp [configSize] at hC; omega
      dsimp only [wRefMem]; simp [hR]
    rw [hMem]
    have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 16) := by
      dsimp [configSize] at hC; omega
    simp [hC, ho]
  · have hMem : wRefMem p = 0#8 := by
      have hR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 64) := by omega
      dsimp only [wRefMem]; simp [hR]
    rw [hMem]
    simp [hO]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCPU
    base := wBase
    textBytes := 64
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCPU
    board := Board wBase wSail
    placed := Placed wBase wCPU
    imageRead := ∀ p, Within wBase.toNat 64 p → wCanRead p 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardW : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wCPU.mem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hBaseN : wBase.toNat = 0x80001000 := by decide
  have hPlacedW : Placed wBase wCPU := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have h1 : i < 2 ^ 64 := by omega
    have h2 : wBase.toNat + i < 2 ^ 64 := by rw [hBaseN]; omega
    simp only [wCPU, wRefMem, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
    rw [Nat.mod_eq_of_lt h2, hBaseN]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 64 := by omega
    simp only [hRange, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ p, Within wBase.toNat 64 p → wCanRead p 1 = true := by
    intro p hp
    unfold Within at hp
    rw [hBaseN] at hp
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl hp))
  have hHasImW : HasImage wEnv :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ((h | h) | h) | h <;> exact ⟨by omega, by dsimp [configSize] at *; omega⟩, rfl⟩
  have hcnt0 : blobScheduleCount wRefMem wArgs.config = 0 := by
    have hz : ∀ j < 8, byteAt wRefMem (0x80030000 + 400 + j) = (0 : UInt8) := fun j hj => by
      have hnot : ¬(0x80001000 ≤ (0x80030000 + 400 + j) % 2 ^ 64 ∧
          (0x80030000 + 400 + j) % 2 ^ 64 < 0x80001000 + 64) := by omega
      unfold byteAt wRefMem
      simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, hnot, ↓reduceIte]
      rfl
    change readLE wRefMem (0x80030000 + 400) 8 = 0
    have hrec : ∀ w off, off + w ≤ 8 → readLE wRefMem (0x80030000 + 400 + off) w = 0 := by
      intro w; induction w with
      | zero => intro _ _; rfl
      | succ w ihw =>
        intro off hoffw
        simp only [readLE]
        have h1 := hz off (by omega)
        have h2 := ihw (off + 1) (by omega)
        rw [show (0x80030000 : Nat) + 400 + off + 1 = 0x80030000 + 400 + (off + 1) from by omega, h1, h2]; simp
    exact hrec 8 0 (by omega)
  refine ⟨wEnv, wRefMem, wArgs, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
      by decide, by unfold Fits; decide, by unfold Apart; dsimp [wArgs]; omega,
      by unfold Apart configSize; dsimp [wArgs]; omega, ?_, ?_⟩
    · rw [hcnt0]; decide
    · intro i j hij hj; rw [hcnt0] at hj; omega
  · refine ⟨hHasImW, hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
      by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [argsList, GetBlobParameters.argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, GetBlobParameters.argsList, wArgs]
    · intro x hx
      simp only [argsList, GetBlobParameters.argsList, wArgs, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    · intro p hp; exfalso; simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp; omega
    · intro p hp hImg
      change writable wRefMem wArgs p at hp; unfold writable Within at hp; simp only [wArgs] at hp
      unfold image Within at hImg; simp only [wEnv] at hImg; rw [hBaseN] at hImg; omega
    · intro p hp; exfalso; simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp; omega
    · intro p hp
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      change readable wRefMem wArgs p at hp; unfold readable Within at hp; simp only [wArgs] at hp
      rcases hp with hb | hc
      · exact Or.inl (Or.inl (Or.inr hb))
      · exact Or.inl (Or.inr hc)
    · intro p hp
      change writable wRefMem wArgs p at hp; unfold writable Within at hp; simp only [wArgs] at hp
      refine ⟨?_, ?_⟩
      · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr hp
      · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact hp

end Witness

end Lantern.Proofs.RISCV64.lantern_get_blob_parameters

namespace Lantern.RISCV64.lantern_get_blob_parameters

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetBlobParameters.Args :=
  Lantern.Proofs.RISCV64.lantern_get_blob_parameters.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetBlobParameters.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_get_blob_parameters.stepBound

theorem equal :
    Lantern.Reference.GetBlobParameters.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_blob_parameters.equal

theorem publicTrace :
    Lantern.Reference.GetBlobParameters.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_blob_parameters.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetBlobParameters.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_blob_parameters.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBlobParameters.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBlobParameters.spec.entry m a → Lantern.Reference.GetBlobParameters.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBlobParameters.spec.readable m a p → ¬Lantern.Reference.GetBlobParameters.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.lantern_get_blob_parameters.controlExecution e f xs → Lantern.Proofs.RISCV64.lantern_get_blob_parameters.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.lantern_get_blob_parameters.controlTrace

end Lantern.RISCV64.lantern_get_blob_parameters

end
