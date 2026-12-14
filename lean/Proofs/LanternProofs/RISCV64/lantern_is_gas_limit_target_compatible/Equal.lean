import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_gas_limit_target_compatibleImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternReference.IsGasLimitTargetCompatible

/-!
Equivalence, capacity, public-trace, and non-vacuity proofs for
`lantern_is_gas_limit_target_compatible` on RISC-V (`RV64GC`, LP64D) across `gloas`
(`mainnet`, `minimal`).

Executes against the pinned Sail `Lantern.Models.RISCV64.stepScalar` semantics and the
extracted `Lantern.Models.RISCV64.lantern_is_gas_limit_target_compatible` code image
(with all 6 recorded `R_RISCV_*` branch/jump relocations resolved).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_gas_limit_target_compatible

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_gas_limit_target_compatible
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Reference
open Lantern.Reference.IsGasLimitTargetCompatible
open Lantern.Contract

/-! ### Linked Code Image (Applying `relocations0`) -/

/-- Resolve all 6 recorded relocations in `relocations0`:
- `0x04`: `R_RISCV_RVC_JUMP` `.local+0x8` (`c.beqz a3, +4`: `0xc281` → `0xc291`, bytes `0x04..0x05`)
- `0x10`: `R_RISCV_BRANCH` `.local+0x2e` (`bltu a5, a0, +30`: `0x00a7e063` → `0x00a7ef63`, byte `0x11`)
- `0x14`: `R_RISCV_BRANCH` `.local+0x20` (`bltu a2, a4, +12`: `0x00e66063` → `0x00e66663`, byte `0x15`)
- `0x18`: `R_RISCV_BRANCH` `.local+0x24` (`bltu a5, a2, +12`: `0x00c7e063` → `0x00c7e663`, byte `0x19`)
- `0x1e`: `R_RISCV_RVC_BRANCH` `.local+0x26` (`c.j +8`: `0xa001` → `0xa021`, bytes `0x1e..0x1f`)
- `0x22`: `R_RISCV_RVC_BRANCH` `.local+0x26` (`c.j +4`: `0xa001` → `0xa011`, bytes `0x22..0x23`) -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 = [
      ⟨0x4, ".local+0x8", "R_RISCV_RVC_JUMP"⟩,
      ⟨0x10, ".local+0x2e", "R_RISCV_BRANCH"⟩,
      ⟨0x14, ".local+0x20", "R_RISCV_BRANCH"⟩,
      ⟨0x18, ".local+0x24", "R_RISCV_BRANCH"⟩,
      ⟨0x1e, ".local+0x26", "R_RISCV_RVC_BRANCH"⟩,
      ⟨0x22, ".local+0x26", "R_RISCV_RVC_BRANCH"⟩
    ] then
      if i = 0x4 then 0x91
      else if i = 0x5 then 0xc2
      else if i = 0x11 then 0xef
      else if i = 0x15 then 0x66
      else if i = 0x19 then 0xe6
      else if i = 0x1e then 0x21
      else if i = 0x1f then 0xa0
      else if i = 0x22 then 0x11
      else if i = 0x23 then 0xa0
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

/-- Extend `linkedByte` across the 4-byte aligned `Ext_Ziccif` fetch granule `[48, 52)`
    with arbitrary trailing `.text` bytes `b50, b51` beyond `bytes0.size = 50`. -/
def paddedByte (b50 b51 : BitVec 8) (i : Nat) : BitVec 8 :=
  if i = 50 then b50 else if i = 51 then b51 else linkedByte i

abbrev Board (base : Addr) (m : SailMachine) : Prop := SailBoard base 52 m

def Loaded (base : Addr) (m : SailMachine) : Prop :=
  CodeLoaded base bytes0.size linkedByte m ∧
  ∃ b50 b51 : BitVec 8,
    m.mem.get? (base + BitVec.ofNat 64 50).toNat = some b50 ∧
    m.mem.get? (base + BitVec.ofNat 64 51).toNat = some b51

abbrev FnRun := SailRun (fun _ _ => []) (fun _ _ => none)

private theorem bytes0_size : bytes0.size = 50 := by decide

private theorem loaded_padded {base : Addr} {m : SailMachine} {b50 b51 : BitVec 8}
    (hload : CodeLoaded base bytes0.size linkedByte m)
    (h50 : m.mem.get? (base + BitVec.ofNat 64 50).toNat = some b50)
    (h51 : m.mem.get? (base + BitVec.ofNat 64 51).toNat = some b51) :
    CodeLoaded base 52 (paddedByte b50 b51) m := by
  intro i hi
  by_cases h50' : i = 50
  · subst h50'; dsimp only [paddedByte]; simp only [↓reduceIte]; exact h50
  · by_cases h51' : i = 51
    · subst h51'; dsimp only [paddedByte]; simp only [h50', ↓reduceIte]; exact h51
    · have hi' : i < bytes0.size := by rw [bytes0_size]; omega
      dsimp only [paddedByte]; simp only [h50', h51', ↓reduceIte]; exact hload i hi'

private theorem paddedByte_lt (b50 b51 : BitVec 8) (i : Nat) (hi : i < 50) :
    paddedByte b50 b51 i = linkedByte i := by
  simp only [paddedByte, show i ≠ 50 by omega, show i ≠ 51 by omega, ↓reduceIte]

/-! ### Exact Encodings & Decodes of All 18 Instructions -/

private theorem lw_00 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 0x00 = 0x00a55693#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide),
      paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_04 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x04 = 0xc291#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_06 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x06 = 0x16fd#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lw_08 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 0x08 = 0x40d50733#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide),
      paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lw_0c (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 0x0c = 0x00d507b3#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide),
      paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lw_10 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 0x10 = 0x00a7ef63#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide),
      paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lw_14 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 0x14 = 0x00e66663#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide),
      paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lw_18 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 0x18 = 0x00c7e663#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide),
      paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_1c (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x1c = 0x8d91#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_1e (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x1e = 0xa021#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_20 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x20 = 0x8d99#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_22 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x22 = 0xa011#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_24 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x24 = 0x8d9d#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lw_26 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 0x26 = 0x0015b593#32 := by
  simp only [wordAt]
  rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide),
      paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_2a (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x2a = 0x4501#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_2c (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x2c = 0x8082#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_2e (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x2e = 0x4511#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem lh_30 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0x30 = 0x8082#16 := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide

private theorem nrvc_00 (b50 b51 : BitVec 8) : isRVC (halfAt (paddedByte b50 b51) 0x00) = false := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem nrvc_08 (b50 b51 : BitVec 8) : isRVC (halfAt (paddedByte b50 b51) 0x08) = false := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem nrvc_0c (b50 b51 : BitVec 8) : isRVC (halfAt (paddedByte b50 b51) 0x0c) = false := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem nrvc_10 (b50 b51 : BitVec 8) : isRVC (halfAt (paddedByte b50 b51) 0x10) = false := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem nrvc_14 (b50 b51 : BitVec 8) : isRVC (halfAt (paddedByte b50 b51) 0x14) = false := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem nrvc_18 (b50 b51 : BitVec 8) : isRVC (halfAt (paddedByte b50 b51) 0x18) = false := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide
private theorem nrvc_26 (b50 b51 : BitVec 8) : isRVC (halfAt (paddedByte b50 b51) 0x26) = false := by
  simp only [halfAt]; rw [paddedByte_lt b50 b51 _ (by decide), paddedByte_lt b50 b51 _ (by decide)]; decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00a55693#32).run m =
      .ok (.Make_instruction_S (.SHIFTIOP (10#6, .Regidx 10#5, .Regidx 13#5, .SRLI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_04 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xc291#16).run m =
      .ok (.Make_instruction_C (.C_BEQZ (2#8, .Cregidx 5#3))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, encdec_creg_backwards,
    run_andM, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_06 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x16fd#16).run m =
      .ok (.Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x40d50733#32).run m =
      .ok (.Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 10#5, .Regidx 14#5, .SUB))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0c (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00d507b3#32).run m =
      .ok (.Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 10#5, .Regidx 15#5, .ADD))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00a7ef63#32).run m =
      .ok (.Make_instruction_B (.BTYPE (30#13, .Regidx 10#5, .Regidx 15#5, .BLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_14 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00e66663#32).run m =
      .ok (.Make_instruction_B (.BTYPE (12#13, .Regidx 14#5, .Regidx 12#5, .BLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_18 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00c7e663#32).run m =
      .ok (.Make_instruction_B (.BTYPE (12#13, .Regidx 12#5, .Regidx 15#5, .BLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_1c (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x8d91#16).run m =
      .ok (.Make_instruction_C (.C_SUB (.Cregidx 3#3, .Cregidx 4#3))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, encdec_creg_backwards,
    run_andM, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_1e (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xa021#16).run m =
      .ok (.Make_instruction_C (.C_J 4#11)) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_20 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x8d99#16).run m =
      .ok (.Make_instruction_C (.C_SUB (.Cregidx 3#3, .Cregidx 6#3))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, encdec_creg_backwards,
    run_andM, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_22 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xa011#16).run m =
      .ok (.Make_instruction_C (.C_J 2#11)) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_24 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x8d9d#16).run m =
      .ok (.Make_instruction_C (.C_SUB (.Cregidx 3#3, .Cregidx 7#3))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, encdec_creg_backwards,
    run_andM, Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_26 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0015b593#32).run m =
      .ok (.Make_instruction_I (.ITYPE (1#12, .Regidx 11#5, .Regidx 11#5, .SLTIU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_2a (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4501#16).run m =
      .ok (.Make_instruction_C (.C_LI (0#6, .Regidx 10#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_2e (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4511#16).run m =
      .ok (.Make_instruction_C (.C_LI (4#6, .Regidx 10#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ### Generic `BEQ` & `JAL` Sail Helpers -/

private theorem exec_BEQ (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 13) (rs2 rs1 : Reg)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BEQ)))).run m =
      .ok (.Retire_Success ())
        (if s.reg rs1 = s.reg rs2 then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  by_cases heq : s.reg rs1 = s.reg rs2
  · simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, run_readRegister m hagree.pc,
      sign_extend, Sail.BitVec.signExtend, run_jump_to _ _ hb haligned, heq]
  · simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, RETIRE_SUCCESS, heq]

private theorem exec_JAL_zero (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 21) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    (executeSupported (.Make_instruction_J (.JAL (imm, .Regidx 0#5)))).run m =
      .ok (.Retire_Success ()) (setNextPC m (s.pc + imm.signExtend 64)) := by
  have hwg : writeGpr (setNextPC m (s.pc + imm.signExtend 64)) 0#5 link =
      setNextPC m (s.pc + imm.signExtend 64) := by
    simp [Helpers.writeGpr]
  simp [executeSupported, executeScalar, execute_JAL, get_next_pc,
    run_readRegister m hagree.pc, run_readRegister m hlink,
    sign_extend, Sail.BitVec.signExtend, run_jump_to _ _ hb haligned, run_writeGpr, run_map, hwg]

/-! ### Per-Instruction Step Proofs (`step_00` .. `step_30`) -/

private theorem step_00 (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_S (.SHIFTIOP (10#6, .Regidx 10#5, .Regidx 13#5, .SRLI)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 4 ∧
      s'.reg 13#5 = s.reg 10#5 >>> 10 ∧
      (∀ r, r ≠ 13#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_S (.SHIFTIOP (10#6, .Regidx 10#5, .Regidx 13#5, .SRLI))
  let v : Addr := s.reg 10#5 >>> 10
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 13 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 13 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 13 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 13 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 13 v (exec_SHIFTIOP m1 s (hagree.next _) 10#6 10 13 .SRLI)
  have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) 0 0x00a55693#32 ins hagree hboard hload hpc
    (by decide) (by decide) (lw_00 b50 b51) (nrvc_00 b50 b51) (dec_00 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [s']; rw [hpc]; exact pc_add_eq base 52 0 4 hboard.inRange (by decide)
  · exact reg_writeRegCpu_self s (by decide) v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_04 (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_BEQZ (2#8, .Cregidx 5#3)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = (if s.reg 13#5 = 0#64 then base + BitVec.ofNat 64 8 else base + BitVec.ofNat 64 6) ∧
      (∀ r, s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_BEQZ (2#8, .Cregidx 5#3))
  let exp := instruction.Make_instruction_B (.BTYPE (((2#8 : BitVec 8) +++ 0#1).signExtend 13, .Regidx 0#5, .Regidx 13#5, .BEQ))
  let target := s.pc + (((2#8 : BitVec 8) +++ 0#1).signExtend 13).signExtend 64
  let nextPc := if s.reg 13#5 = 0#64 then target else s.pc + BitVec.ofNat 64 2
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := if s.reg 13#5 = 0#64 then setNextPC m1 target else m1
  let m' := setPC m2 nextPc
  let s' := { s with pc := nextPc }
  have htarget_eq : target = base + BitVec.ofNat 64 8 := by
    change s.pc + (((2#8 : BitVec 8) +++ 0#1).signExtend 13).signExtend 64 = _
    have h4 : (((2#8 : BitVec 8) +++ 0#1).signExtend 13).signExtend 64 = BitVec.ofNat 64 4 := by decide
    rw [h4, hpc, pc_add_eq base 52 4 4 hboard.inRange (by decide)]
  have haligned : Sail.BitVec.access target 0 = 0#1 := by
    rw [htarget_eq]; exact pc_access_even base 52 8 hboard.baseAligned hboard.inRange (by decide) (by decide)
  have hsys : SystemRegistersAgree m m' := by
    by_cases hz : s.reg 13#5 = 0#64
    · dsimp only [m', m2]; simp only [hz, ↓reduceIte]
      exact (SystemRegistersAgree.setNextPC m _).trans
        ((SystemRegistersAgree.setNextPC m1 _).trans (SystemRegistersAgree.setPC _ _))
    · dsimp only [m', m2]; simp only [hz, ↓reduceIte]
      exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setPC m1 _)
  have hag' : RegistersAgree m' s' := by
    by_cases hz : s.reg 13#5 = 0#64
    · dsimp only [m', m2, s', nextPc]; simp only [hz, ↓reduceIte]
      exact ((hagree.next _).next target).setPC target
    · dsimp only [m', m2, s', nextPc]; simp only [hz, ↓reduceIte]
      exact (hagree.next _).setPC _
  have hcr : creg2reg_idx (.Cregidx 5#3) = .Regidx 13#5 := by
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    simp [hcr, zreg, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) m2 := by
    have hb1 : BareMachine m1 := bare_of_sys hboard.bare (SystemRegistersAgree.setNextPC m _)
    have he := exec_BEQ m1 s (hagree.next _) hb1 (((2#8 : BitVec 8) +++ 0#1).signExtend 13) 0#5 13#5 haligned
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    rw [h0] at he
    dsimp only [m2]
    by_cases hz : s.reg 13#5 = 0#64
    · simp only [hz, ↓reduceIte] at he ⊢; exact he
    · simp only [hz, ↓reduceIte] at he ⊢; exact he
  have hnpc : m2.regs.get? .nextPC = some nextPc := by
    by_cases hz : s.reg 13#5 = 0#64
    · dsimp only [m2, nextPc]; simp only [hz, ↓reduceIte]; exact lookup_setNextPC m1 target
    · dsimp only [m2, nextPc]; simp only [hz, ↓reduceIte]; exact lookup_setNextPC m _
  have hret : (retireScalar 2 ins).run m = .ok true m' := by
    dsimp only [m', m1, m2] at hexpand hexec hnpc ⊢
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
      hexpand, hexec, run_pure, run_tick_pc _ _ hnpc]
  have hmm : m'.mem = m.mem := by
    dsimp only [m', m2, m1]; by_cases hz : s.reg 13#5 = 0#64 <;> simp [hz]; all_goals rfl
  have hload' : CodeLoaded base 52 (paddedByte b50 b51) m' := fun i hi => by rw [hmm]; exact hload i hi
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) 4 0xc291#16 ins hagree hboard hload hpc
    (by decide) (by decide) (fun _ => by decide) (lh_04 b50 b51) (by decide) (dec_04 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys hmm, hload', hmm, rfl, ?_, fun _ => rfl⟩
  dsimp only [s', nextPc]
  rw [htarget_eq, hpc, pc_add_eq base 52 4 2 hboard.inRange (by decide)]

private theorem step_06 (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 8 ∧
      s'.reg 13#5 = s.reg 13#5 - 1#64 ∧
      (∀ r, r ≠ 13#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 13#5))
  let exp := instruction.Make_instruction_I (.ITYPE ((0x3f#6 : BitVec 6).signExtend 12, .Regidx 13#5, .Regidx 13#5, .ADDI))
  let v := s.reg 13#5 + ((0x3f#6 : BitVec 6).signExtend 12).signExtend 64
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := writeGpr m1 13 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 2)
  let s' := { writeRegCpu s 13 v with pc := s.pc + BitVec.ofNat 64 2 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 13 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 13 v).setPC _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    simp [executeSupported, executeScalar, ins, exp, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 13 v) :=
    exec_ITYPE m1 s (hagree.next _) ((0x3f#6 : BitVec 6).signExtend 12) 13 13 .ADDI
  have hret := retire_expanded_reg m s hagree 2 ins exp 13 v hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) 6 0x16fd#16 ins hagree hboard hload hpc
    (by decide) (by decide) (fun _ => by decide) (lh_06 b50 b51) (by decide) (dec_06 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [s']; rw [hpc]; exact pc_add_eq base 52 6 2 hboard.inRange (by decide)
  · change (writeRegCpu s 13#5 v).reg 13#5 = _
    rw [reg_writeRegCpu_self s (by decide) v]
    have hm1 : (((0x3f#6 : BitVec 6).signExtend 12).signExtend 64 : Addr) = -1#64 := by decide
    rw [show v = s.reg 13#5 + (((0x3f#6 : BitVec 6).signExtend 12).signExtend 64 : Addr) from rfl, hm1, ← BitVec.sub_eq_add_neg]
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_rtype_sub_add (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (off : Nat) (w : BitVec 32) (rs2 rs1 rd : Reg) (op : rop)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 4 ≤ 52) (heven : off % 2 = 0)
    (hw : wordAt (paddedByte b50 b51) off = w) (hnrvc : isRVC (halfAt (paddedByte b50 b51) off) = false)
    (hdec : (encdec_backwards w).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op))) m)
    (hop : op = .SUB ∨ op = .ADD) (hrd : rd ≠ 0#5) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 (off + 4) ∧
      s'.reg rd = (match op with | .SUB => s.reg rs1 - s.reg rs2 | _ => s.reg rs1 + s.reg rs2) ∧
      (∀ r, r ≠ rd → s'.reg r = s.reg r) := by
  rcases hop with rfl | rfl
  · let ins := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB))
    let v : Addr := s.reg rs1 - s.reg rs2
    let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
    let m2 := writeGpr m1 rd v
    let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
    let s' := { writeRegCpu s rd v with pc := s.pc + BitVec.ofNat 64 4 }
    have hsys : SystemRegistersAgree m m' :=
      (SystemRegistersAgree.setNextPC m _).trans
        ((SystemRegistersAgree.writeGpr m1 rd v).trans (SystemRegistersAgree.setPC m2 _))
    have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr rd v).setPC _
    have hexec : (executeSupported ins).run m1 = .ok (.Retire_Success ()) m2 :=
      exec_RTYPE m1 s (hagree.next _) rs2 rs1 rd .SUB
    have hret := retire_alu_reg m s hagree 4 ins rd v hexec
    have hmm : m'.mem = m.mem := by
      dsimp only [m', m2, m1, setPC, setNextPC, Helpers.writeGpr]; split <;> rfl
    have hsm' : s'.mem = s.mem := by
      dsimp only [s', Helpers.writeRegCpu]; split <;> rfl
    have hload' : CodeLoaded base 52 (paddedByte b50 b51) m' := fun i hi => by rw [hmm]; exact hload i hi
    have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) off w ins hagree hboard hload hpc
      hoff heven hw hnrvc hdec hret
    refine ⟨m', s', hstep, hag', board_of_sys hboard hsys hmm, hload', hmm, hsm', ?_, ?_, ?_⟩
    · dsimp only [s']; rw [hpc]; exact pc_add_eq base 52 off 4 hboard.inRange hoff
    · exact reg_writeRegCpu_self s hrd v
    · intro r hr; exact reg_writeRegCpu_other s hr v
  · let ins := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))
    let v : Addr := s.reg rs1 + s.reg rs2
    let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
    let m2 := writeGpr m1 rd v
    let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
    let s' := { writeRegCpu s rd v with pc := s.pc + BitVec.ofNat 64 4 }
    have hsys : SystemRegistersAgree m m' :=
      (SystemRegistersAgree.setNextPC m _).trans
        ((SystemRegistersAgree.writeGpr m1 rd v).trans (SystemRegistersAgree.setPC m2 _))
    have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr rd v).setPC _
    have hexec : (executeSupported ins).run m1 = .ok (.Retire_Success ()) m2 :=
      exec_RTYPE m1 s (hagree.next _) rs2 rs1 rd .ADD
    have hret := retire_alu_reg m s hagree 4 ins rd v hexec
    have hmm : m'.mem = m.mem := by
      dsimp only [m', m2, m1, setPC, setNextPC, Helpers.writeGpr]; split <;> rfl
    have hsm' : s'.mem = s.mem := by
      dsimp only [s', Helpers.writeRegCpu]; split <;> rfl
    have hload' : CodeLoaded base 52 (paddedByte b50 b51) m' := fun i hi => by rw [hmm]; exact hload i hi
    have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) off w ins hagree hboard hload hpc
      hoff heven hw hnrvc hdec hret
    refine ⟨m', s', hstep, hag', board_of_sys hboard hsys hmm, hload', hmm, hsm', ?_, ?_, ?_⟩
    · dsimp only [s']; rw [hpc]; exact pc_add_eq base 52 off 4 hboard.inRange hoff
    · exact reg_writeRegCpu_self s hrd v
    · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_bltu (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (off tgt : Nat) (imm : BitVec 13) (w : BitVec 32) (rs2 rs1 : Reg)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 4 ≤ 52) (heven : off % 2 = 0)
    (htgt : tgt < 52) (htgt2 : tgt % 2 = 0) (himm : imm.signExtend 64 = BitVec.ofNat 64 (tgt - off))
    (hle : off ≤ tgt) (hw : wordAt (paddedByte b50 b51) off = w)
    (hnrvc : isRVC (halfAt (paddedByte b50 b51) off) = false)
    (hdec : (encdec_backwards w).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))) m) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = (if (s.reg rs1).toNat < (s.reg rs2).toNat then base + BitVec.ofNat 64 tgt
        else base + BitVec.ofNat 64 (off + 4)) ∧
      (∀ r, s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))
  let target := s.pc + imm.signExtend 64
  let nextPc := if (s.reg rs1).toNat < (s.reg rs2).toNat then target else s.pc + BitVec.ofNat 64 4
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := if (s.reg rs1).toNat < (s.reg rs2).toNat then setNextPC m1 target else m1
  let m' := setPC m2 nextPc
  let s' := { s with pc := nextPc }
  have htarget_eq : target = base + BitVec.ofNat 64 tgt := by
    change s.pc + imm.signExtend 64 = _
    rw [himm, hpc, pc_add_eq base 52 off (tgt - off) hboard.inRange (by omega), Nat.add_sub_cancel' hle]
  have haligned : Sail.BitVec.access target 0 = 0#1 := by
    rw [htarget_eq]; exact pc_access_even base 52 tgt hboard.baseAligned hboard.inRange (by omega) htgt2
  have hsys : SystemRegistersAgree m m' := by
    by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
    · dsimp only [m', m2]; simp only [hlt, ↓reduceIte]
      exact (SystemRegistersAgree.setNextPC m _).trans
        ((SystemRegistersAgree.setNextPC m1 _).trans (SystemRegistersAgree.setPC _ _))
    · dsimp only [m', m2]; simp only [hlt, ↓reduceIte]
      exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setPC m1 _)
  have hag' : RegistersAgree m' s' := by
    by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
    · dsimp only [m', m2, s', nextPc]; simp only [hlt, ↓reduceIte]
      exact ((hagree.next _).next target).setPC target
    · dsimp only [m', m2, s', nextPc]; simp only [hlt, ↓reduceIte]
      exact (hagree.next _).setPC _
  have hexec : (executeSupported ins).run m1 = .ok (.Retire_Success ()) m2 := by
    have hb1 : BareMachine m1 := bare_of_sys hboard.bare (SystemRegistersAgree.setNextPC m _)
    have he := exec_BLTU m1 s (hagree.next _) hb1 imm rs2 rs1 haligned
    dsimp only [m2]
    by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
    · simp only [hlt, ↓reduceIte] at he ⊢; exact he
    · simp only [hlt, ↓reduceIte] at he ⊢; exact he
  have hnpc : m2.regs.get? .nextPC = some nextPc := by
    by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
    · dsimp only [m2, nextPc]; simp only [hlt, ↓reduceIte]; exact lookup_setNextPC m1 target
    · dsimp only [m2, nextPc]; simp only [hlt, ↓reduceIte]; exact lookup_setNextPC m _
  have hret : (retireScalar 4 ins).run m = .ok true m' := by
    dsimp only [m', m1, m2] at hexec hnpc ⊢
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
      hexec, run_pure, run_tick_pc _ _ hnpc]
  have hmm : m'.mem = m.mem := by
    dsimp only [m', m2, m1]; by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simp [hlt]; all_goals rfl
  have hload' : CodeLoaded base 52 (paddedByte b50 b51) m' := fun i hi => by rw [hmm]; exact hload i hi
  have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) off w ins hagree hboard hload hpc
    hoff heven hw hnrvc hdec hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys hmm, hload', hmm, rfl, ?_, fun _ => rfl⟩
  dsimp only [s', nextPc]
  rw [htarget_eq, hpc, pc_add_eq base 52 off 4 hboard.inRange hoff]

private theorem step_c_sub (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (off : Nat) (hw16 : BitVec 16) (crsd crs2 : BitVec 3) (rsd rs2 : Reg)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 2 ≤ 52) (h4 : off + 4 ≤ 52) (heven : off % 2 = 0)
    (hw : halfAt (paddedByte b50 b51) off = hw16) (hrvc : isRVC hw16 = true)
    (hrsd_eq : creg2reg_idx (.Cregidx crsd) = .Regidx rsd)
    (hrs2_eq : creg2reg_idx (.Cregidx crs2) = .Regidx rs2)
    (hrsd_ne : rsd ≠ 0#5)
    (hdec : (encdec_compressed_backwards hw16).run m = .ok (.Make_instruction_C (.C_SUB (.Cregidx crsd, .Cregidx crs2))) m) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_SUB (.Cregidx crsd, .Cregidx crs2)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 (off + 2) ∧
      s'.reg rsd = s.reg rsd - s.reg rs2 ∧
      (∀ r, r ≠ rsd → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_SUB (.Cregidx crsd, .Cregidx crs2))
  let exp := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rsd, .Regidx rsd, .SUB))
  let v := s.reg rsd - s.reg rs2
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := writeGpr m1 rsd v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 2)
  let s' := { writeRegCpu s rsd v with pc := s.pc + BitVec.ofNat 64 2 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 rsd v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr rsd v).setPC _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    simp [hrsd_eq, hrs2_eq]
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) m2 :=
    exec_RTYPE m1 s (hagree.next _) rs2 rsd rsd .SUB
  have hret := retire_expanded_reg m s hagree 2 ins exp rsd v hexpand hexec
  have hmm : m'.mem = m.mem := by
    dsimp only [m', m2, m1, setPC, setNextPC, Helpers.writeGpr]; split <;> rfl
  have hsm' : s'.mem = s.mem := by
    dsimp only [s', Helpers.writeRegCpu]; split <;> rfl
  have hload' : CodeLoaded base 52 (paddedByte b50 b51) m' := fun i hi => by rw [hmm]; exact hload i hi
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) off hw16 ins hagree hboard hload hpc
    hoff heven (fun _ => h4) hw hrvc hdec hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys hmm, hload', hmm, hsm', ?_, ?_, ?_⟩
  · dsimp only [s']; rw [hpc]; exact pc_add_eq base 52 off 2 hboard.inRange hoff
  · exact reg_writeRegCpu_self s hrsd_ne v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_c_j (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (off tgt : Nat) (imm : BitVec 11) (hw16 : BitVec 16)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 2 ≤ 52) (h4 : off + 4 ≤ 52) (heven : off % 2 = 0)
    (htgt : tgt < 52) (htgt2 : tgt % 2 = 0)
    (himm : ((imm +++ 0#1).signExtend 21).signExtend 64 = BitVec.ofNat 64 (tgt - off))
    (hle : off ≤ tgt) (hw : halfAt (paddedByte b50 b51) off = hw16) (hrvc : isRVC hw16 = true)
    (hdec : (encdec_compressed_backwards hw16).run m = .ok (.Make_instruction_C (.C_J imm)) m) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_J imm))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 tgt ∧
      (∀ r, s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_J imm)
  let exp := instruction.Make_instruction_J (.JAL ((imm +++ 0#1).signExtend 21, .Regidx 0#5))
  let target := s.pc + ((imm +++ 0#1).signExtend 21).signExtend 64
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := setNextPC m1 target
  let m' := setPC m2 target
  let s' := { s with pc := target }
  have htarget_eq : target = base + BitVec.ofNat 64 tgt := by
    change s.pc + ((imm +++ 0#1).signExtend 21).signExtend 64 = _
    rw [himm, hpc, pc_add_eq base 52 off (tgt - off) hboard.inRange (by omega), Nat.add_sub_cancel' hle]
  have haligned : Sail.BitVec.access target 0 = 0#1 := by
    rw [htarget_eq]; exact pc_access_even base 52 tgt hboard.baseAligned hboard.inRange (by omega) htgt2
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.setNextPC m1 _).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).next target).setPC target
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    simp [zreg, zero_extend, Sail.BitVec.zeroExtend, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) m2 :=
    exec_JAL_zero m1 s (hagree.next _) (bare_of_sys hboard.bare (SystemRegistersAgree.setNextPC m _))
      ((imm +++ 0#1).signExtend 21) _ (lookup_setNextPC m _) haligned
  have hnpc : m2.regs.get? .nextPC = some target := lookup_setNextPC m1 target
  have hret : (retireScalar 2 ins).run m = .ok true m' := by
    dsimp only [m', m1, m2] at hexpand hexec hnpc ⊢
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
      hexpand, hexec, run_pure, run_tick_pc _ _ hnpc]
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) off hw16 ins hagree hboard hload hpc
    hoff heven (fun _ => h4) hw hrvc hdec hret
  exact ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, htarget_eq, fun _ => rfl⟩

private theorem step_26 (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 0x26) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_I (.ITYPE (1#12, .Regidx 11#5, .Regidx 11#5, .SLTIU)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 0x2a ∧
      s'.reg 11#5 = (if s.reg 11#5 = 0#64 then 1#64 else 0#64) ∧
      (∀ r, r ≠ 11#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_I (.ITYPE (1#12, .Regidx 11#5, .Regidx 11#5, .SLTIU))
  let v : Addr := if (s.reg 11#5).toNat < ((1#12 : BitVec 12).signExtend 64).toNat then 1 else 0
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 11 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 11 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 11 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 11 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 11 v (exec_ITYPE m1 s (hagree.next _) 1#12 11 11 .SLTIU)
  have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) 0x26 0x0015b593#32 ins hagree hboard hload hpc
    (by decide) (by decide) (lw_26 b50 b51) (nrvc_26 b50 b51) (dec_26 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 0x26 4 hboard.inRange (by decide)]
  · change (writeRegCpu s 11 v).reg 11 = _
    rw [reg_writeRegCpu_self s (by decide) v]
    have h1 : ((1#12 : BitVec 12).signExtend 64).toNat = 1 := rfl
    dsimp only [v]; rw [h1]
    by_cases hz : s.reg 11#5 = 0#64
    · simp [hz]
    · have hge : ¬((s.reg 11#5).toNat < 1) := by
        intro hlt
        have h0 : (s.reg 11#5).toNat = 0 := by omega
        exact hz (BitVec.eq_of_toNat_eq (by simpa using h0))
      simp [hz, hge]
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_c_li_a0 (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (off : Nat) (imm : BitVec 6) (hw16 : BitVec 16)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 2 ≤ 52) (h4 : off + 4 ≤ 52) (heven : off % 2 = 0)
    (hw : halfAt (paddedByte b50 b51) off = hw16) (hrvc : isRVC hw16 = true)
    (hdec : (encdec_compressed_backwards hw16).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx 10#5))) m) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (imm, .Regidx 10#5)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ CodeLoaded base 52 (paddedByte b50 b51) m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 (off + 2) ∧
      s'.reg 10#5 = (imm.signExtend 12).signExtend 64 ∧
      (∀ r, r ≠ 10#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_LI (imm, .Regidx 10#5))
  let exp := instruction.Make_instruction_I (.ITYPE (imm.signExtend 12, zreg, .Regidx 10#5, .ADDI))
  let v := s.reg 0 + (imm.signExtend 12).signExtend 64
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := writeGpr m1 10 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 2)
  let s' := { writeRegCpu s 10 v with pc := s.pc + BitVec.ofNat 64 2 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 10 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 10 v).setPC _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    simp [executeSupported, executeScalar, ins, exp, sign_extend, Sail.BitVec.signExtend]
  have hzreg : zreg = .Regidx 0#5 := rfl
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 10 v) := by
    simp only [exp, hzreg]
    exact exec_ITYPE m1 s (hagree.next _) (imm.signExtend 12) 0 10 .ADDI
  have hret := retire_expanded_reg m s hagree 2 ins exp 10 v hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) off hw16 ins hagree hboard hload hpc
    hoff heven (fun _ => h4) hw hrvc hdec hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 off 2 hboard.inRange hoff]
  · have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    change (writeRegCpu s 10 v).reg 10 = _
    rw [reg_writeRegCpu_self s (by decide) v]
    simp [v, h0]
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_ret_at (m : SailMachine) (s : CPU) (base : Addr) (b50 b51 : BitVec 8)
    (off : Nat) (hoff : off + 2 ≤ 52) (h4 : off + 4 ≤ 52) (heven : off % 2 = 0)
    (hw : halfAt (paddedByte b50 b51) off = 0x8082#16)
    (hagree : RegistersAgree m s) (hboard : Board base m)
    (hload : CodeLoaded base 52 (paddedByte b50 b51) m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_JR (.Regidx 1#5)))) m' ∧
      RegistersAgree m' s' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = s.reg 1#5 ∧ (∀ r, s'.reg r = s.reg r) :=
  step_ret_ra m s base 52 (paddedByte b50 b51) off hagree hboard hload hpc hoff heven (fun _ => h4) hw hra

/-! ### Machine Contract & Equivalence Proof -/

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = RegistersAgree e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.sail ∧
  e.imageRead = True ∧
  e.execRun = FnRun

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible e m a :=
    fixEnv e ∧ Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m
  stack := Contract.stack
  exec := Contract.Exec
  returned e f :=
    Contract.Returned e f ∧
    okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5)
  samePublic := Contract.SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 13

private noncomputable def traceLen (a : Args) : Nat :=
  (if a.parentGasLimit.toNat / 1024 = 0 then 2 else 3) +
  (if 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat then 5
   else if a.targetGasLimit.toNat < minGasLimit a.parentGasLimit.toNat then 9
   else if maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat then 9
   else 10)

private theorem lp64dPreserved_ne : ∀ r ∈ lp64dPreservedRegs,
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧
    BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 := by
  decide

private theorem dataBytes_eq_nil_of_all (e : Env) (write : Bool) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.accesses = []) :
    Contract.dataBytes e write evs = [] := by
  unfold Contract.dataBytes
  have hflat : evs.flatMap Event.accesses = [] := by
    induction evs with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.flatMap_cons, h ev (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.nil_append]
  rw [hflat]; rfl

private theorem calls_eq_nil_of_all (e : Env) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.target = none) :
    Contract.calls e evs = [] := by
  unfold Contract.calls
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.filterMap_cons, h ev (List.mem_cons_self ..), Option.map_none,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem maxStep_eq_if (p : BitVec 64) :
    (if p >>> 10 = 0#64 then 0#64 else (p >>> 10) - 1#64) =
      BitVec.ofNat 64 (maxStep p.toNat) := by
  have hshr : (p >>> 10).toNat = p.toNat / 1024 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  unfold maxStep
  by_cases hz : p.toNat / 1024 = 0
  · have hq : p >>> 10 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hshr, hz])
    simp [hq, hz]
  · have hq : p >>> 10 ≠ 0#64 := fun heq => hz (by have := congrArg BitVec.toNat heq; simpa [hshr] using this)
    have hge1 : 1 ≤ p.toNat / 1024 := Nat.pos_of_ne_zero hz
    have hlt : p.toNat / 1024 < 2 ^ 64 := by have := p.isLt; omega
    simp only [hq, ↓reduceIte]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa [hshr] using hge1)),
      hshr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]

private theorem bv_sub_eq_zero_iff_toNat (x y : BitVec 64) :
    decide (x - y = 0#64) = (x.toNat == y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; have : x = y := by bv_omega
    rw [this]
  · intro h; have : x = y := BitVec.eq_of_toNat_eq h
    rw [this, BitVec.sub_self]

private theorem bv_eq_iff_toNat (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    decide (x = BitVec.ofNat 64 n) = (x.toNat == n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem eval_fn_core (e : Env) (m : Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    (∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := if maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW
          after := m
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := traceLen a } ∧
      evs.length = traceLen a ∧
      Contract.Returned e f ∧
      okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5)) ∧
    (∀ {f : Final} {evs : List Event}, e.execRun e.sail e.cpu f.sail f.cpu evs →
      Contract.project e f.cpu evs =
        { status := if maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW
          after := m
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := traceLen a } ∧
      evs.length = traceLen a ∧
      Contract.Returned e f ∧
      okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5)) := by
  rcases hfix with ⟨_htext, hentry, hview, hboard_eq, hplaced_eq, _himg, hexec⟩
  have hagree0 : RegistersAgree e.sail e.cpu := by rw [← hview]; exact hadm.view
  have hboard0 : Board e.base e.sail := by rw [← hboard_eq]; exact hadm.board
  have hloaded0 : Loaded e.base e.sail := by rw [← hplaced_eq]; exact hadm.placed
  obtain ⟨hload_base, b50, b51, hb50, hb51⟩ := hloaded0
  have hload0 : CodeLoaded e.base 52 (paddedByte b50 b51) e.sail := loaded_padded hload_base hb50 hb51
  have hmem0 := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = a.parentGasLimit.toBitVec := by
    have h : e.cpu.reg 10#5 = BitVec.ofNat 64 a.parentGasLimit.toNat :=
      hadm.argRegs 0 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.parentGasLimit.toNat < 2 ^ 64 := a.parentGasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have ha1 : e.cpu.reg 11#5 = a.gasLimit.toBitVec := by
    have h : e.cpu.reg 11#5 = BitVec.ofNat 64 a.gasLimit.toNat :=
      hadm.argRegs 1 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.gasLimit.toNat < 2 ^ 64 := a.gasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have ha2 : e.cpu.reg 12#5 = a.targetGasLimit.toBitVec := by
    have h : e.cpu.reg 12#5 = BitVec.ofNat 64 a.targetGasLimit.toNat :=
      hadm.argRegs 2 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.targetGasLimit.toNat < 2 ^ 64 := a.targetGasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have ha0_nat : a.parentGasLimit.toBitVec.toNat = a.parentGasLimit.toNat := rfl
  have ha1_nat : a.gasLimit.toBitVec.toNat = a.gasLimit.toNat := rfl
  have ha2_nat : a.targetGasLimit.toBitVec.toNat = a.targetGasLimit.toNat := rfl
  have hra0 : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven

  -- Step 0 (0x00): srli a3, a0, 10
  obtain ⟨m1, s1, hst0, hag1, hbd1, hld1, hmm1, hsm1, hpc1, hs1_a3, hs1_keep⟩ :=
    step_00 e.sail e.cpu e.base b50 b51 hagree0 hboard0 hload0 hpc0
  -- Step 1 (0x04): c.beqz a3, +4
  obtain ⟨m2, s2, hst1, hag2, hbd2, hld2, hmm2, hsm2, hpc2, hs2_keep⟩ :=
    step_04 m1 s1 e.base b50 b51 hag1 hbd1 hld1 hpc1

  -- Common helper from pc = base + 0x26 (steps 0x26, 0x2a, 0x2c)
  have tail26_run : ∀ (mT : SailMachine) (sT : CPU) (preT : List Event),
      RegistersAgree mT sT → Board e.base mT → CodeLoaded e.base 52 (paddedByte b50 b51) mT →
      sT.pc = e.base + BitVec.ofNat 64 0x26 → sT.mem = e.cpu.mem → sT.reg 1#5 = e.cpu.reg 1#5 →
      decide (sT.reg 11#5 = 0#64) = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat →
      (∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 → preT.length + 3 = traceLen a →
      (∀ ev ∈ preT, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = e.cpu.reg 2) →
      ∃ f tailEvs, FnRun mT sT f.sail f.cpu tailEvs ∧
        Contract.project e f.cpu (preT ++ tailEvs) =
          { status := Status.OK, after := m, reads := [], writes := [], calls := [], effects := [], stack := 0, steps := traceLen a } ∧
        (preT ++ tailEvs).length = traceLen a ∧ Contract.Returned e f ∧
        okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5) := by
    intro mT sT preT hagT hbdT hldT hpcT hmemT hraT hflagT hpresT hlt_ok hlenT hpreTEv
    obtain ⟨mA, sA, hstTA, hagA, hbdA, hldA, _, hsmA, hpcA, hsA_a1, hsA_keep⟩ :=
      step_26 mT sT e.base b50 b51 hagT hbdT hldT hpcT
    obtain ⟨mB, sB, hstAB, hagB, hbdB, hldB, _, hsmB, hpcB, hsB_a0, hsB_keep⟩ :=
      step_c_li_a0 mA sA e.base b50 b51 0x2a 0#6 0x4501#16 hagA hbdA hldA hpcA
        (by decide) (by decide) (by decide) (lh_2a b50 b51) (by decide) (dec_2a mA hbdA.bare)
    have hsB_ra : (sB.reg 1#5).toNat % 2 = 0 := by
      rw [hsB_keep 1#5 (by decide), hsA_keep 1#5 (by decide), hraT]; exact hra0
    obtain ⟨mF, sF, hstBF, hagF, _, hsmF, hpcF, hsF_keep⟩ :=
      step_ret_at mB sB e.base b50 b51 0x2c (by decide) (by decide) (by decide) (lh_2c b50 b51)
        hagB hbdB hldB hpcB hsB_ra
    let tEvs : List Event := [sT, sA, sB].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
    have hrun : FnRun mT sT mF sF tEvs :=
      .step (Or.inr rfl) hstTA hagA (fun _ => hsmA)
        (.step (Or.inr rfl) hstAB hagB (fun _ => hsmB) (.ret rfl hstBF hagF (fun _ => hsmF)))
    have hlenFull : (preT ++ tEvs).length = traceLen a := by simp [tEvs, hlenT]
    have hspT : sT.reg 2 = e.cpu.reg 2 := by simpa using hpresT 2 (by simp [lp64dPreservedRegs])
    have hspA : sA.reg 2 = e.cpu.reg 2 := by
      change sA.reg 2#5 = e.cpu.reg 2#5; rw [hsA_keep 2#5 (by decide)]; exact hspT
    have hspB : sB.reg 2 = e.cpu.reg 2 := by
      change sB.reg 2#5 = e.cpu.reg 2#5; rw [hsB_keep 2#5 (by decide)]; exact hspA
    have hmem_f : sF.mem = m := funext fun p => by rw [hsmF, hsmB, hsmA, hmemT, hmem0]
    have hst_f : sF.reg 10#5 = 0#64 := by rw [hsF_keep 10#5, hsB_a0]; rfl
    have hproj : Contract.project e sF (preT ++ tEvs) =
        { status := Status.OK, after := m, reads := [], writes := [], calls := [], effects := [], stack := 0, steps := traceLen a } := by
      have hall : ∀ ev ∈ preT ++ tEvs, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = e.cpu.reg 2 := by
        intro ev hev; rcases List.mem_append.mp hev with h1 | h2
        · exact hpreTEv ev h1
        · dsimp only [tEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with ⟨st, rfl | rfl | rfl, rfl⟩ <;> first | exact ⟨rfl, rfl, hspT⟩ | exact ⟨rfl, rfl, hspA⟩ | exact ⟨rfl, rfl, hspB⟩
      unfold Contract.project
      rw [dataBytes_eq_nil_of_all e false _ (fun ev hev => (hall ev hev).1),
        dataBytes_eq_nil_of_all e true _ (fun ev hev => (hall ev hev).1),
        calls_eq_nil_of_all e _ (fun ev hev => (hall ev hev).2.1),
        stackUse_eq_zero_of_sp e _ (fun ev hev => (hall ev hev).2.2),
        show (sF.reg 10).toNat = 0 from by simpa using congrArg BitVec.toNat hst_f,
        hmem_f, hlenFull]
      rfl
    have hretF : Contract.Returned e ⟨mF, sF⟩ := by
      refine ⟨?_, ?_⟩
      · change sF.pc = e.cpu.reg 1#5
        rw [hpcF, hsB_keep 1#5 (by decide), hsA_keep 1#5 (by decide), hraT]
      · intro r hr; obtain ⟨hne10, hne11, _, _, _⟩ := lp64dPreserved_ne r hr
        rw [hsF_keep _, hsB_keep _ hne10, hsA_keep _ hne11, hpresT r hr]
    have hokF : okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (sF.reg 11#5) := by
      apply okFlagMatches_of_ok
      · simpa [ha0] using hlt_ok
      · rw [hsF_keep 11#5, hsB_keep 11#5 (by decide), hsA_a1, ha0, ha1, ha2, ha0_nat, ha1_nat, ha2_nat, ← hflagT]
        by_cases h : sT.reg 11#5 = 0#64 <;> simp [h]
    exact ⟨⟨mF, sF⟩, tEvs, hrun, hproj, hlenFull, hretF, hokF⟩

  have tail26_det : ∀ (mT : SailMachine) (sT sT' : CPU) (preT : List Event),
      RegistersAgree mT sT → RegistersAgree mT sT' →
      Board e.base mT → CodeLoaded e.base 52 (paddedByte b50 b51) mT →
      sT.pc = e.base + BitVec.ofNat 64 0x26 → sT'.mem = e.cpu.mem → sT.reg 1#5 = e.cpu.reg 1#5 →
      decide (sT.reg 11#5 = 0#64) = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat →
      (∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 → preT.length + 3 = traceLen a →
      (∀ ev ∈ preT, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = e.cpu.reg 2) →
      ∀ {f : Final} {tailEvs : List Event}, FnRun mT sT' f.sail f.cpu tailEvs →
      Contract.project e f.cpu (preT ++ tailEvs) =
        { status := Status.OK, after := m, reads := [], writes := [], calls := [], effects := [], stack := 0, steps := traceLen a } ∧
      (preT ++ tailEvs).length = traceLen a ∧ Contract.Returned e f ∧
      okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5) := by
    intro mT sT sT' preT hagT hagT' hbdT hldT hpcT hmemT' hraT hflagT hpresT hlt_ok hlenT hpreTEv f tailEvs hrun
    have hT_eq := registersAgree_unique hagT' hagT
    have hpcT' : sT'.pc = e.base + BitVec.ofNat 64 0x26 := hT_eq.1.trans hpcT
    obtain ⟨mA, sA, hstTA, hagA, hbdA, hldA, hmmA, _, hpcA, hsA_a1, hsA_keep⟩ :=
      step_26 mT sT' e.base b50 b51 hagT' hbdT hldT hpcT'
    obtain ⟨sA', evsA, hevsA, hagA', hcmA', htailA⟩ := sailRun_step_inv (Or.inr rfl) hstTA hrun
    have hsA'_eq := registersAgree_unique hagA' hagA
    obtain ⟨mB, sB, hstAB, hagB, hbdB, hldB, hmmB, _, hpcB, hsB_a0, hsB_keep⟩ :=
      step_c_li_a0 mA sA e.base b50 b51 0x2a 0#6 0x4501#16 hagA hbdA hldA hpcA
        (by decide) (by decide) (by decide) (lh_2a b50 b51) (by decide) (dec_2a mA hbdA.bare)
    obtain ⟨sB', evsB, hevsB, hagB', hcmB', htailB⟩ := sailRun_step_inv (Or.inr rfl) hstAB htailA
    have hsB'_eq := registersAgree_unique hagB' hagB
    have hsB_ra : (sB.reg 1#5).toNat % 2 = 0 := by
      rw [hsB_keep 1#5 (by decide), hsA_keep 1#5 (by decide), hT_eq.2 1#5, hraT]; exact hra0
    obtain ⟨mF, sF, hstBF, hagF, hmmF, _, hpcF, hsF_keep⟩ :=
      step_ret_at mB sB e.base b50 b51 0x2c (by decide) (by decide) (by decide) (lh_2c b50 b51)
        hagB hbdB hldB hpcB hsB_ra
    obtain ⟨_, hevsF, hagF', hcmF'⟩ := sailRun_ret_inv (by decide) hstBF htailB
    have hsF'_eq := registersAgree_unique hagF' hagF
    have htEvs : tailEvs = [sT', sA', sB'].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none } := by
      rw [hevsA, hevsB, hevsF]; rfl
    have hlenFull : (preT ++ tailEvs).length = traceLen a := by simp [htEvs, hlenT]
    have hspT' : sT'.reg 2 = e.cpu.reg 2 := by
      change sT'.reg 2#5 = e.cpu.reg 2#5
      rw [hT_eq.2 2#5]; simpa using hpresT 2 (by simp [lp64dPreservedRegs])
    have hspA' : sA'.reg 2 = e.cpu.reg 2 := by
      change sA'.reg 2#5 = e.cpu.reg 2#5; rw [hsA'_eq.2 2#5, hsA_keep 2#5 (by decide)]; exact hspT'
    have hspB' : sB'.reg 2 = e.cpu.reg 2 := by
      change sB'.reg 2#5 = e.cpu.reg 2#5; rw [hsB'_eq.2 2#5, hsB_keep 2#5 (by decide), hsA_keep 2#5 (by decide)]; exact hspT'
    have hmem_f' : f.cpu.mem = m := funext fun p => by
      rw [(hcmF' hmmF).trans ((hcmB' hmmB).trans ((hcmA' hmmA).trans hmemT')), hmem0]
    have hst_f' : f.cpu.reg 10#5 = 0#64 := by rw [hsF'_eq.2 10#5, hsF_keep 10#5, hsB_a0]; rfl
    have hproj : Contract.project e f.cpu (preT ++ tailEvs) =
        { status := Status.OK, after := m, reads := [], writes := [], calls := [], effects := [], stack := 0, steps := traceLen a } := by
      have hall : ∀ ev ∈ preT ++ tailEvs, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = e.cpu.reg 2 := by
        intro ev hev; rcases List.mem_append.mp hev with h1 | h2
        · exact hpreTEv ev h1
        · rw [htEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with ⟨st, rfl | rfl | rfl, rfl⟩ <;> first | exact ⟨rfl, rfl, hspT'⟩ | exact ⟨rfl, rfl, hspA'⟩ | exact ⟨rfl, rfl, hspB'⟩
      unfold Contract.project
      rw [dataBytes_eq_nil_of_all e false _ (fun ev hev => (hall ev hev).1),
        dataBytes_eq_nil_of_all e true _ (fun ev hev => (hall ev hev).1),
        calls_eq_nil_of_all e _ (fun ev hev => (hall ev hev).2.1),
        stackUse_eq_zero_of_sp e _ (fun ev hev => (hall ev hev).2.2),
        show (f.cpu.reg 10).toNat = 0 from by simpa using congrArg BitVec.toNat hst_f',
        hmem_f', hlenFull]
      rfl
    have hret' : Contract.Returned e f := by
      refine ⟨?_, ?_⟩
      · change f.cpu.pc = e.cpu.reg 1#5
        rw [hsF'_eq.1, hpcF, hsB_keep 1#5 (by decide), hsA_keep 1#5 (by decide), hT_eq.2 1#5, hraT]
      · intro r hr; obtain ⟨hne10, hne11, _, _, _⟩ := lp64dPreserved_ne r hr
        rw [hsF'_eq.2 _, hsF_keep _, hsB_keep _ hne10, hsA_keep _ hne11, hT_eq.2 _, hpresT r hr]
    have hok' : okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5) := by
      apply okFlagMatches_of_ok
      · simpa [ha0] using hlt_ok
      · rw [hsF'_eq.2 11#5, hsF_keep 11#5, hsB_keep 11#5 (by decide), hsA_a1, hT_eq.2 11#5, ha0, ha1, ha2, ha0_nat, ha1_nat, ha2_nat, ← hflagT]
        by_cases h : sT.reg 11#5 = 0#64 <;> simp [h]
    exact ⟨hproj, hlenFull, hret', hok'⟩

  -- Common helper from pc = base + 0x08 (either 2 or 3 prefix steps already executed)
  have from08_run : ∀ (mM : SailMachine) (sM : CPU) (preEvs : List Event),
      RegistersAgree mM sM → Board e.base mM → CodeLoaded e.base 52 (paddedByte b50 b51) mM →
      sM.pc = e.base + BitVec.ofNat 64 0x08 → sM.mem = e.cpu.mem → sM.reg 1#5 = e.cpu.reg 1#5 →
      sM.reg 10#5 = a.parentGasLimit.toBitVec → sM.reg 11#5 = a.gasLimit.toBitVec →
      sM.reg 12#5 = a.targetGasLimit.toBitVec → sM.reg 13#5 = BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) →
      (∀ r ∈ lp64dPreservedRegs, sM.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      preEvs.length = (if a.parentGasLimit.toNat / 1024 = 0 then 2 else 3) →
      (∀ ev ∈ preEvs, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = e.cpu.reg 2) →
      ∃ f tailEvs, FnRun mM sM f.sail f.cpu tailEvs ∧
        Contract.project e f.cpu (preEvs ++ tailEvs) =
          { status := if maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW,
            after := m, reads := [], writes := [], calls := [], effects := [], stack := 0, steps := traceLen a } ∧
        (preEvs ++ tailEvs).length = traceLen a ∧ Contract.Returned e f ∧
        okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5) := by
    intro mM sM preEvs hagM hbdM hldM hpcM hmemM hraM haM0 haM1 haM2 haM3 hpresM hlenPre hpreEv
    obtain ⟨m3, s3, hstM3, hag3, hbd3, hld3, _, hsm3, hpc3, hs3_a4, hs3_keep⟩ :=
      step_rtype_sub_add mM sM e.base b50 b51 0x08 0x40d50733#32 13#5 10#5 14#5 .SUB
        hagM hbdM hldM hpcM (by decide) (by decide) (lw_08 b50 b51) (nrvc_08 b50 b51)
        (dec_08 mM hbdM.bare) (Or.inl rfl) (by decide)
    obtain ⟨m4, s4, hst34, hag4, hbd4, hld4, _, hsm4, hpc4, hs4_a5, hs4_keep⟩ :=
      step_rtype_sub_add m3 s3 e.base b50 b51 0x0c 0x00d507b3#32 13#5 10#5 15#5 .ADD
        hag3 hbd3 hld3 hpc3 (by decide) (by decide) (lw_0c b50 b51) (nrvc_0c b50 b51)
        (dec_0c m3 hbd3.bare) (Or.inr rfl) (by decide)
    obtain ⟨m5, s5, hst45, hag5, hbd5, hld5, _, hsm5, hpc5, hs5_keep⟩ :=
      step_bltu m4 s4 e.base b50 b51 0x10 0x2e 30#13 0x00a7ef63#32 10#5 15#5
        hag4 hbd4 hld4 hpc4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lw_10 b50 b51) (nrvc_10 b50 b51) (dec_10 m4 hbd4.bare)
    have hs4_a0 : s4.reg 10#5 = a.parentGasLimit.toBitVec := by rw [hs4_keep 10#5 (by decide), hs3_keep 10#5 (by decide), haM0]
    have hs4_a1 : s4.reg 11#5 = a.gasLimit.toBitVec := by rw [hs4_keep 11#5 (by decide), hs3_keep 11#5 (by decide), haM1]
    have hs4_a2 : s4.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs4_keep 12#5 (by decide), hs3_keep 12#5 (by decide), haM2]
    have hs4_a4 : s4.reg 14#5 = a.parentGasLimit.toBitVec - BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := by
      rw [hs4_keep 14#5 (by decide), hs3_a4, haM0, haM3]
    have hs4_a5 : s4.reg 15#5 = a.parentGasLimit.toBitVec + BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := by
      rw [hs4_a5, hs3_keep 10#5 (by decide), hs3_keep 13#5 (by decide), haM0, haM3]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_keep 1#5 (by decide), hs3_keep 1#5 (by decide), hraM]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      obtain ⟨_, _, _, hne14, hne15⟩ := lp64dPreserved_ne r hr
      rw [hs4_keep _ hne15, hs3_keep _ hne14, hpresM r hr]
    have hstep_le := maxStep_le a.parentGasLimit.toNat
    have hplt : a.parentGasLimit.toNat < 2 ^ 64 := a.parentGasLimit.toBitVec.isLt
    have hstep_lt : maxStep a.parentGasLimit.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hstep_le hplt
    have hov_iff : (s4.reg 15#5).toNat < (s4.reg 10#5).toNat ↔ 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat := by
      rw [hs4_a5, hs4_a0, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [ha0_nat, Nat.mod_eq_of_lt hstep_lt]; unfold maxGasLimit; omega
    have hspM : sM.reg 2 = e.cpu.reg 2 := by simpa using hpresM 2 (by simp [lp64dPreservedRegs])
    have hsp3 : s3.reg 2 = e.cpu.reg 2 := by change s3.reg 2#5 = e.cpu.reg 2#5; rw [hs3_keep 2#5 (by decide)]; exact hspM
    have hsp4 : s4.reg 2 = e.cpu.reg 2 := by change s4.reg 2#5 = e.cpu.reg 2#5; rw [hs4_keep 2#5 (by decide)]; exact hsp3
    have hsp5 : s5.reg 2 = e.cpu.reg 2 := by change s5.reg 2#5 = e.cpu.reg 2#5; rw [hs5_keep 2#5]; exact hsp4
    by_cases hov : 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat
    · have hnot : ¬(maxGasLimit a.parentGasLimit.toNat < 2 ^ 64) := by omega
      have hlt_t := hov_iff.mpr hov
      have hpc5' : s5.pc = e.base + BitVec.ofNat 64 0x2e := by rw [hpc5]; simp only [hlt_t, ↓reduceIte]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_keep 1#5, hs4_ra]
      obtain ⟨m6, s6, hst56, hag6, hbd6, hld6, _, hsm6, hpc6, hs6_a0, hs6_keep⟩ :=
        step_c_li_a0 m5 s5 e.base b50 b51 0x2e 4#6 0x4511#16 hag5 hbd5 hld5 hpc5'
          (by decide) (by decide) (by decide) (lh_2e b50 b51) (by decide) (dec_2e m5 hbd5.bare)
      have hs6_ra : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_keep 1#5 (by decide), hs5_ra]; exact hra0
      obtain ⟨mF, sF, hst6F, hagF, _, hsmF, hpcF, hsF_keep⟩ :=
        step_ret_at m6 s6 e.base b50 b51 0x30 (by decide) (by decide) (by decide) (lh_30 b50 b51)
          hag6 hbd6 hld6 hpc6 hs6_ra
      have hsp6 : s6.reg 2 = e.cpu.reg 2 := by change s6.reg 2#5 = e.cpu.reg 2#5; rw [hs6_keep 2#5 (by decide)]; exact hsp5
      let tEvs : List Event := [sM, s3, s4, s5, s6].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
      have hrun : FnRun mM sM mF sF tEvs :=
        .step (Or.inr rfl) hstM3 hag3 (fun _ => hsm3)
          (.step (Or.inr rfl) hst34 hag4 (fun _ => hsm4)
          (.step (Or.inr rfl) hst45 hag5 (fun _ => hsm5)
          (.step (Or.inr rfl) hst56 hag6 (fun _ => hsm6) (.ret rfl hst6F hagF (fun _ => hsmF)))))
      have hlenFull : (preEvs ++ tEvs).length = traceLen a := by simp [tEvs, hlenPre, traceLen, hov]
      have hmem_f : sF.mem = m := funext fun p => by rw [hsmF, hsm6, hsm5, hsm4, hsm3, hmemM, hmem0]
      have hst_f : sF.reg 10#5 = 4#64 := by rw [hsF_keep 10#5, hs6_a0]; rfl
      have hproj : Contract.project e sF (preEvs ++ tEvs) =
          { status := if maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW,
            after := m, reads := [], writes := [], calls := [], effects := [], stack := 0, steps := traceLen a } := by
        have hall : ∀ ev ∈ preEvs ++ tEvs, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = e.cpu.reg 2 := by
          intro ev hev; rcases List.mem_append.mp hev with h1 | h2
          · exact hpreEv ev h1
          · dsimp only [tEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with ⟨st, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
              first | exact ⟨rfl, rfl, hspM⟩ | exact ⟨rfl, rfl, hsp3⟩ | exact ⟨rfl, rfl, hsp4⟩ | exact ⟨rfl, rfl, hsp5⟩ | exact ⟨rfl, rfl, hsp6⟩
        unfold Contract.project
        rw [dataBytes_eq_nil_of_all e false _ (fun ev hev => (hall ev hev).1),
          dataBytes_eq_nil_of_all e true _ (fun ev hev => (hall ev hev).1),
          calls_eq_nil_of_all e _ (fun ev hev => (hall ev hev).2.1),
          stackUse_eq_zero_of_sp e _ (fun ev hev => (hall ev hev).2.2),
          show (sF.reg 10).toNat = 4 from by simpa using congrArg BitVec.toNat hst_f,
          hmem_f, hlenFull]
        simp [hnot, Status.INVALID_OVERFLOW]
      have hretF : Contract.Returned e ⟨mF, sF⟩ := by
        refine ⟨?_, ?_⟩
        · change sF.pc = e.cpu.reg 1#5; rw [hpcF, hs6_keep 1#5 (by decide), hs5_keep 1#5, hs4_ra]
        · intro r hr; obtain ⟨hne10, _, _, hne14, hne15⟩ := lp64dPreserved_ne r hr
          rw [hsF_keep _, hs6_keep _ hne10, hs5_keep _, hs4_keep _ hne15, hs3_keep _ hne14, hpresM r hr]
      have hokF : okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (sF.reg 11#5) := by
        apply okFlagMatches_of_overflow; simpa [ha0] using hov
      exact ⟨⟨mF, sF⟩, tEvs, hrun, hproj, hlenFull, hretF, hokF⟩
    · have hlt_ok : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 := by omega
      have hnot_ov : ¬((s4.reg 15#5).toNat < (s4.reg 10#5).toNat) := fun h => hov (hov_iff.mp h)
      have hpc5' : s5.pc = e.base + BitVec.ofNat 64 0x14 := by rw [hpc5]; simp only [hnot_ov, ↓reduceIte]
      have hmin_lt : minGasLimit a.parentGasLimit.toNat < 2 ^ 64 := by unfold minGasLimit; omega
      have ha4_nat : (s5.reg 14#5).toNat = minGasLimit a.parentGasLimit.toNat := by
        rw [hs5_keep 14#5, hs4_a4]
        have hle : BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) ≤ a.parentGasLimit.toBitVec := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt, ha0_nat]; exact hstep_le
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt, ha0_nat]; rfl
      have ha5_nat : (s5.reg 15#5).toNat = maxGasLimit a.parentGasLimit.toNat := by
        rw [hs5_keep 15#5, hs4_a5, BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [ha0_nat]
        rw [Nat.mod_eq_of_lt hstep_lt, Nat.mod_eq_of_lt (by simpa [maxGasLimit] using hlt_ok)]; rfl
      have ha4_eq : s5.reg 14#5 = BitVec.ofNat 64 (minGasLimit a.parentGasLimit.toNat) :=
        BitVec.eq_of_toNat_eq (by rw [ha4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt])
      have ha5_eq : s5.reg 15#5 = BitVec.ofNat 64 (maxGasLimit a.parentGasLimit.toNat) :=
        BitVec.eq_of_toNat_eq (by rw [ha5_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_ok])
      have hs5_a1 : s5.reg 11#5 = a.gasLimit.toBitVec := by rw [hs5_keep 11#5, hs4_a1]
      have hs5_a2 : s5.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs5_keep 12#5, hs4_a2]
      have hs5_ra : s5.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5_keep 1#5, hs4_ra]
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hsm5, hsm4, hsm3, hmemM]
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
        rw [hs5_keep _, hs4_pres r hr]
      obtain ⟨m6, s6, hst56, hag6, hbd6, hld6, _, hsm6, hpc6, hs6_keep⟩ :=
        step_bltu m5 s5 e.base b50 b51 0x14 0x20 12#13 0x00e66663#32 14#5 12#5
          hag5 hbd5 hld5 hpc5' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lw_14 b50 b51) (nrvc_14 b50 b51) (dec_14 m5 hbd5.bare)
      have hsp6 : s6.reg 2 = e.cpu.reg 2 := by change s6.reg 2#5 = e.cpu.reg 2#5; rw [hs6_keep 2#5]; exact hsp5
      by_cases hlow : a.targetGasLimit.toNat < minGasLimit a.parentGasLimit.toNat
      · have hlt_low : (s5.reg 12#5).toNat < (s5.reg 14#5).toNat := by rw [hs5_a2, ha4_nat, ha2_nat]; exact hlow
        have hpc6' : s6.pc = e.base + BitVec.ofNat 64 0x20 := by rw [hpc6]; simp only [hlt_low, ↓reduceIte]
        obtain ⟨m7, s7, hst67, hag7, hbd7, hld7, _, hsm7, hpc7, hs7_a1, hs7_keep⟩ :=
          step_c_sub m6 s6 e.base b50 b51 0x20 0x8d99#16 3#3 6#3 11#5 14#5
            hag6 hbd6 hld6 hpc6' (by decide) (by decide) (by decide) (lh_20 b50 b51) (by decide)
            rfl rfl (by decide) (dec_20 m6 hbd6.bare)
        obtain ⟨m8, s8, hst78, hag8, hbd8, hld8, _, hsm8, hpc8, hs8_keep⟩ :=
          step_c_j m7 s7 e.base b50 b51 0x22 0x26 2#11 0xa011#16
            hag7 hbd7 hld7 hpc7 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (lh_22 b50 b51) (by decide) (dec_22 m7 hbd7.bare)
        have hsp7 : s7.reg 2 = e.cpu.reg 2 := by change s7.reg 2#5 = e.cpu.reg 2#5; rw [hs7_keep 2#5 (by decide)]; exact hsp6
        have hs8_flag : decide (s8.reg 11#5 = 0#64) = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
          rw [hs8_keep 11#5, hs7_a1, hs6_keep 11#5, hs6_keep 14#5, hs5_a1, ha4_eq]
          unfold expectedFlagNat; simp only [hlow, ↓reduceIte]
          rw [bv_sub_eq_zero_iff_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt, ha1_nat]
        have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
          obtain ⟨_, hne11, _, _, _⟩ := lp64dPreserved_ne r hr
          rw [hs8_keep _, hs7_keep _ hne11, hs6_keep _, hs5_pres r hr]
        have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_keep 1#5, hs7_keep 1#5 (by decide), hs6_keep 1#5, hs5_ra]
        have hs8_mem : s8.mem = e.cpu.mem := by rw [hsm8, hsm7, hsm6, hs5_mem]
        let midEvs : List Event := [sM, s3, s4, s5, s6, s7].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
        obtain ⟨f, tailEvs, hrunT, hprojT, hlenT, hretT, hokT⟩ := tail26_run m8 s8 (preEvs ++ midEvs)
          hag8 hbd8 hld8 hpc8 hs8_mem hs8_ra hs8_flag hs8_pres hlt_ok (by simp [midEvs, hlenPre, traceLen, hov, hlow])
          (fun ev hev => by
            rcases List.mem_append.mp hev with h1 | h2
            · exact hpreEv ev h1
            · dsimp only [midEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with ⟨st, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
                first | exact ⟨rfl, rfl, hspM⟩ | exact ⟨rfl, rfl, hsp3⟩ | exact ⟨rfl, rfl, hsp4⟩ | exact ⟨rfl, rfl, hsp5⟩ | exact ⟨rfl, rfl, hsp6⟩ | exact ⟨rfl, rfl, hsp7⟩)
        have hrun : FnRun mM sM f.sail f.cpu (midEvs ++ tailEvs) :=
          .step (Or.inr rfl) hstM3 hag3 (fun _ => hsm3)
            (.step (Or.inr rfl) hst34 hag4 (fun _ => hsm4)
            (.step (Or.inr rfl) hst45 hag5 (fun _ => hsm5)
            (.step (Or.inr rfl) hst56 hag6 (fun _ => hsm6)
            (.step (Or.inr rfl) hst67 hag7 (fun _ => hsm7)
            (.step (Or.inr rfl) hst78 hag8 (fun _ => hsm8) hrunT)))))
        refine ⟨f, midEvs ++ tailEvs, hrun, ?_, ?_, hretT, hokT⟩
        · simpa [List.append_assoc, hlt_ok] using hprojT
        · simpa [List.append_assoc] using hlenT
      · have hnot_low : ¬((s5.reg 12#5).toNat < (s5.reg 14#5).toNat) := by rw [hs5_a2, ha4_nat, ha2_nat]; exact hlow
        have hpc6' : s6.pc = e.base + BitVec.ofNat 64 0x18 := by rw [hpc6]; simp only [hnot_low, ↓reduceIte]
        obtain ⟨m7, s7, hst67, hag7, hbd7, hld7, _, hsm7, hpc7, hs7_keep⟩ :=
          step_bltu m6 s6 e.base b50 b51 0x18 0x24 12#13 0x00c7e663#32 12#5 15#5
            hag6 hbd6 hld6 hpc6' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lw_18 b50 b51) (nrvc_18 b50 b51) (dec_18 m6 hbd6.bare)
        have hsp7 : s7.reg 2 = e.cpu.reg 2 := by change s7.reg 2#5 = e.cpu.reg 2#5; rw [hs7_keep 2#5]; exact hsp6
        have hs6_a1 : s6.reg 11#5 = a.gasLimit.toBitVec := by rw [hs6_keep 11#5, hs5_a1]
        have hs6_a2 : s6.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs6_keep 12#5, hs5_a2]
        have hs6_a5 : s6.reg 15#5 = BitVec.ofNat 64 (maxGasLimit a.parentGasLimit.toNat) := by rw [hs6_keep 15#5, ha5_eq]
        have hs6_a5_nat : (s6.reg 15#5).toNat = maxGasLimit a.parentGasLimit.toNat := by rw [hs6_keep 15#5, ha5_nat]
        have hs6_ra : s6.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6_keep 1#5, hs5_ra]
        have hs6_mem : s6.mem = e.cpu.mem := by rw [hsm6, hs5_mem]
        have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
          rw [hs6_keep _, hs5_pres r hr]
        by_cases hhigh : maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat
        · have hlt_high : (s6.reg 15#5).toNat < (s6.reg 12#5).toNat := by rw [hs6_a5_nat, hs6_a2, ha2_nat]; exact hhigh
          have hpc7' : s7.pc = e.base + BitVec.ofNat 64 0x24 := by rw [hpc7]; simp only [hlt_high, ↓reduceIte]
          obtain ⟨m8, s8, hst78, hag8, hbd8, hld8, _, hsm8, hpc8, hs8_a1, hs8_keep⟩ :=
            step_c_sub m7 s7 e.base b50 b51 0x24 0x8d9d#16 3#3 7#3 11#5 15#5
              hag7 hbd7 hld7 hpc7' (by decide) (by decide) (by decide) (lh_24 b50 b51) (by decide)
              rfl rfl (by decide) (dec_24 m7 hbd7.bare)
          have hs8_flag : decide (s8.reg 11#5 = 0#64) = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
            rw [hs8_a1, hs7_keep 11#5, hs7_keep 15#5, hs6_a1, hs6_a5]
            unfold expectedFlagNat; simp only [hlow, hhigh, ↓reduceIte]
            rw [bv_sub_eq_zero_iff_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_ok, ha1_nat]
          have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
            obtain ⟨_, hne11, _, _, _⟩ := lp64dPreserved_ne r hr
            rw [hs8_keep _ hne11, hs7_keep _, hs6_pres r hr]
          have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_keep 1#5 (by decide), hs7_keep 1#5, hs6_ra]
          have hs8_mem : s8.mem = e.cpu.mem := by rw [hsm8, hsm7, hs6_mem]
          let midEvs : List Event := [sM, s3, s4, s5, s6, s7].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
          obtain ⟨f, tailEvs, hrunT, hprojT, hlenT, hretT, hokT⟩ := tail26_run m8 s8 (preEvs ++ midEvs)
            hag8 hbd8 hld8 hpc8 hs8_mem hs8_ra hs8_flag hs8_pres hlt_ok (by simp [midEvs, hlenPre, traceLen, hov, hlow, hhigh])
            (fun ev hev => by
              rcases List.mem_append.mp hev with h1 | h2
              · exact hpreEv ev h1
              · dsimp only [midEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with ⟨st, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
                  first | exact ⟨rfl, rfl, hspM⟩ | exact ⟨rfl, rfl, hsp3⟩ | exact ⟨rfl, rfl, hsp4⟩ | exact ⟨rfl, rfl, hsp5⟩ | exact ⟨rfl, rfl, hsp6⟩ | exact ⟨rfl, rfl, hsp7⟩)
          have hrun : FnRun mM sM f.sail f.cpu (midEvs ++ tailEvs) :=
            .step (Or.inr rfl) hstM3 hag3 (fun _ => hsm3)
              (.step (Or.inr rfl) hst34 hag4 (fun _ => hsm4)
              (.step (Or.inr rfl) hst45 hag5 (fun _ => hsm5)
              (.step (Or.inr rfl) hst56 hag6 (fun _ => hsm6)
              (.step (Or.inr rfl) hst67 hag7 (fun _ => hsm7)
              (.step (Or.inr rfl) hst78 hag8 (fun _ => hsm8) hrunT)))))
          refine ⟨f, midEvs ++ tailEvs, hrun, ?_, ?_, hretT, hokT⟩
          · simpa [List.append_assoc, hlt_ok] using hprojT
          · simpa [List.append_assoc] using hlenT
        · have hnot_high : ¬((s6.reg 15#5).toNat < (s6.reg 12#5).toNat) := by rw [hs6_a5_nat, hs6_a2, ha2_nat]; exact hhigh
          have hpc7' : s7.pc = e.base + BitVec.ofNat 64 0x1c := by rw [hpc7]; simp only [hnot_high, ↓reduceIte]
          obtain ⟨m8, s8, hst78, hag8, hbd8, hld8, _, hsm8, hpc8, hs8_a1, hs8_keep⟩ :=
            step_c_sub m7 s7 e.base b50 b51 0x1c 0x8d91#16 3#3 4#3 11#5 12#5
              hag7 hbd7 hld7 hpc7' (by decide) (by decide) (by decide) (lh_1c b50 b51) (by decide)
              rfl rfl (by decide) (dec_1c m7 hbd7.bare)
          obtain ⟨m9, s9, hst89, hag9, hbd9, hld9, _, hsm9, hpc9, hs9_keep⟩ :=
            step_c_j m8 s8 e.base b50 b51 0x1e 0x26 4#11 0xa021#16
              hag8 hbd8 hld8 hpc8 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (lh_1e b50 b51) (by decide) (dec_1e m8 hbd8.bare)
          have hsp8 : s8.reg 2 = e.cpu.reg 2 := by change s8.reg 2#5 = e.cpu.reg 2#5; rw [hs8_keep 2#5 (by decide)]; exact hsp7
          have hs9_flag : decide (s9.reg 11#5 = 0#64) = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
            rw [hs9_keep 11#5, hs8_a1, hs7_keep 11#5, hs7_keep 12#5, hs6_a1, hs6_a2]
            unfold expectedFlagNat; simp only [hlow, hhigh, ↓reduceIte]
            rw [bv_sub_eq_zero_iff_toNat, ha1_nat, ha2_nat]
          have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
            obtain ⟨_, hne11, _, _, _⟩ := lp64dPreserved_ne r hr
            rw [hs9_keep _, hs8_keep _ hne11, hs7_keep _, hs6_pres r hr]
          have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
            rw [hs9_keep 1#5, hs8_keep 1#5 (by decide), hs7_keep 1#5, hs6_ra]
          have hs9_mem : s9.mem = e.cpu.mem := by rw [hsm9, hsm8, hsm7, hs6_mem]
          let midEvs : List Event := [sM, s3, s4, s5, s6, s7, s8].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
          obtain ⟨f, tailEvs, hrunT, hprojT, hlenT, hretT, hokT⟩ := tail26_run m9 s9 (preEvs ++ midEvs)
            hag9 hbd9 hld9 hpc9 hs9_mem hs9_ra hs9_flag hs9_pres hlt_ok (by simp [midEvs, hlenPre, traceLen, hov, hlow, hhigh])
            (fun ev hev => by
              rcases List.mem_append.mp hev with h1 | h2
              · exact hpreEv ev h1
              · dsimp only [midEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with ⟨st, rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
                  first | exact ⟨rfl, rfl, hspM⟩ | exact ⟨rfl, rfl, hsp3⟩ | exact ⟨rfl, rfl, hsp4⟩ | exact ⟨rfl, rfl, hsp5⟩ | exact ⟨rfl, rfl, hsp6⟩ | exact ⟨rfl, rfl, hsp7⟩ | exact ⟨rfl, rfl, hsp8⟩)
          have hrun : FnRun mM sM f.sail f.cpu (midEvs ++ tailEvs) :=
            .step (Or.inr rfl) hstM3 hag3 (fun _ => hsm3)
              (.step (Or.inr rfl) hst34 hag4 (fun _ => hsm4)
              (.step (Or.inr rfl) hst45 hag5 (fun _ => hsm5)
              (.step (Or.inr rfl) hst56 hag6 (fun _ => hsm6)
              (.step (Or.inr rfl) hst67 hag7 (fun _ => hsm7)
              (.step (Or.inr rfl) hst78 hag8 (fun _ => hsm8)
              (.step (Or.inr rfl) hst89 hag9 (fun _ => hsm9) hrunT))))))
          refine ⟨f, midEvs ++ tailEvs, hrun, ?_, ?_, hretT, hokT⟩
          · simpa [List.append_assoc, hlt_ok] using hprojT
          · simpa [List.append_assoc] using hlenT

  have from08_det : ∀ (mM : SailMachine) (sM sM' : CPU) (preEvs : List Event),
      RegistersAgree mM sM → RegistersAgree mM sM' →
      Board e.base mM → CodeLoaded e.base 52 (paddedByte b50 b51) mM →
      sM.pc = e.base + BitVec.ofNat 64 0x08 → sM'.mem = e.cpu.mem → sM.reg 1#5 = e.cpu.reg 1#5 →
      sM.reg 10#5 = a.parentGasLimit.toBitVec → sM.reg 11#5 = a.gasLimit.toBitVec →
      sM.reg 12#5 = a.targetGasLimit.toBitVec → sM.reg 13#5 = BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) →
      (∀ r ∈ lp64dPreservedRegs, sM.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      preEvs.length = (if a.parentGasLimit.toNat / 1024 = 0 then 2 else 3) →
      (∀ ev ∈ preEvs, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = e.cpu.reg 2) →
      ∀ {f : Final} {tailEvs : List Event}, FnRun mM sM' f.sail f.cpu tailEvs →
      Contract.project e f.cpu (preEvs ++ tailEvs) =
        { status := if maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW,
          after := m, reads := [], writes := [], calls := [], effects := [], stack := 0, steps := traceLen a } ∧
      (preEvs ++ tailEvs).length = traceLen a ∧ Contract.Returned e f ∧
      okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5) := by
    intro mM sM sM' preEvs hagM hagM' hbdM hldM hpcM hmemM' hraM haM0 haM1 haM2 haM3 hpresM hlenPre hpreEv f tailEvs hrun
    have hM_eq := registersAgree_unique hagM' hagM
    have hpcM' : sM'.pc = e.base + BitVec.ofNat 64 0x08 := hM_eq.1.trans hpcM
    obtain ⟨m3, s3, hstM3, hag3, hbd3, hld3, hmm3, _, hpc3, hs3_a4, hs3_keep⟩ :=
      step_rtype_sub_add mM sM' e.base b50 b51 0x08 0x40d50733#32 13#5 10#5 14#5 .SUB
        hagM' hbdM hldM hpcM' (by decide) (by decide) (lw_08 b50 b51) (nrvc_08 b50 b51)
        (dec_08 mM hbdM.bare) (Or.inl rfl) (by decide)
    obtain ⟨s3', evs3, hevs3, hag3', hcm3', htail3⟩ := sailRun_step_inv (Or.inr rfl) hstM3 hrun
    have hs3'_eq := registersAgree_unique hag3' hag3
    obtain ⟨m4, s4, hst34, hag4, hbd4, hld4, hmm4, _, hpc4, hs4_a5, hs4_keep⟩ :=
      step_rtype_sub_add m3 s3 e.base b50 b51 0x0c 0x00d507b3#32 13#5 10#5 15#5 .ADD
        hag3 hbd3 hld3 hpc3 (by decide) (by decide) (lw_0c b50 b51) (nrvc_0c b50 b51)
        (dec_0c m3 hbd3.bare) (Or.inr rfl) (by decide)
    obtain ⟨s4', evs4, hevs4, hag4', hcm4', htail4⟩ := sailRun_step_inv (Or.inr rfl) hst34 htail3
    have hs4'_eq := registersAgree_unique hag4' hag4
    obtain ⟨m5, s5, hst45, hag5, hbd5, hld5, hmm5, _, hpc5, hs5_keep⟩ :=
      step_bltu m4 s4 e.base b50 b51 0x10 0x2e 30#13 0x00a7ef63#32 10#5 15#5
        hag4 hbd4 hld4 hpc4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lw_10 b50 b51) (nrvc_10 b50 b51) (dec_10 m4 hbd4.bare)
    obtain ⟨s5', evs5, hevs5, hag5', hcm5', htail5⟩ := sailRun_step_inv (Or.inr rfl) hst45 htail4
    have hs5'_eq := registersAgree_unique hag5' hag5
    have hs4_a0 : s4.reg 10#5 = a.parentGasLimit.toBitVec := by rw [hs4_keep 10#5 (by decide), hs3_keep 10#5 (by decide), hM_eq.2 10#5, haM0]
    have hs4_a1 : s4.reg 11#5 = a.gasLimit.toBitVec := by rw [hs4_keep 11#5 (by decide), hs3_keep 11#5 (by decide), hM_eq.2 11#5, haM1]
    have hs4_a2 : s4.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs4_keep 12#5 (by decide), hs3_keep 12#5 (by decide), hM_eq.2 12#5, haM2]
    have hs4_a4 : s4.reg 14#5 = a.parentGasLimit.toBitVec - BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := by
      rw [hs4_keep 14#5 (by decide), hs3_a4, hM_eq.2 10#5, hM_eq.2 13#5, haM0, haM3]
    have hs4_a5 : s4.reg 15#5 = a.parentGasLimit.toBitVec + BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := by
      rw [hs4_a5, hs3_keep 10#5 (by decide), hs3_keep 13#5 (by decide), hM_eq.2 10#5, hM_eq.2 13#5, haM0, haM3]
    have hs4_ra : s4.reg 1#5 = e.cpu.reg 1#5 := by rw [hs4_keep 1#5 (by decide), hs3_keep 1#5 (by decide), hM_eq.2 1#5, hraM]
    have hs4_pres : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
      obtain ⟨_, _, _, hne14, hne15⟩ := lp64dPreserved_ne r hr
      rw [hs4_keep _ hne15, hs3_keep _ hne14, hM_eq.2 _, hpresM r hr]
    have hstep_le := maxStep_le a.parentGasLimit.toNat
    have hplt : a.parentGasLimit.toNat < 2 ^ 64 := a.parentGasLimit.toBitVec.isLt
    have hstep_lt : maxStep a.parentGasLimit.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hstep_le hplt
    have hov_iff : (s4.reg 15#5).toNat < (s4.reg 10#5).toNat ↔ 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat := by
      rw [hs4_a5, hs4_a0, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [ha0_nat, Nat.mod_eq_of_lt hstep_lt]; unfold maxGasLimit; omega
    have hspM' : sM'.reg 2 = e.cpu.reg 2 := by change sM'.reg 2#5 = e.cpu.reg 2#5; rw [hM_eq.2 2#5]; simpa using hpresM 2 (by simp [lp64dPreservedRegs])
    have hsp3' : s3'.reg 2 = e.cpu.reg 2 := by change s3'.reg 2#5 = e.cpu.reg 2#5; rw [hs3'_eq.2 2#5, hs3_keep 2#5 (by decide)]; exact hspM'
    have hsp4' : s4'.reg 2 = e.cpu.reg 2 := by change s4'.reg 2#5 = e.cpu.reg 2#5; rw [hs4'_eq.2 2#5, hs4_keep 2#5 (by decide), hs3_keep 2#5 (by decide)]; exact hspM'
    have hsp5' : s5'.reg 2 = e.cpu.reg 2 := by change s5'.reg 2#5 = e.cpu.reg 2#5; rw [hs5'_eq.2 2#5, hs5_keep 2#5, hs4_keep 2#5 (by decide), hs3_keep 2#5 (by decide)]; exact hspM'
    have hmem5' : s5'.mem = e.cpu.mem := (hcm5' hmm5).trans ((hcm4' hmm4).trans ((hcm3' hmm3).trans hmemM'))
    by_cases hov : 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat
    · have hnot : ¬(maxGasLimit a.parentGasLimit.toNat < 2 ^ 64) := by omega
      have hlt_t := hov_iff.mpr hov
      have hpc5' : s5.pc = e.base + BitVec.ofNat 64 0x2e := by rw [hpc5]; simp only [hlt_t, ↓reduceIte]
      have hpc5'' : s5'.pc = e.base + BitVec.ofNat 64 0x2e := hs5'_eq.1.trans hpc5'
      obtain ⟨m6, s6, hst56, hag6, hbd6, hld6, hmm6, _, hpc6, hs6_a0, hs6_keep⟩ :=
        step_c_li_a0 m5 s5' e.base b50 b51 0x2e 4#6 0x4511#16 hag5' hbd5 hld5 hpc5''
          (by decide) (by decide) (by decide) (lh_2e b50 b51) (by decide) (dec_2e m5 hbd5.bare)
      obtain ⟨s6', evs6, hevs6, hag6', hcm6', htail6⟩ := sailRun_step_inv (Or.inr rfl) hst56 htail5
      have hs6'_eq := registersAgree_unique hag6' hag6
      have hs6_ra : (s6.reg 1#5).toNat % 2 = 0 := by rw [hs6_keep 1#5 (by decide), hs5'_eq.2 1#5, hs5_keep 1#5, hs4_ra]; exact hra0
      obtain ⟨mF, sF, hst6F, hagF, hmmF, _, hpcF, hsF_keep⟩ :=
        step_ret_at m6 s6 e.base b50 b51 0x30 (by decide) (by decide) (by decide) (lh_30 b50 b51)
          hag6 hbd6 hld6 hpc6 hs6_ra
      obtain ⟨_, hevsF, hagF', hcmF'⟩ := sailRun_ret_inv (by decide) hst6F htail6
      have hsF'_eq := registersAgree_unique hagF' hagF
      have hsp6' : s6'.reg 2 = e.cpu.reg 2 := by change s6'.reg 2#5 = e.cpu.reg 2#5; rw [hs6'_eq.2 2#5, hs6_keep 2#5 (by decide)]; exact hsp5'
      have htEvs : tailEvs = [sM', s3', s4', s5', s6'].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none } := by
        rw [hevs3, hevs4, hevs5, hevs6, hevsF]; rfl
      have hlenFull : (preEvs ++ tailEvs).length = traceLen a := by simp [htEvs, hlenPre, traceLen, hov]
      have hmem_f' : f.cpu.mem = m := funext fun p => by
        rw [(hcmF' hmmF).trans ((hcm6' hmm6).trans hmem5'), hmem0]
      have hst_f' : f.cpu.reg 10#5 = 4#64 := by rw [hsF'_eq.2 10#5, hsF_keep 10#5, hs6_a0]; rfl
      have hproj : Contract.project e f.cpu (preEvs ++ tailEvs) =
          { status := if maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW,
            after := m, reads := [], writes := [], calls := [], effects := [], stack := 0, steps := traceLen a } := by
        have hall : ∀ ev ∈ preEvs ++ tailEvs, ev.accesses = [] ∧ ev.target = none ∧ ev.sp = e.cpu.reg 2 := by
          intro ev hev; rcases List.mem_append.mp hev with h1 | h2
          · exact hpreEv ev h1
          · rw [htEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with ⟨st, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
              first | exact ⟨rfl, rfl, hspM'⟩ | exact ⟨rfl, rfl, hsp3'⟩ | exact ⟨rfl, rfl, hsp4'⟩ | exact ⟨rfl, rfl, hsp5'⟩ | exact ⟨rfl, rfl, hsp6'⟩
        unfold Contract.project
        rw [dataBytes_eq_nil_of_all e false _ (fun ev hev => (hall ev hev).1),
          dataBytes_eq_nil_of_all e true _ (fun ev hev => (hall ev hev).1),
          calls_eq_nil_of_all e _ (fun ev hev => (hall ev hev).2.1),
          stackUse_eq_zero_of_sp e _ (fun ev hev => (hall ev hev).2.2),
          show (f.cpu.reg 10).toNat = 4 from by simpa using congrArg BitVec.toNat hst_f',
          hmem_f', hlenFull]
        simp [hnot, Status.INVALID_OVERFLOW]
      have hret' : Contract.Returned e f := by
        refine ⟨?_, ?_⟩
        · change f.cpu.pc = e.cpu.reg 1#5; rw [hsF'_eq.1, hpcF, hs6_keep 1#5 (by decide), hs5'_eq.2 1#5, hs5_keep 1#5, hs4_ra]
        · intro r hr; obtain ⟨hne10, _, _, hne14, hne15⟩ := lp64dPreserved_ne r hr
          rw [hsF'_eq.2 _, hsF_keep _, hs6_keep _ hne10, hs5'_eq.2 _, hs5_keep _, hs4_keep _ hne15, hs3_keep _ hne14, hM_eq.2 _, hpresM r hr]
      have hok' : okFlagMatches (e.cpu.reg 10#5) (e.cpu.reg 11#5) (e.cpu.reg 12#5) (f.cpu.reg 11#5) := by
        apply okFlagMatches_of_overflow; simpa [ha0] using hov
      exact ⟨hproj, hlenFull, hret', hok'⟩
    · have hlt_ok : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 := by omega
      have hnot_ov : ¬((s4.reg 15#5).toNat < (s4.reg 10#5).toNat) := fun h => hov (hov_iff.mp h)
      have hpc5' : s5.pc = e.base + BitVec.ofNat 64 0x14 := by rw [hpc5]; simp only [hnot_ov, ↓reduceIte]
      have hpc5'' : s5'.pc = e.base + BitVec.ofNat 64 0x14 := hs5'_eq.1.trans hpc5'
      have hmin_lt : minGasLimit a.parentGasLimit.toNat < 2 ^ 64 := by unfold minGasLimit; omega
      have ha4_nat : (s5'.reg 14#5).toNat = minGasLimit a.parentGasLimit.toNat := by
        rw [hs5'_eq.2 14#5, hs5_keep 14#5, hs4_a4]
        have hle : BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) ≤ a.parentGasLimit.toBitVec := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt, ha0_nat]; exact hstep_le
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt, ha0_nat]; rfl
      have ha5_nat : (s5'.reg 15#5).toNat = maxGasLimit a.parentGasLimit.toNat := by
        rw [hs5'_eq.2 15#5, hs5_keep 15#5, hs4_a5, BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [ha0_nat]
        rw [Nat.mod_eq_of_lt hstep_lt, Nat.mod_eq_of_lt (by simpa [maxGasLimit] using hlt_ok)]; rfl
      have ha4_eq : s5'.reg 14#5 = BitVec.ofNat 64 (minGasLimit a.parentGasLimit.toNat) :=
        BitVec.eq_of_toNat_eq (by rw [ha4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt])
      have ha5_eq : s5'.reg 15#5 = BitVec.ofNat 64 (maxGasLimit a.parentGasLimit.toNat) :=
        BitVec.eq_of_toNat_eq (by rw [ha5_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_ok])
      have hs5_a1 : s5'.reg 11#5 = a.gasLimit.toBitVec := by rw [hs5'_eq.2 11#5, hs5_keep 11#5, hs4_a1]
      have hs5_a2 : s5'.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs5'_eq.2 12#5, hs5_keep 12#5, hs4_a2]
      have hs5_ra : s5'.reg 1#5 = e.cpu.reg 1#5 := by rw [hs5'_eq.2 1#5, hs5_keep 1#5, hs4_ra]
      have hs5_pres : ∀ r ∈ lp64dPreservedRegs, s5'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
        rw [hs5'_eq.2 _, hs5_keep _, hs4_pres r hr]
      obtain ⟨m6, s6, hst56, hag6, hbd6, hld6, hmm6, _, hpc6, hs6_keep⟩ :=
        step_bltu m5 s5' e.base b50 b51 0x14 0x20 12#13 0x00e66663#32 14#5 12#5
          hag5' hbd5 hld5 hpc5'' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lw_14 b50 b51) (nrvc_14 b50 b51) (dec_14 m5 hbd5.bare)
      obtain ⟨s6', evs6, hevs6, hag6', hcm6', htail6⟩ := sailRun_step_inv (Or.inr rfl) hst56 htail5
      have hs6'_eq := registersAgree_unique hag6' hag6
      have hsp6' : s6'.reg 2 = e.cpu.reg 2 := by change s6'.reg 2#5 = e.cpu.reg 2#5; rw [hs6'_eq.2 2#5, hs6_keep 2#5]; exact hsp5'
      have hmem6' : s6'.mem = e.cpu.mem := (hcm6' hmm6).trans hmem5'
      by_cases hlow : a.targetGasLimit.toNat < minGasLimit a.parentGasLimit.toNat
      · have hlt_low : (s5'.reg 12#5).toNat < (s5'.reg 14#5).toNat := by rw [hs5_a2, ha4_nat, ha2_nat]; exact hlow
        have hpc6' : s6.pc = e.base + BitVec.ofNat 64 0x20 := by rw [hpc6]; simp only [hlt_low, ↓reduceIte]
        have hpc6'' : s6'.pc = e.base + BitVec.ofNat 64 0x20 := hs6'_eq.1.trans hpc6'
        obtain ⟨m7, s7, hst67, hag7, hbd7, hld7, hmm7, _, hpc7, hs7_a1, hs7_keep⟩ :=
          step_c_sub m6 s6' e.base b50 b51 0x20 0x8d99#16 3#3 6#3 11#5 14#5
            hag6' hbd6 hld6 hpc6'' (by decide) (by decide) (by decide) (lh_20 b50 b51) (by decide)
            rfl rfl (by decide) (dec_20 m6 hbd6.bare)
        obtain ⟨s7', evs7, hevs7, hag7', hcm7', htail7⟩ := sailRun_step_inv (Or.inr rfl) hst67 htail6
        have hs7'_eq := registersAgree_unique hag7' hag7
        obtain ⟨m8, s8, hst78, hag8, hbd8, hld8, hmm8, _, hpc8, hs8_keep⟩ :=
          step_c_j m7 s7 e.base b50 b51 0x22 0x26 2#11 0xa011#16
            hag7 hbd7 hld7 hpc7 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (lh_22 b50 b51) (by decide) (dec_22 m7 hbd7.bare)
        obtain ⟨s8', evs8, hevs8, hag8', hcm8', htail8⟩ := sailRun_step_inv (Or.inr rfl) hst78 htail7
        have hsp7' : s7'.reg 2 = e.cpu.reg 2 := by change s7'.reg 2#5 = e.cpu.reg 2#5; rw [hs7'_eq.2 2#5, hs7_keep 2#5 (by decide)]; exact hsp6'
        have hs8_flag : decide (s8.reg 11#5 = 0#64) = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
          rw [hs8_keep 11#5, hs7_a1, hs6'_eq.2 11#5, hs6'_eq.2 14#5, hs6_keep 11#5, hs6_keep 14#5, hs5_a1, ha4_eq]
          unfold expectedFlagNat; simp only [hlow, ↓reduceIte]
          rw [bv_sub_eq_zero_iff_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt, ha1_nat]
        have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
          obtain ⟨_, hne11, _, _, _⟩ := lp64dPreserved_ne r hr
          rw [hs8_keep _, hs7_keep _ hne11, hs6'_eq.2 _, hs6_keep _, hs5_pres r hr]
        have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_keep 1#5, hs7_keep 1#5 (by decide), hs6'_eq.2 1#5, hs6_keep 1#5, hs5_ra]
        have hs8'_mem : s8'.mem = e.cpu.mem := (hcm8' hmm8).trans ((hcm7' hmm7).trans hmem6')
        let midEvs : List Event := [sM', s3', s4', s5', s6', s7'].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
        have htail_split : tailEvs = midEvs ++ evs8 := by rw [hevs3, hevs4, hevs5, hevs6, hevs7, hevs8]; rfl
        have hres := tail26_det m8 s8 s8' (preEvs ++ midEvs) hag8 hag8' hbd8 hld8 hpc8 hs8'_mem hs8_ra hs8_flag hs8_pres hlt_ok
          (by simp [midEvs, hlenPre, traceLen, hov, hlow])
          (fun ev hev => by
            rcases List.mem_append.mp hev with h1 | h2
            · exact hpreEv ev h1
            · dsimp only [midEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with ⟨st, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
                first | exact ⟨rfl, rfl, hspM'⟩ | exact ⟨rfl, rfl, hsp3'⟩ | exact ⟨rfl, rfl, hsp4'⟩ | exact ⟨rfl, rfl, hsp5'⟩ | exact ⟨rfl, rfl, hsp6'⟩ | exact ⟨rfl, rfl, hsp7'⟩)
          htail8
        simpa [htail_split, List.append_assoc, hlt_ok] using hres
      · have hnot_low : ¬((s5'.reg 12#5).toNat < (s5'.reg 14#5).toNat) := by rw [hs5_a2, ha4_nat, ha2_nat]; exact hlow
        have hpc6' : s6.pc = e.base + BitVec.ofNat 64 0x18 := by rw [hpc6]; simp only [hnot_low, ↓reduceIte]
        have hpc6'' : s6'.pc = e.base + BitVec.ofNat 64 0x18 := hs6'_eq.1.trans hpc6'
        obtain ⟨m7, s7, hst67, hag7, hbd7, hld7, hmm7, _, hpc7, hs7_keep⟩ :=
          step_bltu m6 s6' e.base b50 b51 0x18 0x24 12#13 0x00c7e663#32 12#5 15#5
            hag6' hbd6 hld6 hpc6'' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lw_18 b50 b51) (nrvc_18 b50 b51) (dec_18 m6 hbd6.bare)
        obtain ⟨s7', evs7, hevs7, hag7', hcm7', htail7⟩ := sailRun_step_inv (Or.inr rfl) hst67 htail6
        have hs7'_eq := registersAgree_unique hag7' hag7
        have hsp7' : s7'.reg 2 = e.cpu.reg 2 := by change s7'.reg 2#5 = e.cpu.reg 2#5; rw [hs7'_eq.2 2#5, hs7_keep 2#5]; exact hsp6'
        have hmem7' : s7'.mem = e.cpu.mem := (hcm7' hmm7).trans hmem6'
        have hs6'_a1 : s6'.reg 11#5 = a.gasLimit.toBitVec := by rw [hs6'_eq.2 11#5, hs6_keep 11#5, hs5_a1]
        have hs6'_a2 : s6'.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs6'_eq.2 12#5, hs6_keep 12#5, hs5_a2]
        have hs6'_a5 : s6'.reg 15#5 = BitVec.ofNat 64 (maxGasLimit a.parentGasLimit.toNat) := by rw [hs6'_eq.2 15#5, hs6_keep 15#5, ha5_eq]
        have hs6'_a5_nat : (s6'.reg 15#5).toNat = maxGasLimit a.parentGasLimit.toNat := by rw [hs6'_eq.2 15#5, hs6_keep 15#5, ha5_nat]
        have hs6'_ra : s6'.reg 1#5 = e.cpu.reg 1#5 := by rw [hs6'_eq.2 1#5, hs6_keep 1#5, hs5_ra]
        have hs6'_pres : ∀ r ∈ lp64dPreservedRegs, s6'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
          rw [hs6'_eq.2 _, hs6_keep _, hs5_pres r hr]
        by_cases hhigh : maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat
        · have hlt_high : (s6'.reg 15#5).toNat < (s6'.reg 12#5).toNat := by rw [hs6'_a5_nat, hs6'_a2, ha2_nat]; exact hhigh
          have hpc7' : s7.pc = e.base + BitVec.ofNat 64 0x24 := by rw [hpc7]; simp only [hlt_high, ↓reduceIte]
          have hpc7'' : s7'.pc = e.base + BitVec.ofNat 64 0x24 := hs7'_eq.1.trans hpc7'
          obtain ⟨m8, s8, hst78, hag8, hbd8, hld8, hmm8, _, hpc8, hs8_a1, hs8_keep⟩ :=
            step_c_sub m7 s7' e.base b50 b51 0x24 0x8d9d#16 3#3 7#3 11#5 15#5
              hag7' hbd7 hld7 hpc7'' (by decide) (by decide) (by decide) (lh_24 b50 b51) (by decide)
              rfl rfl (by decide) (dec_24 m7 hbd7.bare)
          obtain ⟨s8', evs8, hevs8, hag8', hcm8', htail8⟩ := sailRun_step_inv (Or.inr rfl) hst78 htail7
          have hs8_flag : decide (s8.reg 11#5 = 0#64) = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
            rw [hs8_a1, hs7'_eq.2 11#5, hs7'_eq.2 15#5, hs7_keep 11#5, hs7_keep 15#5, hs6'_a1, hs6'_a5]
            unfold expectedFlagNat; simp only [hlow, hhigh, ↓reduceIte]
            rw [bv_sub_eq_zero_iff_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_ok, ha1_nat]
          have hs8_pres : ∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
            obtain ⟨_, hne11, _, _, _⟩ := lp64dPreserved_ne r hr
            rw [hs8_keep _ hne11, hs7'_eq.2 _, hs7_keep _, hs6'_pres r hr]
          have hs8_ra : s8.reg 1#5 = e.cpu.reg 1#5 := by rw [hs8_keep 1#5 (by decide), hs7'_eq.2 1#5, hs7_keep 1#5, hs6'_ra]
          have hs8'_mem : s8'.mem = e.cpu.mem := (hcm8' hmm8).trans hmem7'
          let midEvs : List Event := [sM', s3', s4', s5', s6', s7'].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
          have htail_split : tailEvs = midEvs ++ evs8 := by rw [hevs3, hevs4, hevs5, hevs6, hevs7, hevs8]; rfl
          have hres := tail26_det m8 s8 s8' (preEvs ++ midEvs) hag8 hag8' hbd8 hld8 hpc8 hs8'_mem hs8_ra hs8_flag hs8_pres hlt_ok
            (by simp [midEvs, hlenPre, traceLen, hov, hlow, hhigh])
            (fun ev hev => by
              rcases List.mem_append.mp hev with h1 | h2
              · exact hpreEv ev h1
              · dsimp only [midEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with ⟨st, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
                  first | exact ⟨rfl, rfl, hspM'⟩ | exact ⟨rfl, rfl, hsp3'⟩ | exact ⟨rfl, rfl, hsp4'⟩ | exact ⟨rfl, rfl, hsp5'⟩ | exact ⟨rfl, rfl, hsp6'⟩ | exact ⟨rfl, rfl, hsp7'⟩)
            htail8
          simpa [htail_split, List.append_assoc, hlt_ok] using hres
        · have hnot_high : ¬((s6'.reg 15#5).toNat < (s6'.reg 12#5).toNat) := by rw [hs6'_a5_nat, hs6'_a2, ha2_nat]; exact hhigh
          have hpc7' : s7.pc = e.base + BitVec.ofNat 64 0x1c := by rw [hpc7]; simp only [hnot_high, ↓reduceIte]
          have hpc7'' : s7'.pc = e.base + BitVec.ofNat 64 0x1c := hs7'_eq.1.trans hpc7'
          obtain ⟨m8, s8, hst78, hag8, hbd8, hld8, hmm8, _, hpc8, hs8_a1, hs8_keep⟩ :=
            step_c_sub m7 s7' e.base b50 b51 0x1c 0x8d91#16 3#3 4#3 11#5 12#5
              hag7' hbd7 hld7 hpc7'' (by decide) (by decide) (by decide) (lh_1c b50 b51) (by decide)
              rfl rfl (by decide) (dec_1c m7 hbd7.bare)
          obtain ⟨s8', evs8, hevs8, hag8', hcm8', htail8⟩ := sailRun_step_inv (Or.inr rfl) hst78 htail7
          have hs8'_eq := registersAgree_unique hag8' hag8
          obtain ⟨m9, s9, hst89, hag9, hbd9, hld9, hmm9, _, hpc9, hs9_keep⟩ :=
            step_c_j m8 s8 e.base b50 b51 0x1e 0x26 4#11 0xa021#16
              hag8 hbd8 hld8 hpc8 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (lh_1e b50 b51) (by decide) (dec_1e m8 hbd8.bare)
          obtain ⟨s9', evs9, hevs9, hag9', hcm9', htail9⟩ := sailRun_step_inv (Or.inr rfl) hst89 htail8
          have hsp8' : s8'.reg 2 = e.cpu.reg 2 := by change s8'.reg 2#5 = e.cpu.reg 2#5; rw [hs8'_eq.2 2#5, hs8_keep 2#5 (by decide)]; exact hsp7'
          have hs9_flag : decide (s9.reg 11#5 = 0#64) = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
            rw [hs9_keep 11#5, hs8_a1, hs7'_eq.2 11#5, hs7'_eq.2 12#5, hs7_keep 11#5, hs7_keep 12#5, hs6'_a1, hs6'_a2]
            unfold expectedFlagNat; simp only [hlow, hhigh, ↓reduceIte]
            rw [bv_sub_eq_zero_iff_toNat, ha1_nat, ha2_nat]
          have hs9_pres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
            obtain ⟨_, hne11, _, _, _⟩ := lp64dPreserved_ne r hr
            rw [hs9_keep _, hs8_keep _ hne11, hs7'_eq.2 _, hs7_keep _, hs6'_pres r hr]
          have hs9_ra : s9.reg 1#5 = e.cpu.reg 1#5 := by
            rw [hs9_keep 1#5, hs8_keep 1#5 (by decide), hs7'_eq.2 1#5, hs7_keep 1#5, hs6'_ra]
          have hs9'_mem : s9'.mem = e.cpu.mem := (hcm9' hmm9).trans ((hcm8' hmm8).trans hmem7')
          let midEvs : List Event := [sM', s3', s4', s5', s6', s7', s8'].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
          have htail_split : tailEvs = midEvs ++ evs9 := by rw [hevs3, hevs4, hevs5, hevs6, hevs7, hevs8, hevs9]; rfl
          have hres := tail26_det m9 s9 s9' (preEvs ++ midEvs) hag9 hag9' hbd9 hld9 hpc9 hs9'_mem hs9_ra hs9_flag hs9_pres hlt_ok
            (by simp [midEvs, hlenPre, traceLen, hov, hlow, hhigh])
            (fun ev hev => by
              rcases List.mem_append.mp hev with h1 | h2
              · exact hpreEv ev h1
              · dsimp only [midEvs] at h2; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with ⟨st, rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
                  first | exact ⟨rfl, rfl, hspM'⟩ | exact ⟨rfl, rfl, hsp3'⟩ | exact ⟨rfl, rfl, hsp4'⟩ | exact ⟨rfl, rfl, hsp5'⟩ | exact ⟨rfl, rfl, hsp6'⟩ | exact ⟨rfl, rfl, hsp7'⟩ | exact ⟨rfl, rfl, hsp8'⟩)
            htail9
          simpa [htail_split, List.append_assoc, hlt_ok] using hres

  have hs2_a0 : s2.reg 10#5 = a.parentGasLimit.toBitVec := by rw [hs2_keep 10#5, hs1_keep 10#5 (by decide), ha0]
  have hs2_a1 : s2.reg 11#5 = a.gasLimit.toBitVec := by rw [hs2_keep 11#5, hs1_keep 11#5 (by decide), ha1]
  have hs2_a2 : s2.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs2_keep 12#5, hs1_keep 12#5 (by decide), ha2]
  have hs2_a3 : s2.reg 13#5 = a.parentGasLimit.toBitVec >>> 10 := by rw [hs2_keep 13#5, hs1_a3, ha0]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [hs2_keep 1#5, hs1_keep 1#5 (by decide)]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hsm2, hsm1]
  have hs2_pres : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
    obtain ⟨_, _, hne13, _, _⟩ := lp64dPreserved_ne r hr
    rw [hs2_keep _, hs1_keep _ hne13]
  have hsp1 : s1.reg 2 = e.cpu.reg 2 := by simpa using hs1_keep 2#5 (by decide)
  have hsp2 : s2.reg 2 = e.cpu.reg 2 := by change s2.reg 2#5 = e.cpu.reg 2#5; rw [hs2_keep 2#5]; exact hsp1
  have hshr_nat : (s1.reg 13#5).toNat = a.parentGasLimit.toNat / 1024 := by
    rw [hs1_a3, ha0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha0_nat]
  have hz_iff : s1.reg 13#5 = 0#64 ↔ a.parentGasLimit.toNat / 1024 = 0 := by
    constructor
    · intro h; rw [← hshr_nat, h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hshr_nat, h]; rfl

  by_cases hzero : a.parentGasLimit.toNat / 1024 = 0
  · have hqz : s1.reg 13#5 = 0#64 := hz_iff.mpr hzero
    have hpc2' : s2.pc = e.base + BitVec.ofNat 64 0x08 := by rw [hpc2]; simp only [hqz, ↓reduceIte]
    have hs2_a3_val : s2.reg 13#5 = BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := by
      rw [hs2_a3, ← ha0_nat, ← maxStep_eq_if a.parentGasLimit.toBitVec]
      have hq' : a.parentGasLimit.toBitVec >>> 10 = 0#64 := by simpa [hs1_a3, ha0] using hqz
      simp [hq']
    constructor
    · let pre : List Event := [e.cpu, s1].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
      obtain ⟨f, tailEvs, hrunT, hprojT, hlenT, hretT, hokT⟩ := from08_run m2 s2 pre
        hag2 hbd2 hld2 hpc2' hs2_mem hs2_ra hs2_a0 hs2_a1 hs2_a2 hs2_a3_val hs2_pres (by simp [pre, hzero])
        (fun ev hev => by dsimp only [pre] at hev; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hev
                          rcases hev with ⟨st, rfl | rfl, rfl⟩ <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, hsp1⟩)
      have hrun : e.execRun e.sail e.cpu f.sail f.cpu (pre ++ tailEvs) := by
        rw [hexec]; exact .step (Or.inr rfl) hst0 hag1 (fun _ => hsm1) (.step (Or.inr rfl) hst1 hag2 (fun _ => hsm2) hrunT)
      exact ⟨f, pre ++ tailEvs, hrun, hprojT, hlenT, hretT, hokT⟩
    · intro f evs hrun
      rw [hexec] at hrun
      obtain ⟨s1', evs1, hevs1, hag1', hcm1', htail1⟩ := sailRun_step_inv (Or.inr rfl) hst0 hrun
      have hs1'_eq := registersAgree_unique hag1' hag1
      obtain ⟨s2', evs2, hevs2, hag2', hcm2', htail2⟩ := sailRun_step_inv (Or.inr rfl) hst1 htail1
      have hsp1' : s1'.reg 2 = e.cpu.reg 2 := by change s1'.reg 2#5 = e.cpu.reg 2#5; rw [hs1'_eq.2 2#5]; exact hsp1
      let pre' : List Event := [e.cpu, s1'].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
      have hevs_split : evs = pre' ++ evs2 := by rw [hevs1, hevs2]; rfl
      rw [hevs_split]
      exact from08_det m2 s2 s2' pre' hag2 hag2' hbd2 hld2 hpc2' ((hcm2' hmm2).trans (hcm1' hmm1))
        hs2_ra hs2_a0 hs2_a1 hs2_a2 hs2_a3_val hs2_pres (by simp [pre', hzero])
        (fun ev hev => by dsimp only [pre'] at hev; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hev
                          rcases hev with ⟨st, rfl | rfl, rfl⟩ <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, hsp1'⟩)
        htail2
  · have hqnz : s1.reg 13#5 ≠ 0#64 := fun h => hzero (hz_iff.mp h)
    have hpc2' : s2.pc = e.base + BitVec.ofNat 64 0x06 := by rw [hpc2]; simp only [hqnz, ↓reduceIte]
    have hs2_a3_val : s2.reg 13#5 = a.parentGasLimit.toBitVec >>> 10 := hs2_a3
    have hs3_a3_eq : ∀ (s3' : CPU) (h : s3'.reg 13#5 = s2.reg 13#5 - 1#64),
        s3'.reg 13#5 = BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := fun s3' h => by
      rw [h, hs2_a3_val, ← ha0_nat, ← maxStep_eq_if a.parentGasLimit.toBitVec]
      have hq' : a.parentGasLimit.toBitVec >>> 10 ≠ 0#64 := by simpa [hs1_a3, ha0] using hqnz
      simp [hq']
    constructor
    · obtain ⟨m3, s3, hst2, hag3, hbd3, hld3, _, hsm3, hpc3, hs3_a3, hs3_keep⟩ :=
        step_06 m2 s2 e.base b50 b51 hag2 hbd2 hld2 hpc2'
      have hs3_a0 : s3.reg 10#5 = a.parentGasLimit.toBitVec := by rw [hs3_keep 10#5 (by decide), hs2_a0]
      have hs3_a1 : s3.reg 11#5 = a.gasLimit.toBitVec := by rw [hs3_keep 11#5 (by decide), hs2_a1]
      have hs3_a2 : s3.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs3_keep 12#5 (by decide), hs2_a2]
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_keep 1#5 (by decide), hs2_ra]
      have hs3_mem : s3.mem = e.cpu.mem := by rw [hsm3, hs2_mem]
      have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
        obtain ⟨_, _, hne13, _, _⟩ := lp64dPreserved_ne r hr
        rw [hs3_keep _ hne13, hs2_pres r hr]
      let pre : List Event := [e.cpu, s1, s2].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
      obtain ⟨f, tailEvs, hrunT, hprojT, hlenT, hretT, hokT⟩ := from08_run m3 s3 pre
        hag3 hbd3 hld3 hpc3 hs3_mem hs3_ra hs3_a0 hs3_a1 hs3_a2 (hs3_a3_eq s3 hs3_a3) hs3_pres (by simp [pre, hzero])
        (fun ev hev => by dsimp only [pre] at hev; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hev
                          rcases hev with ⟨st, rfl | rfl | rfl, rfl⟩ <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, hsp1⟩ | exact ⟨rfl, rfl, hsp2⟩)
      have hrun : e.execRun e.sail e.cpu f.sail f.cpu (pre ++ tailEvs) := by
        rw [hexec]; exact .step (Or.inr rfl) hst0 hag1 (fun _ => hsm1)
          (.step (Or.inr rfl) hst1 hag2 (fun _ => hsm2) (.step (Or.inr rfl) hst2 hag3 (fun _ => hsm3) hrunT))
      exact ⟨f, pre ++ tailEvs, hrun, hprojT, hlenT, hretT, hokT⟩
    · intro f evs hrun
      rw [hexec] at hrun
      obtain ⟨s1', evs1, hevs1, hag1', hcm1', htail1⟩ := sailRun_step_inv (Or.inr rfl) hst0 hrun
      have hs1'_eq := registersAgree_unique hag1' hag1
      obtain ⟨s2', evs2, hevs2, hag2', hcm2', htail2⟩ := sailRun_step_inv (Or.inr rfl) hst1 htail1
      have hs2'_eq := registersAgree_unique hag2' hag2
      have hpc2'' : s2'.pc = e.base + BitVec.ofNat 64 0x06 := hs2'_eq.1.trans hpc2'
      obtain ⟨m3, s3, hst2, hag3, hbd3, hld3, hmm3, _, hpc3, hs3_a3, hs3_keep⟩ :=
        step_06 m2 s2' e.base b50 b51 hag2' hbd2 hld2 hpc2''
      obtain ⟨s3', evs3, hevs3, hag3', hcm3', htail3⟩ := sailRun_step_inv (Or.inr rfl) hst2 htail2
      have hsp1' : s1'.reg 2 = e.cpu.reg 2 := by change s1'.reg 2#5 = e.cpu.reg 2#5; rw [hs1'_eq.2 2#5]; exact hsp1
      have hsp2' : s2'.reg 2 = e.cpu.reg 2 := by change s2'.reg 2#5 = e.cpu.reg 2#5; rw [hs2'_eq.2 2#5]; exact hsp2
      have hs3_a0 : s3.reg 10#5 = a.parentGasLimit.toBitVec := by rw [hs3_keep 10#5 (by decide), hs2'_eq.2 10#5, hs2_a0]
      have hs3_a1 : s3.reg 11#5 = a.gasLimit.toBitVec := by rw [hs3_keep 11#5 (by decide), hs2'_eq.2 11#5, hs2_a1]
      have hs3_a2 : s3.reg 12#5 = a.targetGasLimit.toBitVec := by rw [hs3_keep 12#5 (by decide), hs2'_eq.2 12#5, hs2_a2]
      have hs3_a3' : s3.reg 13#5 = BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) :=
        hs3_a3_eq s3 (by rw [hs3_a3, hs2'_eq.2 13#5])
      have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_keep 1#5 (by decide), hs2'_eq.2 1#5, hs2_ra]
      have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr => by
        obtain ⟨_, _, hne13, _, _⟩ := lp64dPreserved_ne r hr
        rw [hs3_keep _ hne13, hs2'_eq.2 _, hs2_pres r hr]
      have hmem3' : s3'.mem = e.cpu.mem := (hcm3' hmm3).trans ((hcm2' hmm2).trans (hcm1' hmm1))
      let pre' : List Event := [e.cpu, s1', s2'].map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }
      have hevs_split : evs = pre' ++ evs3 := by rw [hevs1, hevs2, hevs3]; rfl
      rw [hevs_split]
      exact from08_det m3 s3 s3' pre' hag3 hag3' hbd3 hld3 hpc3 hmem3'
        hs3_ra hs3_a0 hs3_a1 hs3_a2 hs3_a3' hs3_pres (by simp [pre', hzero])
        (fun ev hev => by dsimp only [pre'] at hev; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hev
                          rcases hev with ⟨st, rfl | rfl | rfl, rfl⟩ <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, hsp1'⟩ | exact ⟨rfl, rfl, hsp2'⟩)
        htail3

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm⟩
  have hcore := eval_fn_core e m a hfix hadm
  obtain ⟨f, evs, hrun, _, _, _, _⟩ := hcore.1
  refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hrun, rfl⟩⟩, ?_⟩
  intro f' r ⟨evs', hr', hr_eq⟩
  subst hr_eq
  obtain ⟨hproj, hlen, hret, hflag⟩ := hcore.2 hr'
  have hsteps : traceLen a ≤ stepBound m a := by
    unfold traceLen stepBound
    by_cases h1 : a.parentGasLimit.toNat / 1024 = 0 <;>
      by_cases h2 : 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat <;>
      by_cases h3 : a.targetGasLimit.toNat < minGasLimit a.parentGasLimit.toNat <;>
      by_cases h4 : maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat <;>
      simp [h1, h2, h3, h4]
  rw [hproj]
  refine ⟨?_, hret, hflag⟩
  refine
    { result := ?_
      writes := fun _ hp => by cases hp
      reads := fun _ hp => by cases hp
      unchanged := fun _ _ _ _ => rfl
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun _ hc => by cases hc
      stack := Nat.zero_le _
      steps := hsteps
      effects := rfl }
  dsimp only [spec, IsGasLimitTargetCompatible.spec]
  by_cases hlt : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64
  · rw [result_ok hlt]; simp [hlt]
  · rw [result_overflow (by omega)]; simp [hlt]

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 _ _ ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ _ _ ⟨evs1, hr1, hr1_eq⟩ ⟨evs2, hr2, hr2_eq⟩
  subst hr1_eq; subst hr2_eq
  obtain ⟨hproj1, _, _⟩ := (eval_fn_core e1 m1 a hfix1 hadm1).2 hr1
  obtain ⟨hproj2, _, _⟩ := (eval_fn_core e2 m2 a hfix2 hadm2).2 hr2
  rw [hproj1, hproj2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Non-Vacuity Concrete Witness (`0x80100000..0x80100034` with `misa.C = 1`) -/

private def testCPU : CPU where
  pc := 0x80100000#64
  regs := fun r =>
    if r = 1#5 then 0x80200000#64
    else if r = 2#5 then 0x80010000#64
    else 0#64
  mem := fun _ => 0#8

private def testPaddedByte (i : Nat) : BitVec 8 :=
  paddedByte 0#8 0#8 i

private def baseTestSail : SailMachine :=
  mkTestSail (mkCodeMem 52 testPaddedByte) testCPU

private def testSail : SailMachine :=
  { baseTestSail with regs := baseTestSail.regs.insert .misa (1#64 <<< 2) }

private theorem testSail_agree : RegistersAgree testSail testCPU := by
  refine ⟨?_, ?_⟩
  · simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  · intro r
    refine forall_reg (P := fun r => readGpr testSail r = some (testCPU.reg r)) ?_ r
    intro n hn
    match n with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
      simp [readGpr, gpr, testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]; rfl
    | n + 32 => omega

private theorem testSail_pma_reg (m' : SailMachine) (hsys : SystemRegistersAgree testSail m') :
    m'.regs.get? .pma_regions = some testPMA := by
  rw [hsys .pma_regions ⟨by decide, by decide, rfl⟩]
  simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]

private theorem test_pma (m' : SailMachine) (hsys : SystemRegistersAgree testSail m')
    (a : BitVec 64) (n : Nat) (hn : n = 2 ∨ n = 4) (hal : a.toNat % n = 0)
    (hlo : 0x80100000 ≤ a.toNat) (hhi : a.toNat + n ≤ 0x90000000) :
    (pmaCheck (.Physaddr a) n (.InstructionFetch ()) .PBMT_PMA false).run m' =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m' := by
  have htb : to_bits (l := 64) n = BitVec.ofNat 64 n := by rcases hn with rfl | rfl <;> rfl
  have hzop : ∀ x y : BitVec 64, x.toNat ≤ y.toNat → zopz0zIzJ_u x y = true := by
    intro x y hxy
    simp only [zopz0zIzJ_u, Sail.BitVec.toNatInt]
    exact decide_eq_true (Int.ofNat_le.mpr hxy)
  have hsub : range_subset a (to_bits (l := 64) n) 0x80000000#64 0x10000000#64 = true := by
    rw [htb]
    simp only [range_subset, Bool.and_eq_true]
    have ha1 : (a - 0x80000000#64).toNat = a.toNat - 0x80000000 := by bv_omega
    have ha2 : (a + BitVec.ofNat 64 n - 0x80000000#64).toNat = a.toNat + n - 0x80000000 := by
      rcases hn with rfl | rfl <;> bv_omega
    have hb : (0x80000000#64 + 0x10000000#64 - 0x80000000#64 : BitVec 64).toNat = 0x10000000 := rfl
    refine ⟨hzop _ _ (by omega), hzop _ _ (by omega), hzop _ _ (by rcases hn with rfl | rfl <;> omega)⟩
  have hmatch : matching_pma_region testPMA (.Physaddr a) n = some testPMA.head! := by
    change (if range_subset (BitVec.setWidth 64 a) (to_bits n) 0x80000000#64 0x10000000#64 = true then
      some testPMA.head! else none) = some testPMA.head!
    rw [BitVec.setWidth_eq, hsub]; rfl
  have hal_paddr : is_aligned_paddr (.Physaddr a) n = true := by
    simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq]
    change (Int.ofNat a.toNat).tmod (Int.ofNat n) = 0
    have hmod : (Int.ofNat a.toNat).tmod (Int.ofNat n) = Int.ofNat (a.toNat % n) := rfl
    rw [hmod, hal]; rfl
  have hreg := run_readRegister m' (testSail_pma_reg m' hsys)
  simp only [pmaCheck, SailME.run, PreSail.PreSailME.run, liftM, lift_sail, run_exceptT_lift,
    ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map, hreg,
    hmatch, override_PMA, mag_pma_check, is_mag_applicable_access,
    hal_paddr, Bool.true_or, ↓reduceIte, run_pure]
  rfl

private theorem intRange_loop_0_15 {m : SailMachine}
    (r : IntRange) (hst : r.start = 0) (hsp : r.stop = 15) (hstep : r.step = 1)
    (f : (i : Int) → i ∈ r → Unit → SailME (Option ExceptionType) (ForInStep Unit))
    (hf : ∀ i (hi : i ∈ r), (ExceptT.run (f i hi ())).run m = .ok (.ok (.yield ())) m) :
    ∀ cur : Int, 0 ≤ cur → (hmod : (cur - r.start) % r.step = 0) →
      ∀ k : Nat, (16 - cur).toNat = k →
      (ExceptT.run (IntRange.forIn'.loop r f () cur hmod)).run m = .ok (.ok ()) m := by
  intro cur h0 hmod k hk
  induction k generalizing cur with
  | zero =>
    rw [IntRange.forIn'.loop]
    have hgt : 15 < cur := by omega
    have hnot : ¬ cur ∈ r := by
      intro hc
      have := hc.1
      simp only [hstep, show (1 : Int) > 0 by decide, ↓reduceIte, hsp] at this
      omega
    simp [hnot, ExceptT.run_pure]
  | succ k ih =>
    rw [IntRange.forIn'.loop]
    have hle : cur ≤ 15 := by omega
    have hmem : cur ∈ r := by
      refine ⟨?_, hmod⟩
      simp only [hstep, show (1 : Int) > 0 by decide, ↓reduceIte, hst, hsp]
      omega
    simp only [hmem, ↓reduceDIte, ExceptT.run_bind, run_bind, hf cur hmem]
    exact ih (cur + r.step) (by omega) _ (by omega)

private theorem intRange_forIn_0_15 {m : SailMachine} (stop : Int) (hsp : stop = 15)
    {hpos : (1 : Int) ≠ 0}
    (f : Int → Unit → SailME (Option ExceptionType) (ForInStep Unit))
    (hf : ∀ i : Int, 0 ≤ i → i ≤ 15 → (ExceptT.run (f i ())).run m = .ok (.ok (.yield ())) m) :
    (ExceptT.run (forIn ({ stop := stop, step_pos := hpos } : IntRange) () f)).run m = .ok (.ok ()) m := by
  change (ExceptT.run (IntRange.forIn'.loop { stop := stop, step_pos := hpos }
    (fun i _ => f i) () 0 _)).run m = .ok (.ok ()) m
  exact intRange_loop_0_15 { stop := stop, step_pos := hpos } rfl hsp rfl (fun i _ => f i)
    (fun i hi => hf i hi.1.1 (by simp only [hsp] at hi; exact hi.1.2))
    0 (Int.le_refl _) rfl 16 (by omega)

private theorem test_pmp (m' : SailMachine) (hsys : SystemRegistersAgree testSail m')
    (a : BitVec 64) (n : Nat) :
    (pmpCheck (.Physaddr a) n (.InstructionFetch ()) .Machine).run m' = .ok none m' := by
  have hr1 : m'.regs.get? .pmpcfg_n = some (Vector.replicate 64 (0#8 : BitVec 8)) := by
    rw [hsys .pmpcfg_n ⟨by decide, by decide, rfl⟩]
    simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have hr2 : m'.regs.get? .pmpaddr_n = some (Vector.replicate 64 (0#64 : BitVec 64)) := by
    rw [hsys .pmpaddr_n ⟨by decide, by decide, rfl⟩]
    simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have hread : ∀ i : Nat, i < 64 →
      (pmpReadAddrReg i).run m' = .ok (0#64 : BitVec 64) m' := by
    intro i hi
    have hidx1 : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by simp [hi]
    have hidx2 : (Vector.replicate 64 (0#64 : BitVec 64))[i]! = 0#64 := by simp [hi]
    have hacc : Sail.BitVec.access (_get_Pmpcfg_ent_A 0#8) 1 = 0#1 := rfl
    have hgr : (sys_pmp_grain ≥b 1) = false := by decide
    simp only [pmpReadAddrReg, run_bind, run_readRegister m' hr1, hidx1,
      run_pure, run_readRegister m' hr2, hidx2, hacc, hgr, Bool.false_eq_true, ↓reduceIte]
  rw [pmpCheck]
  have hsysC : (sys_pmp_count == 0) = false := by decide
  rw [hsysC]; dsimp only [beq_iff_eq]
  simp only [SailME.run, PreSail.PreSailME.run, Bool.false_eq_true, ↓reduceIte,
    ExceptT.run_bind, run_bind]
  rw [intRange_forIn_0_15 (sys_pmp_count - 1) (by decide)]
  · simp only [ExceptT.run_pure]; rfl
  · intro i hi0 hi15
    have hlt64 : i.toNat < 64 := by omega
    have hidx : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by
      change (Vector.replicate 64 (0#8 : BitVec 8))[i.toNat]! = 0#8; simp [hlt64]
    have hmatch : ∀ prev, (pmpMatchAddr (.Physaddr a) (to_bits n) 0#8 0#64 prev).run m' = .ok .PMP_NoMatch m' := fun _ => rfl
    by_cases hgt : i > 0
    · have hb : (i>b0) = true := decide_eq_true hgt
      simp only [hb, ↓reduceIte, liftM, lift_sail, run_exceptT_lift, ExceptT.run_bind,
        ExceptT.run_pure, run_bind, run_map, hread _ (by omega : (i - 1).toNat < 64),
        run_readRegister m' hr1, hidx, hread i.toNat hlt64, hmatch, run_pure]
    · have hb : (i>b0) = false := decide_eq_false hgt
      simp only [hb, Bool.false_eq_true, ↓reduceIte, liftM, lift_sail, run_exceptT_lift,
        ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map,
        run_readRegister m' hr1, hidx, hread i.toNat hlt64, hmatch, run_pure]

private theorem test_mmio (m' : SailMachine) (hsys : SystemRegistersAgree testSail m')
    (a : BitVec 64) (n : Nat) (hlo : 0x80100000 ≤ a.toNat) :
    (within_mmio_readable (.Physaddr a) n).run m' = .ok false m' := by
  have hhtif : m'.regs.get? .htif_tohost_base = some none := by
    rw [hsys .htif_tohost_base ⟨by decide, by decide, rfl⟩]
    simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  have hclint : (within_clint (.Physaddr a) n).run m' = .ok false m' := by
    cases hc : plat_have_clint
    · have hc' : Functions.not plat_have_clint = true := by simp [Functions.not, hc]
      simp [within_clint, hc']
    · simp only [within_clint, Functions.not, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hcb_le; apply decide_eq_false
      have hcb : plat_clint_base.toNat + plat_clint_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hcb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hcb_le ⊢; omega
  have hsig : (within_sig (.Physaddr a) n).run m' = .ok false m' := by
    cases hs : plat_have_sig
    · have hs' : Functions.not plat_have_sig = true := by simp [Functions.not, hs]
      simp [within_sig, hs']
    · simp only [within_sig, Functions.not, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hsb_le; apply decide_eq_false
      have hsb : plat_sig_base.toNat + plat_sig_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hsb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hsb_le ⊢; omega
  have hrvfi : get_config_rvfi () = false := rfl
  simp only [within_mmio_readable, hrvfi, Bool.false_eq_true, ↓reduceIte, run_orM, hclint, hsig,
    within_htif_readable, within_htif_writable, run_bind, run_readRegister m' hhtif,
    run_pure, Bool.false_and]

private theorem testSail_board : Board 0x80100000#64 testSail := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨?_, ⟨0#64, ?_, rfl⟩, ⟨1#64 <<< 2, ?_, rfl⟩, ?_⟩
    · simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [testSail, baseTestSail, mkTestSail]
    · simp [testSail, baseTestSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  · intro m' hsys _ off n hn hal hoff
    have had : (0x80100000#64 + BitVec.ofNat 64 off).toNat = 0x80100000 + off := by
      have hoff64 : off < 2 ^ 64 := by omega
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64]; omega
    have hmod : (0x80100000#64 + BitVec.ofNat 64 off).toNat % n = 0 := by
      rw [had]; rcases hn with rfl | rfl <;> omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact test_pma m' hsys _ n hn hmod (by omega) (by omega)
    · exact test_pmp m' hsys _ n
    · exact test_mmio m' hsys _ n (by omega)

private theorem testSail_loaded : Loaded 0x80100000#64 testSail := by
  have hbase := mkTestSail_codeLoaded 52 testPaddedByte testCPU (by decide)
  have hmem : testSail.mem = (mkTestSail (mkCodeMem 52 testPaddedByte) testCPU).mem := rfl
  refine ⟨?_, 0#8, 0#8, ?_, ?_⟩
  · intro i hi
    have hbi := hbase i (by rw [bytes0_size] at hi; omega)
    rw [hmem]
    simpa [testPaddedByte, paddedByte, show i ≠ 50 by rw [bytes0_size] at hi; omega,
      show i ≠ 51 by rw [bytes0_size] at hi; omega] using hbi
  · rw [hmem]; simpa [testPaddedByte, paddedByte] using hbase 50 (by decide)
  · rw [hmem]; simpa [testPaddedByte, paddedByte] using hbase 51 (by decide)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0, 0, 0⟩
  let e : Env :=
    { sail := testSail
      cpu := testCPU
      base := 0x80100000#64
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := RegistersAgree testSail testCPU
      board := Board 0x80100000#64 testSail
      placed := Loaded 0x80100000#64 testSail
      imageRead := True
      canRead := fun _ _ => true
      canWrite := fun _ _ => true
      execRun := FnRun }
  refine ⟨e, fun _ => 0#8, a, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { board := testSail_board
      view := testSail_agree
      placed := testSail_loaded
      imageRead := trivial
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := by change i < 3 at hi; exact hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, testCPU, CPU.reg, argsList, IsGasLimitTargetCompatible.argsList, a]
      argFit := fun x hx => by
        dsimp only [argsList, IsGasLimitTargetCompatible.argsList] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := ⟨by decide, by decide⟩
      raEven := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, testCPU, CPU.reg] at hp; omega
      dataApart := fun _ h => False.elim h
      stackPerm := fun _ _ => ⟨rfl, rfl⟩
      readPerm := fun _ h => False.elim h
      writePerm := fun _ h => False.elim h }

end Lantern.Proofs.RISCV64.lantern_is_gas_limit_target_compatible

namespace Lantern.RISCV64.lantern_is_gas_limit_target_compatible

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsGasLimitTargetCompatible.Args :=
  Lantern.Proofs.RISCV64.lantern_is_gas_limit_target_compatible.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsGasLimitTargetCompatible.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_gas_limit_target_compatible.stepBound

theorem equal : Lantern.Reference.IsGasLimitTargetCompatible.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_gas_limit_target_compatible.equal

theorem publicTrace : Lantern.Reference.IsGasLimitTargetCompatible.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_gas_limit_target_compatible.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsGasLimitTargetCompatible.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_gas_limit_target_compatible.nonVacuity

end Lantern.RISCV64.lantern_is_gas_limit_target_compatible
end
