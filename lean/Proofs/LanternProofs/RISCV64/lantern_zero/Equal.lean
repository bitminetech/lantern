import LanternReference.Zero
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_zeroImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal equivalence, public-trace non-interference, and
non-vacuity proofs for `lantern_zero` (`common` object, 36 bytes).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_zero

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_zero
open Lantern.Reference
open Lantern.Reference.Zero
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.Zero.spec
abbrev argsList := Lantern.Reference.Zero.argsList

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  5 * a.n + 7

private theorem bytes0_size : bytes0.size = 36 := by decide

/-- Resolve the 5 local relocations in `relocations0`:
    - `+0x04`: `R_RISCV_RVC_JUMP`   -> `.local+0x16` (`0xe201` → `0xea09`, `c.bnez a2, +18`)
    - `+0x08`: `R_RISCV_BRANCH`     -> `.local+0x16` (`0x00c5e063` → `0x00c5e763`, `bltu a1, a2, +14`)
    - `+0x14`: `R_RISCV_RVC_BRANCH` -> `.local+0x08` (`0xa001` → `0xbfd5`, `c.j -12`)
    - `+0x16`: `R_RISCV_RVC_JUMP`   -> `.local+0x22` (`0xc181` → `0xc591`, `c.beqz a1, +12`)
    - `+0x20`: `R_RISCV_RVC_BRANCH` -> `.local+0x16` (`0xa001` → `0xbfdd`, `c.j -10`) -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 =
        [⟨0x4, ".local+0x16", "R_RISCV_RVC_JUMP"⟩,
         ⟨0x8, ".local+0x16", "R_RISCV_BRANCH"⟩,
         ⟨0x14, ".local+0x8", "R_RISCV_RVC_BRANCH"⟩,
         ⟨0x16, ".local+0x22", "R_RISCV_RVC_JUMP"⟩,
         ⟨0x20, ".local+0x16", "R_RISCV_RVC_BRANCH"⟩] then
      if i = 0x4 then 0x09
      else if i = 0x5 then 0xea
      else if i = 0x9 then 0xe7
      else if i = 0x14 then 0xd5
      else if i = 0x15 then 0xbf
      else if i = 0x16 then 0x91
      else if i = 0x17 then 0xc5
      else if i = 0x20 then 0xdd
      else if i = 0x21 then 0xbf
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lw_00 : lWord 0x00 = 0x00757613#32 := by decide
private theorem lh_04 : lHalf 0x04 = 0xea09#16 := by decide
private theorem lh_06 : lHalf 0x06 = 0x4621#16 := by decide
private theorem lw_08 : lWord 0x08 = 0x00c5e763#32 := by decide
private theorem lw_0c : lWord 0x0c = 0x00053023#32 := by decide
private theorem lh_10 : lHalf 0x10 = 0x0521#16 := by decide
private theorem lh_12 : lHalf 0x12 = 0x15e1#16 := by decide
private theorem lh_14 : lHalf 0x14 = 0xbfd5#16 := by decide
private theorem lh_16 : lHalf 0x16 = 0xc591#16 := by decide
private theorem lw_18 : lWord 0x18 = 0x00050023#32 := by decide
private theorem lh_1c : lHalf 0x1c = 0x0505#16 := by decide
private theorem lh_1e : lHalf 0x1e = 0x15fd#16 := by decide
private theorem lh_20 : lHalf 0x20 = 0xbfdd#16 := by decide
private theorem lh_22 : lHalf 0x22 = 0x8082#16 := by decide

private theorem nrvc_00 : isRVC (lHalf 0x00) = false := by decide
private theorem nrvc_08 : isRVC (lHalf 0x08) = false := by decide
private theorem nrvc_0c : isRVC (lHalf 0x0c) = false := by decide
private theorem nrvc_18 : isRVC (lHalf 0x18) = false := by decide

private abbrev i_andi  : instruction := .Make_instruction_I (.ITYPE (7#12, .Regidx 10#5, .Regidx 12#5, .ANDI))
private abbrev i_bnez  : instruction := .Make_instruction_C (.C_BNEZ (9#8, .Cregidx 4#3))
private abbrev i_li8   : instruction := .Make_instruction_C (.C_LI (8#6, .Regidx 12#5))
private abbrev i_bltu  : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 12#5, .Regidx 11#5, .BLTU))
private abbrev i_sd    : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 10#5, 8))
private abbrev i_add8  : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 10#5))
private abbrev i_sub8  : instruction := .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 11#5))
private abbrev i_j_w   : instruction := .Make_instruction_C (.C_J 0x7fa#11)
private abbrev i_beqz  : instruction := .Make_instruction_C (.C_BEQZ (6#8, .Cregidx 3#3))
private abbrev i_sb    : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 10#5, 1))
private abbrev i_add1  : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 10#5))
private abbrev i_sub1  : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 11#5))
private abbrev i_j_b   : instruction := .Make_instruction_C (.C_J 0x7fb#11)
private abbrev i_jr    : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base bytes0.size ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 10#5, 8)) =>
      [⟨true, s.reg 10#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 10#5, 1)) =>
      [⟨true, s.reg 10#5, 1⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (7#12, .Regidx 10#5, .Regidx 12#5, .ANDI)) =>
      cpuPut (cpuAdvance s 4) 12#5 (s.reg 10#5 &&& 7#64)
  | .Make_instruction_C (.C_BNEZ (9#8, .Cregidx 4#3)) =>
      { s with pc := if s.reg 12#5 ≠ 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_LI (8#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 8#64
  | .Make_instruction_B (.BTYPE (14#13, .Regidx 12#5, .Regidx 11#5, .BLTU)) =>
      { s with pc := if (s.reg 11#5).toNat < (s.reg 12#5).toNat then s.pc + 14#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 10#5, 8)) =>
      { s with pc := (cpuAdvance s 4).pc, mem := store64Mem s.mem (s.reg 10#5) 0#64 }
  | .Make_instruction_C (.C_ADDI (8#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 8#64)
  | .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 0xfffffffffffffff8#64)
  | .Make_instruction_C (.C_J 0x7fa#11) =>
      { s with pc := s.pc + 0xfffffffffffffff4#64 }
  | .Make_instruction_C (.C_BEQZ (6#8, .Cregidx 3#3)) =>
      { s with pc := if s.reg 11#5 = 0#64 then s.pc + 12#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 10#5, 1)) =>
      { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 10#5) 0#8 }
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 1#64)
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 0xffffffffffffffff#64)
  | .Make_instruction_C (.C_J 0x7fb#11) =>
      { s with pc := s.pc + 0xfffffffffffffff6#64 }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_andi (s : CPU) :
    cpuStep s i_andi = cpuPut (cpuAdvance s 4) 12#5 (s.reg 10#5 &&& 7#64) := rfl
private theorem cpuStep_bnez (s : CPU) :
    cpuStep s i_bnez = { s with pc := if s.reg 12#5 ≠ 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_li8 (s : CPU) :
    cpuStep s i_li8 = cpuPut (cpuAdvance s 2) 12#5 8#64 := rfl
private theorem cpuStep_bltu (s : CPU) :
    cpuStep s i_bltu = { s with pc := if (s.reg 11#5).toNat < (s.reg 12#5).toNat then s.pc + 14#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_sd (s : CPU) :
    cpuStep s i_sd = { s with pc := (cpuAdvance s 4).pc, mem := store64Mem s.mem (s.reg 10#5) 0#64 } := rfl
private theorem cpuStep_add8 (s : CPU) :
    cpuStep s i_add8 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 8#64) := rfl
private theorem cpuStep_sub8 (s : CPU) :
    cpuStep s i_sub8 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 0xfffffffffffffff8#64) := rfl
private theorem cpuStep_jw (s : CPU) :
    cpuStep s i_j_w = { s with pc := s.pc + 0xfffffffffffffff4#64 } := rfl
private theorem cpuStep_beqz (s : CPU) :
    cpuStep s i_beqz = { s with pc := if s.reg 11#5 = 0#64 then s.pc + 12#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_sb (s : CPU) :
    cpuStep s i_sb = { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 10#5) 0#8 } := rfl
private theorem cpuStep_add1 (s : CPU) :
    cpuStep s i_add1 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 1#64) := rfl
private theorem cpuStep_sub1 (s : CPU) :
    cpuStep s i_sub1 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 0xffffffffffffffff#64) := rfl
private theorem cpuStep_jb (s : CPU) :
    cpuStep s i_j_b = { s with pc := s.pc + 0xfffffffffffffff6#64 } := rfl
private theorem cpuStep_jr (s : CPU) :
    cpuStep s i_jr = { s with pc := s.reg 1#5 } := rfl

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
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat bytes0.size p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Instruction Decodes -/

private theorem run_pause_ok (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_encdec_reg_ok (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_andi (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00757613#32).run s = .ok i_andi s := by
  unfold ext_decode encdec_backwards i_andi
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_bnez (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xea09#16).run s = .ok i_bnez s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_bnez
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec_li8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4621#16).run s = .ok i_li8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00c5e763#32).run s = .ok i_bltu s := by
  unfold ext_decode encdec_backwards i_bltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00053023#32).run s = .ok i_sd s := by
  unfold ext_decode encdec_backwards i_sd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_add8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0521#16).run s = .ok i_add8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_add8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sub8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x15e1#16).run s = .ok i_sub8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_sub8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jw (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xbfd5#16).run s = .ok i_j_w s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_j_w
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_beqz (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xc591#16).run s = .ok i_beqz s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_beqz
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sb (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00050023#32).run s = .ok i_sb s := by
  unfold ext_decode encdec_backwards i_sb
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_add1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0505#16).run s = .ok i_add1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_add1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sub1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x15fd#16).run s = .ok i_sub1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_sub1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jb (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xbfdd#16).run s = .ok i_j_b s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_j_b
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jr (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok i_jr s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Fetch, Branch & Store Helpers -/

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  simp [Sail.BitVec.access, h0]

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]; omega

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

private theorem pc_mod2_at (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 36)
    (off : Nat) (hoff : off < 36) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hnat]; omega

private theorem codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr}
    (hwin : RAMWindow base 36)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (off k : Nat) (hk : off + k ≤ 36) :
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

private theorem halfAt_readValue {base : Addr} {mem : Lantern.Reference.Memory}
    (hmem : ∀ i < 36, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ 36) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  simp only [readValue, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h1, hmem (off + 1) (by omega), hmem off (by omega)]

private theorem wordAt_readValue {base : Addr} {mem : Lantern.Reference.Memory}
    (hmem : ∀ i < 36, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ 36) :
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
  rw [h3, h2, h1, hmem (off + 3) (by omega), hmem (off + 2) (by omega),
    hmem (off + 1) (by omega), hmem off (by omega)]

private theorem aligned4_off_lt_32 {base : Addr} {off : Nat}
    (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 36) (hoff : off ≤ 34) (heven : off % 2 = 0)
    (hal : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
    off + 4 ≤ 36 := by
  have hmod : ((base + BitVec.ofNat 64 off).toNat : Int).tmod 4 = 0 := by
    simpa [is_aligned_vaddr, Sail.BitVec.toNatInt, Int.ofNat_eq_natCast] using hal
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _),
    show (4 : Int) = ((4 : Nat) : Int) from rfl, ← Int.natCast_emod] at hmod
  have hm4 : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := Int.ofNat.inj hmod
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hnat] at hm4
  omega

private theorem loaded_of_mem_eq {base : Addr} {s s0 : CPU}
    (hl : Loaded base s0) (hm : s.mem = s0.mem) : Loaded base s :=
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

private theorem addr_add_nat_eq (a k : Nat) (_hk : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) :=
  addr_add_nat a k _hk

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_andi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0#64) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_andi) m1 ∧
      s1 = cpuStep s i_andi ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 0 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00757613#32 := by
    rw [hpc, wordAt_readValue hmem 0 (by decide), lw_00]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_readValue hmem 0 (by decide), nrvc_00]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i_andi).run next =
      .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 10#5 &&& 7#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have h7 : (7#12 : BitVec 12).signExtend 64 = 7#64 := by decide
    simpa [i_andi, h7] using exec_ITYPE next s hr1 7#12 10#5 12#5 .ANDI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 i_andi 12#5 (s.reg 10#5 &&& 7#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 0) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 0 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 0 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 2 2 (by decide))
    0x00757613#32 hread4 hnrvc i_andi (dec_andi m hboard) hret
  exact ⟨m1, cpuStep s i_andi, hstep, rfl, hboard1, hagree1⟩

private theorem step_bnez {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x04#64) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_bnez) m1 ∧
      s1 = cpuStep s i_bnez ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 4 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xea09#16 := by
    rw [hpc, halfAt_readValue hmem 4 (by decide), lh_04]
  let exp : instruction := .Make_instruction_B (.BTYPE (18#13, zreg, .Regidx 12#5, .BNE))
  have hcr : creg2reg_idx (.Cregidx 4#3) = .Regidx 12#5 := rfl
  have hexpand : (executeSupported i_bnez).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, i_bnez, exp]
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
    retire_branch_expanded m s hagree hboard 2 i_bnez exp (decide (s.reg 12#5 ≠ 0#64)) (s.pc + 18#64)
      hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 4) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 4 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 4 4 (by decide))
    0xea09#16 hread2 (by decide) i_bnez (dec_bnez m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 12#5 ≠ 0#64) = true then s.pc + 18#64 else (cpuAdvance s 2).pc } =
      cpuStep s i_bnez := by simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, cpuStep s i_bnez, hstep, rfl, hboard1, hagree1⟩

private theorem step_li8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x06#64) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_li8) m1 ∧
      s1 = cpuStep s i_li8 ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 6 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4621#16 := by
    rw [hpc, halfAt_readValue hmem 6 (by decide), lh_06]
  let exp : instruction := .Make_instruction_I (.ITYPE (8#12, zreg, .Regidx 12#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i_li8).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i_li8, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 12#5 8#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have h8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := by decide
    have he := exec_ITYPE next s hr1 8#12 0#5 12#5 .ADDI
    dsimp only [exp]; rw [hz]; simpa [h0, h8] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i_li8 exp 12#5 8#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 6) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 6) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 6 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 6 4 (by decide))
    0x4621#16 hread2 (by decide) i_li8 (dec_li8 m hboard) hret
  exact ⟨m1, cpuStep s i_li8, hstep, rfl, hboard1, hagree1⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x08#64) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_bltu) m1 ∧
      s1 = cpuStep s i_bltu ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 8 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00c5e763#32 := by
    rw [hpc, wordAt_readValue hmem 8 (by decide), lw_08]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_readValue hmem 8 (by decide), nrvc_08]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i_bltu).run next = .ok (.Retire_Success ())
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
    retire_branch m s hagree hboard 4 i_bltu (decide ((s.reg 11#5).toNat < (s.reg 12#5).toNat))
      (s.pc + 14#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 8 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 8 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 10 2 (by decide))
    0x00c5e763#32 hread4 hnrvc i_bltu (dec_bltu m hboard) hret
  have hcpu : { s with pc := if decide ((s.reg 11#5).toNat < (s.reg 12#5).toNat) = true
      then s.pc + 14#64 else (cpuAdvance s 4).pc } = cpuStep s i_bltu := by simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, cpuStep s i_bltu, hstep, rfl, hboard1, hagree1⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x0c#64)
    (hwin_d : RAMWindow (s.reg 10#5) 8)
    (hal_d : (s.reg 10#5).toNat % 8 = 0) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_sd) m1 ∧
      s1 = cpuStep s i_sd ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 12 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00053023#32 := by
    rw [hpc, wordAt_readValue hmem 12 (by decide), lw_0c]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_readValue hmem 12 (by decide), nrvc_0c]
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
    0x00053023#32 hread4 hnrvc i_sd (dec_sd m hboard) hm1_ret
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
        else s.mem p } = cpuStep s i_sd := by
    rfl
  have hagree1' : StateAgrees canRead m1 (cpuStep s i_sd) := by
    rw [← hcpu]
    simpa [h0, BitVec.add_zero, hzr, writeMem1] using hagree1
  exact ⟨m1, cpuStep s i_sd, hstep, rfl, hboard1, hagree1'⟩

private theorem step_caddi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hw : BitVec 16)
    (imm6 : BitVec 6) (imm12 : BitVec 12) (rd : BitVec 5) (ins : instruction)
    (hins : ins = .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)))
    (_hrd_nz : rd ≠ 0#5) (himm_eq : imm6.signExtend 12 = imm12)
    (himm64 : imm12.signExtend 64 = imm6.signExtend 64)
    (hoff : off + 4 ≤ 36) (heven : off % 2 = 0)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hlh : lHalf off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok ins m)
    (hstep_eq : cpuStep s ins = cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)) :
    ∃ m1 s1, stepScalar.run m = .ok (some ins) m1 ∧
      s1 = cpuStep s ins ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin : RAMWindow base 36 := by simpa [bytes0_size] using hplaced.1
  have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hba (by simpa [bytes0_size] using hwin) off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc, halfAt_readValue hmem off (by omega), hlh]
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx rd, .Regidx rd, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    rw [hins]
    dsimp only [executeSupported, executeScalar, exp]
    simp [sign_extend, Sail.BitVec.signExtend, himm_eq]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rd + imm6.signExtend 64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    simpa [exp, himm64] using exec_ITYPE next s hr1 imm12 rd rd .ADDI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 ins exp rd (s.reg rd + imm6.signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead off 4 hoff)
    hw hread2 hrvc ins hdec hret
  rw [← hstep_eq] at hagree1
  exact ⟨m1, cpuStep s ins, hstep, rfl, hboard1, hagree1⟩

private theorem step_cj {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hw : BitVec 16)
    (imm11 : BitVec 11) (imm21 : BitVec 21) (ins : instruction)
    (hins : ins = .Make_instruction_C (.C_J imm11))
    (himm_eq : (imm11 +++ 0#1).signExtend 21 = imm21)
    (himm64 : imm21.signExtend 64 = (imm11 +++ 0#1).signExtend 64)
    (himm2 : (imm21.signExtend 64).toNat % 2 = 0)
    (hoff : off + 4 ≤ 36) (heven : off % 2 = 0)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hlh : lHalf off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok ins m)
    (hstep_eq : cpuStep s ins = { s with pc := s.pc + (imm11 +++ 0#1).signExtend 64 }) :
    ∃ m1 s1, stepScalar.run m = .ok (some ins) m1 ∧
      s1 = cpuStep s ins ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin : RAMWindow base 36 := by simpa [bytes0_size] using hplaced.1
  have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hba (by simpa [bytes0_size] using hwin) off (by omega) heven
  have hread2 : readValue s.mem s.pc 2 = hw := by
    rw [hpc, halfAt_readValue hmem off (by omega), hlh]
  let exp : instruction := .Make_instruction_J (.JAL (imm21, zreg))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    rw [hins]
    dsimp only [executeSupported, executeScalar, exp]
    simp [sign_extend, Sail.BitVec.signExtend, himm_eq]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.pc + (imm11 +++ 0#1).signExtend 64)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
      lookup_setNextPC m (cpuAdvance s 2).pc
    have he := run_JAL next s hr1 hb1 0#5 imm21 (cpuAdvance s 2).pc hlink himm2 hpc2
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz, himm64] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_jump_expanded m s hagree hboard 2 ins exp (s.pc + (imm11 +++ 0#1).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead off 4 hoff)
    hw hread2 hrvc ins hdec hret
  rw [← hstep_eq] at hagree1
  exact ⟨m1, cpuStep s ins, hstep, rfl, hboard1, hagree1⟩

private theorem step_beqz {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x16#64) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_beqz) m1 ∧
      s1 = cpuStep s i_beqz ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 22 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xc591#16 := by
    rw [hpc, halfAt_readValue hmem 22 (by decide), lh_16]
  let exp : instruction := .Make_instruction_B (.BTYPE (12#13, zreg, .Regidx 11#5, .BEQ))
  have hcr : creg2reg_idx (.Cregidx 3#3) = .Regidx 11#5 := rfl
  have hexpand : (executeSupported i_beqz).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, i_beqz, exp]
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
    retire_branch_expanded m s hagree hboard 2 i_beqz exp (decide (s.reg 11#5 = 0#64)) (s.pc + 12#64)
      hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 22) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 22) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 22 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 22 4 (by decide))
    0xc591#16 hread2 (by decide) i_beqz (dec_beqz m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 11#5 = 0#64) = true then s.pc + 12#64 else (cpuAdvance s 2).pc } =
      cpuStep s i_beqz := by simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, cpuStep s i_beqz, hstep, rfl, hboard1, hagree1⟩

private theorem step_sb {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x18#64)
    (hwin_d : RAMWindow (s.reg 10#5) 1) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_sb) m1 ∧
      s1 = cpuStep s i_sb ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 24 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00050023#32 := by
    rw [hpc, wordAt_readValue hmem 24 (by decide), lw_18]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_readValue hmem 24 (by decide), nrvc_18]
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hret := retire_store_byte m s hagree hboard 10#5 0#5 0#12
    (by simpa [h0, BitVec.add_zero] using hwin_d)
  rcases hret with ⟨m1, hm1_ret, hboard1, hagree1⟩
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 24) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 24 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 24 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 26 2 (by decide))
    0x00050023#32 hread4 hnrvc i_sb (dec_sb m hboard) hm1_ret
  have hzr : (s.reg 0#5).setWidth 8 = 0#8 := rfl
  have hcpu : (CPU.mk (cpuAdvance s 4).pc s.regs
      (writeMem1 s.mem (s.reg 10#5) 0#8)) = cpuStep s i_sb :=
    rfl
  have hagree1' : StateAgrees canRead m1 (cpuStep s i_sb) := by
    rw [← hcpu]
    simpa [h0, BitVec.add_zero, hzr] using hagree1
  exact ⟨m1, cpuStep s i_sb, hstep, rfl, hboard1, hagree1'⟩

private theorem step_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x22#64)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_jr) m1 ∧
      s1 = cpuStep s i_jr ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 36, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 34 (by decide) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    by_cases hal : is_aligned_vaddr (.Virtaddr s.pc) 4 = true
    · exfalso
      rw [hpc] at hal
      have := aligned4_off_lt_32 hba hwin (by decide) (by decide) hal
      omega
    · exact Bool.eq_false_iff.mpr hal
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, halfAt_readValue hmem 34 (by decide), lh_22]
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hz : zreg = .Regidx 0#5 := rfl
  have hexpand : (executeSupported i_jr).run (setNextPC m (cpuAdvance s 2).pc) =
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
    retire_jump_expanded m s hagree hboard 2 i_jr exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 34) (size := 2) (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 34 2 (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    0x8082#16 hread2 (by decide) i_jr (dec_jr m hboard) hret
  rw [← cpuStep_jr] at hagree1
  exact ⟨m1, cpuStep s i_jr, hstep, rfl, hboard1, hagree1⟩

/-! ## Canonical Event Traces (For `PublicTrace` Non-Interference) -/

private def tailEvents (base sp : Addr) (dst : Nat) : Nat → Nat → List Event
  | _, 0 =>
    [⟨base + 0x16#64, sp, [], none⟩,
     ⟨base + 0x22#64, sp, [], none⟩]
  | written, rem + 1 =>
    [⟨base + 0x16#64, sp, [], none⟩,
     ⟨base + 0x18#64, sp, [⟨true, addr (dst + written), 1⟩], none⟩,
     ⟨base + 0x1c#64, sp, [], none⟩,
     ⟨base + 0x1e#64, sp, [], none⟩,
     ⟨base + 0x20#64, sp, [], none⟩] ++ tailEvents base sp dst (written + 1) rem

private def wideEvents (base sp : Addr) (dst : Nat) : Nat → Nat → Nat → List Event
  | written, 0, r =>
    [⟨base + 0x08#64, sp, [], none⟩] ++ tailEvents base sp dst written r
  | written, q + 1, r =>
    [⟨base + 0x08#64, sp, [], none⟩,
     ⟨base + 0x0c#64, sp, [⟨true, addr (dst + written), 8⟩], none⟩,
     ⟨base + 0x10#64, sp, [], none⟩,
     ⟨base + 0x12#64, sp, [], none⟩,
     ⟨base + 0x14#64, sp, [], none⟩] ++ wideEvents base sp dst (written + 8) q r

private def expectedEvents (base sp : Addr) (dst n : Nat) : List Event :=
  [⟨base, sp, [], none⟩, ⟨base + 0x04#64, sp, [], none⟩] ++
    if dst % 8 = 0 then
      [⟨base + 0x06#64, sp, [], none⟩] ++ wideEvents base sp dst 0 (n / 8) (n % 8)
    else
      tailEvents base sp dst 0 n

private theorem tailEvents_length (base sp : Addr) (dst : Nat) :
    ∀ rem written, (tailEvents base sp dst written rem).length = 5 * rem + 2
  | 0, _ => rfl
  | rem + 1, written => by
    simp [tailEvents, tailEvents_length base sp dst rem (written + 1)]
    omega

private theorem wideEvents_length (base sp : Addr) (dst : Nat) :
    ∀ q written r, (wideEvents base sp dst written q r).length = 5 * q + 5 * r + 3
  | 0, written, r => by simp [wideEvents, tailEvents_length]
  | q + 1, written, r => by
    simp [wideEvents, wideEvents_length base sp dst q (written + 8) r]
    omega

private theorem expectedEvents_length (base sp : Addr) (dst n : Nat) :
    (expectedEvents base sp dst n).length ≤ 5 * n + 7 := by
  unfold expectedEvents
  split
  · simp only [List.length_append, List.length_cons, List.length_nil, wideEvents_length]
    have hdiv : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, tailEvents_length]; omega

/-! ## Loop State & Two-Loop Execution -/

private structure LoopInv (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (written rem : Nat) (s : CPU) : Prop where
  placed : Loaded e.base s
  a0 : s.reg 10#5 = addr (a.dst + written)
  a1 : s.reg 11#5 = BitVec.ofNat 64 rem
  ra : s.reg 1#5 = e.cpu.reg 1#5
  sp : s.reg 2#5 = e.cpu.reg 2#5
  preserved : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  zeroed : ∀ j < written, s.mem (addr (a.dst + j)) = 0#8
  unchanged : ∀ p, ¬Within a.dst a.n p → s.mem p = m p

private theorem cpuPut_reg_eq (s : CPU) (d : Reg) (v : Addr) (hd : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [hd]

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (v : Addr) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases h0 : r = 0#5
  · subst h0; rfl
  · simp [h0, hne]

private theorem lp64dPreserved_ne_10 (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 10#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lp64dPreserved_ne_11 (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 11#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lp64dPreserved_ne_12 (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 12#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem addr_within_self (dst n j : Nat) (hFit : Fits dst n) (hj : j < n) :
    Within dst n (addr (dst + j)) := by
  unfold Lantern.Reference.Fits at hFit; unfold Lantern.Reference.Within
  have hf : dst + j < 2 ^ 64 := by omega
  simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega

private theorem tailLoop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (himgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hwin_all : ∀ p, Within a.dst a.n p → RAMWindow p 1)
    (hApart : ∀ p, Within a.dst a.n p → ¬image e p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ rem written ms s, written + rem = a.n →
      s.pc = e.base + 0x16#64 → ScalarBoard ms → StateAgrees e.canRead ms s →
      LoopInv e m a written rem s →
      ∃ fSail fCpu,
        SailWalk e.canRead ms s fSail fCpu (tailEvents e.base (e.cpu.reg 2#5) a.dst written rem) ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ j < a.n, fCpu.mem (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst a.n p → fCpu.mem p = m p) := by
  intro rem
  induction rem with
  | zero =>
    intro written ms s hsum hpc hbd hag hs
    have hwn : written = a.n := by omega
    subst hwn
    obtain ⟨m1, s1, hm1, hs1, hbd1, hag1⟩ := step_beqz ms s e.base hag hbd hs.placed himgRead hpc
    have hs1_pc : s1.pc = e.base + 0x22#64 := by
      rw [hs1, cpuStep_beqz, hs.a1]
      simp [hpc, BitVec.add_assoc]
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by rw [hs1, cpuStep_beqz]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1, cpuStep_beqz]
    have hpl1 : Loaded e.base s1 := loaded_of_mem_eq hs.placed hs1_mem
    have hra1 : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_reg 1#5, hs.ra]; exact hra_even
    obtain ⟨m2, s2, hm2, hs2, _, hag2⟩ := step_jr m1 s1 e.base hag1 hbd1 hpl1 himgRead hs1_pc hra1
    have hs2_pc : s2.pc = e.cpu.reg 1#5 := by rw [hs2, cpuStep_jr, hs1_reg 1#5, hs.ra]
    have hs2_reg : ∀ r, s2.reg r = s.reg r := fun r => by rw [hs2, cpuStep_jr]; exact hs1_reg r
    have hs2_mem : s2.mem = s.mem := by rw [hs2, cpuStep_jr, hs1_mem]
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s i_beqz, none⟩ : Event) =
        ⟨e.base + 0x16#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hpc, hs.sp]; rfl
    have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_jr, none⟩ : Event) =
        ⟨e.base + 0x22#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs1_pc, hs1_reg 2#5, hs.sp]; rfl
    refine ⟨m2, s2, ?_, hs2_pc, ?_, ?_, ?_⟩
    · dsimp only [tailEvents]
      rw [← hev0, ← hev1]
      exact GenericSailWalk.step (i := i_beqz) rfl hm1 hs1 hag1
        (GenericSailWalk.last (i := i_jr) rfl hm2 hs2 hag2)
    · intro r hr; rw [hs2_reg]; exact hs.preserved r hr
    · intro j hj; rw [hs2_mem]; exact hs.zeroed j hj
    · intro p hp; rw [hs2_mem]; exact hs.unchanged p hp
  | succ rem ih =>
    intro written ms s hsum hpc hbd hag hs
    have hrem_lt : rem + 1 < 2 ^ 64 := by have := hent.2.1; omega
    have ha1_ne : s.reg 11#5 ≠ 0#64 := by
      rw [hs.a1]
      intro h0
      have htn := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at htn
    obtain ⟨m1, s1, hm1, hs1, hbd1, hag1⟩ := step_beqz ms s e.base hag hbd hs.placed himgRead hpc
    have hs1_pc : s1.pc = e.base + 0x18#64 := by
      rw [hs1, cpuStep_beqz]
      simp [ha1_ne, cpuAdvance, hpc, BitVec.add_assoc]
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by rw [hs1, cpuStep_beqz]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1, cpuStep_beqz]
    have hpl1 : Loaded e.base s1 := loaded_of_mem_eq hs.placed hs1_mem
    have hwin_w : Within a.dst a.n (addr (a.dst + written)) :=
      addr_within_self a.dst a.n written hent.2.2 (by omega)
    have hwin1 : RAMWindow (s1.reg 10#5) 1 := by
      rw [hs1_reg 10#5, hs.a0]; exact hwin_all _ hwin_w
    obtain ⟨m2, s2, hm2, hs2, hbd2, hag2⟩ := step_sb m1 s1 e.base hag1 hbd1 hpl1 himgRead hs1_pc hwin1
    have hs2_pc : s2.pc = e.base + 0x1c#64 := by
      rw [hs2, cpuStep_sb]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
    have hs2_reg : ∀ r, s2.reg r = s.reg r := fun r => by
      rw [hs2, cpuStep_sb]; exact hs1_reg r
    have hs2_mem : s2.mem = writeMem1 s.mem (addr (a.dst + written)) 0#8 := by
      rw [hs2, cpuStep_sb, hs1_reg 10#5, hs.a0, hs1_mem]
    have hpl2 : Loaded e.base s2 := by
      refine ⟨hs.placed.1, hs.placed.2.1, fun i hi => ?_⟩
      rw [hs2_mem]; unfold writeMem1
      have hne : e.base + BitVec.ofNat 64 i ≠ addr (a.dst + written) := by
        intro heq
        apply hApart _ hwin_w
        rw [← heq]
        have hi36 : i < 36 := by rw [bytes0_size] at hi; exact hi
        unfold Contract.image Within
        rw [hfix.1, bytes0_size]
        have hno := hs.placed.1.noWrap
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
      simp [hne, hs.placed.2.2 i hi]
    have hstep_add1 : cpuStep s2 i_add1 = cpuPut (cpuAdvance s2 2) 10#5 (s2.reg 10#5 + 1#64) :=
      cpuStep_add1 s2
    obtain ⟨m3, s3, hm3, hs3, hbd3, hag3⟩ :=
      step_caddi m2 s2 e.base 28 0x0505#16 1#6 1#12 10#5 i_add1
        rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        hag2 hbd2 hpl2 himgRead hs2_pc lh_1c (by decide) (dec_add1 m2 hbd2) hstep_add1
    have hs3_pc : s3.pc = e.base + 0x1e#64 := by
      rw [hs3, cpuStep_add1, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
    have hs3_a0 : s3.reg 10#5 = addr (a.dst + (written + 1)) := by
      rw [hs3, cpuStep_add1, cpuPut_reg_eq _ _ _ (by decide), hs2_reg 10#5, hs.a0]
      simp only [addr, Lantern.Reference.addr]
      simpa [Nat.add_assoc] using (BitVec.ofNat_add (n := 64) (a.dst + written) 1).symm
    have hs3_reg_ne : ∀ r, r ≠ 10#5 → s3.reg r = s.reg r := fun r hr => by
      rw [hs3, cpuStep_add1, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]; exact hs2_reg r
    have hs3_mem : s3.mem = s2.mem := by rw [hs3, cpuStep_add1]; rfl
    have hpl3 : Loaded e.base s3 := loaded_of_mem_eq hpl2 hs3_mem
    have himm_sub1 : (0x3f#6 : BitVec 6).signExtend 12 = 0xfff#12 := by decide
    have himm_sub1_64 : (0xfff#12 : BitVec 12).signExtend 64 = (0x3f#6 : BitVec 6).signExtend 64 := by decide
    have hstep_sub1 : cpuStep s3 i_sub1 =
        cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 11#5 + (0x3f#6 : BitVec 6).signExtend 64) := by
      rw [cpuStep_sub1]; rfl
    obtain ⟨m4, s4, hm4, hs4, hbd4, hag4⟩ :=
      step_caddi m3 s3 e.base 30 0x15fd#16 0x3f#6 0xfff#12 11#5 i_sub1
        rfl (by decide) himm_sub1 himm_sub1_64 (by decide) (by decide)
        hag3 hbd3 hpl3 himgRead hs3_pc lh_1e (by decide) (dec_sub1 m3 hbd3) hstep_sub1
    have hs4_pc : s4.pc = e.base + 0x20#64 := by
      rw [hs4, cpuStep_sub1, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
    have hs4_a1 : s4.reg 11#5 = BitVec.ofNat 64 rem := by
      rw [hs4, cpuStep_sub1, cpuPut_reg_eq _ _ _ (by decide),
        hs3_reg_ne 11#5 (by decide), hs.a1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      have h1 : (BitVec.ofNat 64 (rem + 1)).toNat = rem + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (0xffffffffffffffff#64 : Addr).toNat = 2 ^ 64 - 1 := by decide
      have h3 : (BitVec.ofNat 64 rem).toNat = rem := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, h3, show rem + 1 + (2 ^ 64 - 1) = 2 ^ 64 + rem by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hs4_reg_ne : ∀ r, r ≠ 11#5 → s4.reg r = s3.reg r := fun r hr => by
      rw [hs4, cpuStep_sub1, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
    have hs4_mem : s4.mem = s3.mem := by rw [hs4, cpuStep_sub1]; rfl
    have hpl4 : Loaded e.base s4 := loaded_of_mem_eq hpl3 hs4_mem
    have hstep_jb : cpuStep s4 i_j_b = { s4 with pc := s4.pc + (0x7fb#11 +++ 0#1).signExtend 64 } := by
      rw [cpuStep_jb]; rfl
    obtain ⟨m5, s5, hm5, hs5, hbd5, hag5⟩ :=
      step_cj m4 s4 e.base 32 0xbfdd#16 0x7fb#11 (-10#21) i_j_b
        rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        hag4 hbd4 hpl4 himgRead hs4_pc lh_20 (by decide) (dec_jb m4 hbd4) hstep_jb
    have hs5_pc : s5.pc = e.base + 0x16#64 := by
      rw [hs5, cpuStep_jb]; simp [hs4_pc, BitVec.add_assoc]
    have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => by rw [hs5, cpuStep_jb]; simp [CPU.reg]
    have hs5_mem : s5.mem = s2.mem := by rw [hs5, cpuStep_jb, hs4_mem, hs3_mem]
    have hinv5 : LoopInv e m a (written + 1) rem s5 := by
      refine
        { placed := loaded_of_mem_eq hpl4 (by rw [hs5, cpuStep_jb])
          a0 := by rw [hs5_reg, hs4_reg_ne 10#5 (by decide), hs3_a0]
          a1 := by rw [hs5_reg, hs4_a1]
          ra := by rw [hs5_reg, hs4_reg_ne 1#5 (by decide), hs3_reg_ne 1#5 (by decide), hs.ra]
          sp := by rw [hs5_reg, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp]
          preserved := fun r hr => by
            rw [hs5_reg, hs4_reg_ne _ (lp64dPreserved_ne_11 r hr),
              hs3_reg_ne _ (lp64dPreserved_ne_10 r hr)]
            exact hs.preserved r hr
          zeroed := fun j hj => by
            rw [hs5_mem, hs2_mem]; unfold writeMem1
            by_cases hjw : j = written
            · subst hjw; simp
            · have hne : addr (a.dst + j) ≠ addr (a.dst + written) := by
                intro heq
                have htn := congrArg BitVec.toNat heq
                have hf1 : a.dst + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
                have hf2 : a.dst + written < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
                simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hf1, Nat.mod_eq_of_lt hf2] at htn
                omega
              simp [hne, hs.zeroed j (by omega)]
          unchanged := fun p hp => by
            rw [hs5_mem, hs2_mem]; unfold writeMem1
            have hne : p ≠ addr (a.dst + written) := fun heq => hp (by rw [heq]; exact hwin_w)
            simp [hne, hs.unchanged p hp] }
    obtain ⟨fSail, fCpu, hwalk, hpc_f, hpres_f, hzero_f, hunch_f⟩ :=
      ih (written + 1) m5 s5 (by omega) hs5_pc hbd5 hag5 hinv5
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s i_beqz, none⟩ : Event) =
        ⟨e.base + 0x16#64, e.cpu.reg 2#5, [], none⟩ := by rw [hpc, hs.sp]; rfl
    have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_sb, none⟩ : Event) =
        ⟨e.base + 0x18#64, e.cpu.reg 2#5, [⟨true, addr (a.dst + written), 1⟩], none⟩ := by
      rw [hs1_pc, hs1_reg 2#5, hs.sp]
      simp [dataAccessesAt, i_sb, hs1_reg 10#5, hs.a0]
    have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_add1, none⟩ : Event) =
        ⟨e.base + 0x1c#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs2_pc, hs2_reg 2#5, hs.sp]; rfl
    have hev3 : (⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_sub1, none⟩ : Event) =
        ⟨e.base + 0x1e#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs3_pc, hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    have hev4 : (⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_j_b, none⟩ : Event) =
        ⟨e.base + 0x20#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs4_pc, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    refine ⟨fSail, fCpu, ?_, hpc_f, hpres_f, hzero_f, hunch_f⟩
    dsimp only [tailEvents]
    rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4]
    exact GenericSailWalk.step (i := i_beqz) rfl hm1 hs1 hag1
      (GenericSailWalk.step (i := i_sb) rfl hm2 hs2 hag2
        (GenericSailWalk.step (i := i_add1) rfl hm3 hs3 hag3
          (GenericSailWalk.step (i := i_sub1) rfl hm4 hs4 hag4
            (GenericSailWalk.step (i := i_j_b) rfl hm5 hs5 hag5 hwalk))))

private theorem wideLoop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (himgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hwin_all : ∀ p, Within a.dst a.n p → RAMWindow p 1)
    (hApart : ∀ p, Within a.dst a.n p → ¬image e p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ q written r ms s, r < 8 → written + (8 * q + r) = a.n →
      a.dst % 8 = 0 → written % 8 = 0 →
      s.pc = e.base + 0x08#64 → s.reg 12#5 = 8#64 →
      ScalarBoard ms → StateAgrees e.canRead ms s →
      LoopInv e m a written (8 * q + r) s →
      ∃ fSail fCpu,
        SailWalk e.canRead ms s fSail fCpu (wideEvents e.base (e.cpu.reg 2#5) a.dst written q r) ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ j < a.n, fCpu.mem (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst a.n p → fCpu.mem p = m p) := by
  intro q
  induction q with
  | zero =>
    intro written r ms s hr hsum _hdmod _hwmod hpc ha2 hbd hag hs
    have hrem : 8 * 0 + r = r := by omega
    rw [hrem] at hsum hs
    have hlt : (s.reg 11#5).toNat < (s.reg 12#5).toNat := by
      rw [hs.a1, ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
      simpa using hr
    obtain ⟨m1, s1, hm1, hs1, hbd1, hag1⟩ := step_bltu ms s e.base hag hbd hs.placed himgRead hpc
    have hs1_pc : s1.pc = e.base + 0x16#64 := by
      rw [hs1, cpuStep_bltu]
      simp [hlt, hpc, BitVec.add_assoc]
    have hs1_reg : ∀ x, s1.reg x = s.reg x := fun x => by rw [hs1, cpuStep_bltu]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1, cpuStep_bltu]
    have hinv1 : LoopInv e m a written r s1 :=
      { placed := loaded_of_mem_eq hs.placed hs1_mem
        a0 := by rw [hs1_reg, hs.a0]
        a1 := by rw [hs1_reg, hs.a1]
        ra := by rw [hs1_reg, hs.ra]
        sp := by rw [hs1_reg, hs.sp]
        preserved := fun x hx => by rw [hs1_reg]; exact hs.preserved x hx
        zeroed := fun j hj => by rw [hs1_mem]; exact hs.zeroed j hj
        unchanged := fun p hp => by rw [hs1_mem]; exact hs.unchanged p hp }
    obtain ⟨fSail, fCpu, hwalk, hpc_f, hpres_f, hzero_f, hunch_f⟩ :=
      tailLoop e m a hent hfix himgRead hwin_all hApart hra_even r written m1 s1
        hsum hs1_pc hbd1 hag1 hinv1
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s i_bltu, none⟩ : Event) =
        ⟨e.base + 0x08#64, e.cpu.reg 2#5, [], none⟩ := by rw [hpc, hs.sp]; rfl
    refine ⟨fSail, fCpu, ?_, hpc_f, hpres_f, hzero_f, hunch_f⟩
    dsimp only [wideEvents]
    rw [← hev0]
    exact GenericSailWalk.step (i := i_bltu) rfl hm1 hs1 hag1 hwalk
  | succ q ih =>
    intro written r ms s hr hsum hdmod hwmod hpc ha2 hbd hag hs
    have hrem_lt : 8 * (q + 1) + r < 2 ^ 64 := by have := hent.2.1; omega
    have hge : ¬((s.reg 11#5).toNat < (s.reg 12#5).toNat) := by
      rw [hs.a1, ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
      show ¬(8 * (q + 1) + r < 8)
      omega
    obtain ⟨m1, s1, hm1, hs1, hbd1, hag1⟩ := step_bltu ms s e.base hag hbd hs.placed himgRead hpc
    have hs1_pc : s1.pc = e.base + 0x0c#64 := by
      rw [hs1, cpuStep_bltu]
      simp [hge, cpuAdvance, hpc, BitVec.add_assoc]
    have hs1_reg : ∀ x, s1.reg x = s.reg x := fun x => by rw [hs1, cpuStep_bltu]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1, cpuStep_bltu]
    have hpl1 : Loaded e.base s1 := loaded_of_mem_eq hs.placed hs1_mem
    have hwin8 : RAMWindow (s1.reg 10#5) 8 := by
      rw [hs1_reg 10#5, hs.a0]
      exact ramWindow_of_sub hwin_all hent.2.2 (by omega : 0 < 8) (by omega : written + 8 ≤ a.n)
    have hal8 : (s1.reg 10#5).toNat % 8 = 0 := by
      rw [hs1_reg 10#5, hs.a0]
      have hf : a.dst + written < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
      simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
      omega
    obtain ⟨m2, s2, hm2, hs2, hbd2, hag2⟩ := step_sd m1 s1 e.base hag1 hbd1 hpl1 himgRead hs1_pc hwin8 hal8
    have hs2_pc : s2.pc = e.base + 0x10#64 := by
      rw [hs2, cpuStep_sd]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
    have hs2_reg : ∀ x, s2.reg x = s.reg x := fun x => by rw [hs2, cpuStep_sd]; exact hs1_reg x
    have hs2_mem : s2.mem = store64Mem s.mem (addr (a.dst + written)) 0#64 := by
      rw [hs2, cpuStep_sd, hs1_reg 10#5, hs.a0, hs1_mem]
    have hfit8 : Fits (a.dst + written) 8 := by
      have := hent.2.2; unfold Fits at this ⊢; omega
    have hpl2 : Loaded e.base s2 := by
      refine ⟨hs.placed.1, hs.placed.2.1, fun i hi => ?_⟩
      rw [hs2_mem]
      have hnot_in : ¬Within (a.dst + written) 8 (e.base + BitVec.ofNat 64 i) := by
        intro hw8
        have hw_all : Within a.dst a.n (e.base + BitVec.ofNat 64 i) := by
          unfold Within at hw8 ⊢; omega
        apply hApart _ hw_all
        have hi36 : i < 36 := by rw [bytes0_size] at hi; exact hi
        unfold Contract.image Within
        rw [hfix.1, bytes0_size]
        have hno := hs.placed.1.noWrap
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
      rw [store64Mem_outside s.mem (a.dst + written) 0#64 hfit8 _ hnot_in]
      exact hs.placed.2.2 i hi
    have hstep_add8 : cpuStep s2 i_add8 = cpuPut (cpuAdvance s2 2) 10#5 (s2.reg 10#5 + 8#64) :=
      cpuStep_add8 s2
    obtain ⟨m3, s3, hm3, hs3, hbd3, hag3⟩ :=
      step_caddi m2 s2 e.base 16 0x0521#16 8#6 8#12 10#5 i_add8
        rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        hag2 hbd2 hpl2 himgRead hs2_pc lh_10 (by decide) (dec_add8 m2 hbd2) hstep_add8
    have hs3_pc : s3.pc = e.base + 0x12#64 := by
      rw [hs3, cpuStep_add8, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
    have hs3_a0 : s3.reg 10#5 = addr (a.dst + (written + 8)) := by
      rw [hs3, cpuStep_add8, cpuPut_reg_eq _ _ _ (by decide), hs2_reg 10#5, hs.a0]
      simp only [addr, Lantern.Reference.addr]
      simpa [Nat.add_assoc] using (BitVec.ofNat_add (n := 64) (a.dst + written) 8).symm
    have hs3_reg_ne : ∀ x, x ≠ 10#5 → s3.reg x = s.reg x := fun x hx => by
      rw [hs3, cpuStep_add8, cpuPut_reg_ne _ _ _ _ hx, cpuAdvance_reg]; exact hs2_reg x
    have hs3_mem : s3.mem = s2.mem := by rw [hs3, cpuStep_add8]; rfl
    have hpl3 : Loaded e.base s3 := loaded_of_mem_eq hpl2 hs3_mem
    have himm_sub8 : (0x38#6 : BitVec 6).signExtend 12 = 0xff8#12 := by decide
    have himm_sub8_64 : (0xff8#12 : BitVec 12).signExtend 64 = (0x38#6 : BitVec 6).signExtend 64 := by decide
    have hstep_sub8 : cpuStep s3 i_sub8 =
        cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 11#5 + (0x38#6 : BitVec 6).signExtend 64) := by
      rw [cpuStep_sub8]; rfl
    obtain ⟨m4, s4, hm4, hs4, hbd4, hag4⟩ :=
      step_caddi m3 s3 e.base 18 0x15e1#16 0x38#6 0xff8#12 11#5 i_sub8
        rfl (by decide) himm_sub8 himm_sub8_64 (by decide) (by decide)
        hag3 hbd3 hpl3 himgRead hs3_pc lh_12 (by decide) (dec_sub8 m3 hbd3) hstep_sub8
    have hs4_pc : s4.pc = e.base + 0x14#64 := by
      rw [hs4, cpuStep_sub8, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
    have hs4_a1 : s4.reg 11#5 = BitVec.ofNat 64 (8 * q + r) := by
      rw [hs4, cpuStep_sub8, cpuPut_reg_eq _ _ _ (by decide),
        hs3_reg_ne 11#5 (by decide), hs.a1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      have h1 : (BitVec.ofNat 64 (8 * (q + 1) + r)).toNat = 8 * (q + 1) + r := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (0xfffffffffffffff8#64 : Addr).toNat = 2 ^ 64 - 8 := by decide
      have h3 : (BitVec.ofNat 64 (8 * q + r)).toNat = 8 * q + r := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, h3, show 8 * (q + 1) + r + (2 ^ 64 - 8) = 2 ^ 64 + (8 * q + r) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hs4_reg_ne : ∀ x, x ≠ 11#5 → s4.reg x = s3.reg x := fun x hx => by
      rw [hs4, cpuStep_sub8, cpuPut_reg_ne _ _ _ _ hx, cpuAdvance_reg]
    have hs4_mem : s4.mem = s3.mem := by rw [hs4, cpuStep_sub8]; rfl
    have hpl4 : Loaded e.base s4 := loaded_of_mem_eq hpl3 hs4_mem
    have hstep_jw : cpuStep s4 i_j_w = { s4 with pc := s4.pc + (0x7fa#11 +++ 0#1).signExtend 64 } := by
      rw [cpuStep_jw]; rfl
    obtain ⟨m5, s5, hm5, hs5, hbd5, hag5⟩ :=
      step_cj m4 s4 e.base 20 0xbfd5#16 0x7fa#11 (-12#21) i_j_w
        rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        hag4 hbd4 hpl4 himgRead hs4_pc lh_14 (by decide) (dec_jw m4 hbd4) hstep_jw
    have hs5_pc : s5.pc = e.base + 0x08#64 := by
      rw [hs5, cpuStep_jw]; simp [hs4_pc, BitVec.add_assoc]
    have hs5_reg : ∀ x, s5.reg x = s4.reg x := fun x => by rw [hs5, cpuStep_jw]; simp [CPU.reg]
    have hs5_a2 : s5.reg 12#5 = 8#64 := by
      rw [hs5_reg, hs4_reg_ne 12#5 (by decide), hs3_reg_ne 12#5 (by decide), ha2]
    have hs5_mem : s5.mem = s2.mem := by rw [hs5, cpuStep_jw, hs4_mem, hs3_mem]
    have hinv5 : LoopInv e m a (written + 8) (8 * q + r) s5 := by
      refine
        { placed := loaded_of_mem_eq hpl4 (by rw [hs5, cpuStep_jw])
          a0 := by rw [hs5_reg, hs4_reg_ne 10#5 (by decide), hs3_a0]
          a1 := by rw [hs5_reg, hs4_a1]
          ra := by rw [hs5_reg, hs4_reg_ne 1#5 (by decide), hs3_reg_ne 1#5 (by decide), hs.ra]
          sp := by rw [hs5_reg, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp]
          preserved := fun x hx => by
            rw [hs5_reg, hs4_reg_ne _ (lp64dPreserved_ne_11 x hx),
              hs3_reg_ne _ (lp64dPreserved_ne_10 x hx)]
            exact hs.preserved x hx
          zeroed := fun j hj => by
            rw [hs5_mem, hs2_mem]
            by_cases hjw : j < written
            · have hnot_in : ¬Within (a.dst + written) 8 (addr (a.dst + j)) := by
                unfold Within
                have hf : a.dst + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
                simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega
              rw [store64Mem_outside s.mem (a.dst + written) 0#64 hfit8 _ hnot_in]
              exact hs.zeroed j hjw
            · have hk : j - written < 8 := by omega
              have hjeq : a.dst + j = (a.dst + written) + (j - written) := by omega
              rw [hjeq, store64Mem_byte s.mem (a.dst + written) 0#64 hfit8 (j - written) hk]
              simp [BitVec.extractLsb']
          unchanged := fun p hp => by
            rw [hs5_mem, hs2_mem]
            have hnot_in : ¬Within (a.dst + written) 8 p := by
              intro hw8; apply hp; unfold Within at hw8 ⊢; omega
            rw [store64Mem_outside s.mem (a.dst + written) 0#64 hfit8 p hnot_in]
            exact hs.unchanged p hp }
    obtain ⟨fSail, fCpu, hwalk, hpc_f, hpres_f, hzero_f, hunch_f⟩ :=
      ih (written + 8) r m5 s5 hr (by omega) hdmod (by omega) hs5_pc hs5_a2 hbd5 hag5 hinv5
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s i_bltu, none⟩ : Event) =
        ⟨e.base + 0x08#64, e.cpu.reg 2#5, [], none⟩ := by rw [hpc, hs.sp]; rfl
    have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_sd, none⟩ : Event) =
        ⟨e.base + 0x0c#64, e.cpu.reg 2#5, [⟨true, addr (a.dst + written), 8⟩], none⟩ := by
      rw [hs1_pc, hs1_reg 2#5, hs.sp]
      simp [dataAccessesAt, i_sd, hs1_reg 10#5, hs.a0]
    have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_add8, none⟩ : Event) =
        ⟨e.base + 0x10#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs2_pc, hs2_reg 2#5, hs.sp]; rfl
    have hev3 : (⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_sub8, none⟩ : Event) =
        ⟨e.base + 0x12#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs3_pc, hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    have hev4 : (⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_j_w, none⟩ : Event) =
        ⟨e.base + 0x14#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs4_pc, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    refine ⟨fSail, fCpu, ?_, hpc_f, hpres_f, hzero_f, hunch_f⟩
    dsimp only [wideEvents]
    rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4]
    exact GenericSailWalk.step (i := i_bltu) rfl hm1 hs1 hag1
      (GenericSailWalk.step (i := i_sd) rfl hm2 hs2 hag2
        (GenericSailWalk.step (i := i_add8) rfl hm3 hs3 hag3
          (GenericSailWalk.step (i := i_sub8) rfl hm4 hs4 hag4
            (GenericSailWalk.step (i := i_j_w) rfl hm5 hs5 hag5 hwalk))))

/-! ## Full Function Execution & Equivalence (`Equal`, `PublicTrace`, `NonVacuity`) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu,
      SailWalk e.canRead e.sail e.cpu fSail fCpu (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ j < a.n, fCpu.mem (addr (a.dst + j)) = 0#8) ∧
      (∀ p, ¬Within a.dst a.n p → fCpu.mem p = m p) := by
  have hboard : ScalarBoard e.sail := by
    have hb := hadm.board; rw [hfix.2.2.2.1] at hb; exact hb
  have hagree : StateAgrees e.canRead e.sail e.cpu := by
    have hv := hadm.view; rw [hfix.2.2.1] at hv; exact hv
  have hplaced : Loaded e.base e.cpu := by
    have hp := hadm.placed; rw [hfix.2.2.2.2.1] at hp; exact hp
  have himgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true := by
    have hir := hadm.imageRead
    rw [hfix.2.2.2.2.2.1, bytes0_size] at hir
    exact hir
  have hpc0 : e.cpu.pc = e.base := by
    have hpc := hadm.pc
    rw [hfix.2.1] at hpc
    simpa using hpc
  have ha0 : e.cpu.reg 10#5 = addr a.dst := by
    simpa [argsList, Zero.argsList] using hadm.argRegs 0 (by simp [argsList, Zero.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.n := by
    simpa [argsList, Zero.argsList] using hadm.argRegs 1 (by simp [argsList, Zero.argsList])
  have hmem_eq : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hwin_all : ∀ p, Within a.dst a.n p → RAMWindow p 1 := fun p hp =>
    hfix.2.2.2.2.2.2.1 p (hadm.writePerm p hp).1
  have hApart : ∀ p, Within a.dst a.n p → ¬Contract.image e p := fun p hp himg =>
    hadm.dataApart p hp (by simpa [Contract.image] using himg)
  have hra_even : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  obtain ⟨m1, s1, hm1, hs1, hbd1, hag1⟩ :=
    step_andi e.sail e.cpu e.base hagree hboard hplaced himgRead (by simpa using hpc0)
  have hs1_pc : s1.pc = e.base + 0x04#64 := by
    rw [hs1, cpuStep_andi, cpuPut_pc]; simp [cpuAdvance, hpc0]
  have hs1_a2 : s1.reg 12#5 = BitVec.ofNat 64 (a.dst % 8) := by
    rw [hs1, cpuStep_andi, cpuPut_reg_eq _ _ _ (by decide), ha0]
    apply BitVec.eq_of_toNat_eq
    have hd_lt : a.dst < 2 ^ 64 := hent.1
    have hand7 : a.dst &&& 7 = a.dst % 8 := by
      rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt (by omega : 7 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.dst % 8 < 2 ^ 64), hand7]
  have hs1_reg_ne : ∀ r, r ≠ 12#5 → s1.reg r = e.cpu.reg r := fun r hr => by
    rw [hs1, cpuStep_andi, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_andi]; rfl
  have hpl1 : Loaded e.base s1 := loaded_of_mem_eq hplaced hs1_mem
  obtain ⟨m2, s2, hm2, hs2, hbd2, hag2⟩ :=
    step_bnez m1 s1 e.base hag1 hbd1 hpl1 himgRead hs1_pc
  have hs2_reg : ∀ r, s2.reg r = s1.reg r := fun r => by rw [hs2, cpuStep_bnez]; rfl
  have hs2_mem : s2.mem = s1.mem := by rw [hs2, cpuStep_bnez]
  have hpl2 : Loaded e.base s2 := loaded_of_mem_eq hpl1 hs2_mem
  have hev0 : (⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_andi, none⟩ : Event) =
      ⟨e.base, e.cpu.reg 2#5, [], none⟩ := by rw [hpc0]; rfl
  have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_bnez, none⟩ : Event) =
      ⟨e.base + 0x04#64, e.cpu.reg 2#5, [], none⟩ := by
    rw [hs1_pc, hs1_reg_ne 2#5 (by decide)]; rfl
  by_cases hmod : a.dst % 8 = 0
  · have ha2_z : s1.reg 12#5 = 0#64 := by rw [hs1_a2, hmod]
    have hs2_pc : s2.pc = e.base + 0x06#64 := by
      rw [hs2, cpuStep_bnez]
      simp [ha2_z, cpuAdvance, hs1_pc, BitVec.add_assoc]
    obtain ⟨m3, s3, hm3, hs3, hbd3, hag3⟩ :=
      step_li8 m2 s2 e.base hag2 hbd2 hpl2 himgRead hs2_pc
    have hs3_pc : s3.pc = e.base + 0x08#64 := by
      rw [hs3, cpuStep_li8, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
    have hs3_a2 : s3.reg 12#5 = 8#64 := by
      rw [hs3, cpuStep_li8, cpuPut_reg_eq _ _ _ (by decide)]
    have hs3_reg_ne : ∀ r, r ≠ 12#5 → s3.reg r = e.cpu.reg r := fun r hr => by
      rw [hs3, cpuStep_li8, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg, hs2_reg, hs1_reg_ne r hr]
    have hs3_mem : s3.mem = e.cpu.mem := by
      rw [hs3, cpuStep_li8]; exact hs2_mem.trans hs1_mem
    have hinv3 : LoopInv e m a 0 (8 * (a.n / 8) + a.n % 8) s3 :=
      { placed := loaded_of_mem_eq hpl2 (by rw [hs3, cpuStep_li8]; rfl)
        a0 := by rw [hs3_reg_ne 10#5 (by decide), ha0, Nat.add_zero]
        a1 := by
          rw [hs3_reg_ne 11#5 (by decide), ha1]
          have hdiv : 8 * (a.n / 8) + a.n % 8 = a.n := Nat.div_add_mod a.n 8
          rw [hdiv]
        ra := hs3_reg_ne 1#5 (by decide)
        sp := hs3_reg_ne 2#5 (by decide)
        preserved := fun r hr => hs3_reg_ne _ (lp64dPreserved_ne_12 r hr)
        zeroed := fun j hj => by omega
        unchanged := fun p _ => by rw [hs3_mem, hmem_eq] }
    obtain ⟨fSail, fCpu, hwalk, hpc_f, hpres_f, hzero_f, hunch_f⟩ :=
      wideLoop e m a hent hfix himgRead hwin_all hApart hra_even
        (a.n / 8) 0 (a.n % 8) m3 s3 (Nat.mod_lt a.n (by omega))
        (by have := Nat.div_add_mod a.n 8; omega)
        hmod rfl hs3_pc hs3_a2 hbd3 hag3 hinv3
    have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_li8, none⟩ : Event) =
        ⟨e.base + 0x06#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs2_pc, hs2_reg 2#5, hs1_reg_ne 2#5 (by decide)]; rfl
    refine ⟨fSail, fCpu, ?_, hpc_f, hpres_f, hzero_f, hunch_f⟩
    dsimp only [expectedEvents]
    simp only [hmod, ↓reduceIte]
    rw [← hev0, ← hev1, ← hev2]
    exact GenericSailWalk.step (i := i_andi) rfl hm1 hs1 hag1
      (GenericSailWalk.step (i := i_bnez) rfl hm2 hs2 hag2
        (GenericSailWalk.step (i := i_li8) rfl hm3 hs3 hag3 hwalk))
  · have ha2_nz : s1.reg 12#5 ≠ 0#64 := by
      rw [hs1_a2]
      intro h0
      have htn := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.dst % 8 < 2 ^ 64)] at htn
      exact hmod htn
    have hs2_pc : s2.pc = e.base + 0x16#64 := by
      rw [hs2, cpuStep_bnez]
      simp [ha2_nz, hs1_pc, BitVec.add_assoc]
    have hinv2 : LoopInv e m a 0 a.n s2 :=
      { placed := hpl2
        a0 := by rw [hs2_reg 10#5, hs1_reg_ne 10#5 (by decide), ha0, Nat.add_zero]
        a1 := by rw [hs2_reg 11#5, hs1_reg_ne 11#5 (by decide), ha1]
        ra := by rw [hs2_reg 1#5, hs1_reg_ne 1#5 (by decide)]
        sp := by rw [hs2_reg 2#5, hs1_reg_ne 2#5 (by decide)]
        preserved := fun r hr => by
          rw [hs2_reg, hs1_reg_ne _ (lp64dPreserved_ne_12 r hr)]
        zeroed := fun j hj => by omega
        unchanged := fun p _ => by rw [hs2_mem, hs1_mem, hmem_eq] }
    obtain ⟨fSail, fCpu, hwalk, hpc_f, hpres_f, hzero_f, hunch_f⟩ :=
      tailLoop e m a hent hfix himgRead hwin_all hApart hra_even a.n 0 m2 s2
        (Nat.zero_add a.n) hs2_pc hbd2 hag2 hinv2
    refine ⟨fSail, fCpu, ?_, hpc_f, hpres_f, hzero_f, hunch_f⟩
    dsimp only [expectedEvents]
    simp only [hmod, ↓reduceIte]
    rw [← hev0, ← hev1]
    exact GenericSailWalk.step (i := i_andi) rfl hm1 hs1 hag1
      (GenericSailWalk.step (i := i_bnez) rfl hm2 hs2 hag2 hwalk)

private def tailWrites (dst : Nat) : Nat → Nat → List Addr
  | _, 0 => []
  | written, rem + 1 => addr (dst + written) :: tailWrites dst (written + 1) rem

private def wideWrites (dst : Nat) : Nat → Nat → Nat → List Addr
  | written, 0, r => tailWrites dst written r
  | written, q + 1, r =>
      ((List.range 8).map fun j => addr (dst + written) + BitVec.ofNat 64 j) ++
      wideWrites dst (written + 8) q r

private def expectedWrites (dst n : Nat) : List Addr :=
  if dst % 8 = 0 then wideWrites dst 0 (n / 8) (n % 8)
  else tailWrites dst 0 n

private theorem tailWrites_within (dst n : Nat) (hFit : Fits dst n) :
    ∀ rem written, written + rem ≤ n → ∀ p ∈ tailWrites dst written rem, Within dst n p := by
  intro rem
  induction rem with
  | zero => intro _ _ p hp; simp [tailWrites] at hp
  | succ rem ih =>
    intro written hsum p hp
    simp only [tailWrites, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact addr_within_self dst n written hFit (by omega)
    · exact ih (written + 1) (by omega) p hp

private theorem wideWrites_within (dst n : Nat) (hFit : Fits dst n) :
    ∀ q written r, written + (8 * q + r) ≤ n → ∀ p ∈ wideWrites dst written q r, Within dst n p := by
  intro q
  induction q with
  | zero =>
    intro written r hsum p hp
    exact tailWrites_within dst n hFit r written (by omega) p hp
  | succ q ih =>
    intro written r hsum p hp
    simp only [wideWrites, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩ | hp
    · have hf : dst + written + j < 2 ^ 64 := by unfold Fits at hFit; omega
      have hadd := addr_add_nat (dst + written) j hf
      rw [hadd, Nat.add_assoc]
      exact addr_within_self dst n (written + j) hFit (by omega)
    · exact ih (written + 8) r (by omega) p hp

private theorem expectedWrites_within (dst n : Nat) (hFit : Fits dst n) :
    ∀ p ∈ expectedWrites dst n, Within dst n p := by
  unfold expectedWrites
  split
  · exact wideWrites_within dst n hFit (n / 8) 0 (n % 8) (by have := Nat.div_add_mod n 8; omega)
  · exact tailWrites_within dst n hFit n 0 (by omega)

private theorem tailEvents_reads (base sp : Addr) (dst : Nat) :
    ∀ rem written,
      ((tailEvents base sp dst written rem).flatMap Event.accesses).filter
        (fun d => d.write == false) = []
  | 0, _ => rfl
  | rem + 1, written => by
    simp only [tailEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_append, List.filter_cons, List.filter_nil]
    exact tailEvents_reads base sp dst rem (written + 1)

private theorem wideEvents_reads (base sp : Addr) (dst : Nat) :
    ∀ q written r,
      ((wideEvents base sp dst written q r).flatMap Event.accesses).filter
        (fun d => d.write == false) = []
  | 0, written, r => by
    simp only [wideEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append]
    exact tailEvents_reads base sp dst r written
  | q + 1, written, r => by
    simp only [wideEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_append, List.filter_cons, List.filter_nil]
    exact wideEvents_reads base sp dst q (written + 8) r

private theorem tailEvents_writes (base sp : Addr) (dst : Nat) :
    ∀ rem written,
      (((tailEvents base sp dst written rem).flatMap Event.accesses).filter
        (fun d => d.write == true)).flatMap DataAccess.addresses =
      tailWrites dst written rem
  | 0, _ => rfl
  | rem + 1, written => by
    simp only [tailEvents, tailWrites, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_append, List.filter_cons, List.filter_nil,
      beq_self_eq_true, ↓reduceIte, DataAccess.addresses, List.range_succ, List.range_zero,
      List.map_nil, List.map_cons, List.nil_append, BitVec.add_zero]
    exact congrArg (addr (dst + written) :: ·) (tailEvents_writes base sp dst rem (written + 1))

private theorem wideEvents_writes (base sp : Addr) (dst : Nat) :
    ∀ q written r,
      (((wideEvents base sp dst written q r).flatMap Event.accesses).filter
        (fun d => d.write == true)).flatMap DataAccess.addresses =
      wideWrites dst written q r
  | 0, written, r => by
    simp only [wideEvents, wideWrites, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append]
    exact tailEvents_writes base sp dst r written
  | q + 1, written, r => by
    simp only [wideEvents, wideWrites, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.filter_append, List.filter_cons, List.filter_nil,
      beq_self_eq_true, ↓reduceIte, DataAccess.addresses]
    congr 1
    exact wideEvents_writes base sp dst q (written + 8) r

private theorem tailEvents_calls (base sp : Addr) (dst : Nat) (calleeName : Addr → String) :
    ∀ rem written, (tailEvents base sp dst written rem).filterMap (fun ev => ev.target.map calleeName) = []
  | 0, _ => rfl
  | rem + 1, written => by
    simp only [tailEvents, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      Option.map_none, List.nil_append]
    exact tailEvents_calls base sp dst calleeName rem (written + 1)

private theorem wideEvents_calls (base sp : Addr) (dst : Nat) (calleeName : Addr → String) :
    ∀ q written r, (wideEvents base sp dst written q r).filterMap (fun ev => ev.target.map calleeName) = []
  | 0, written, r => by
    simp only [wideEvents, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      Option.map_none, List.nil_append]
    exact tailEvents_calls base sp dst calleeName r written
  | q + 1, written, r => by
    simp only [wideEvents, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      Option.map_none, List.nil_append]
    exact wideEvents_calls base sp dst calleeName q (written + 8) r

private theorem tailEvents_sp (base sp : Addr) (dst : Nat) :
    ∀ rem written, ∀ ev ∈ tailEvents base sp dst written rem, ev.sp = sp
  | 0, _, ev, hev => by
    simp only [tailEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rfl
  | rem + 1, written, ev, hev => by
    simp only [tailEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact tailEvents_sp base sp dst rem (written + 1) ev hev

private theorem wideEvents_sp (base sp : Addr) (dst : Nat) :
    ∀ q written r, ∀ ev ∈ wideEvents base sp dst written q r, ev.sp = sp
  | 0, written, r, ev, hev => by
    simp only [wideEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | hev
    · rfl
    · exact tailEvents_sp base sp dst r written ev hev
  | q + 1, written, r, ev, hev => by
    simp only [wideEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact wideEvents_sp base sp dst q (written + 8) r ev hev

private theorem expectedEvents_sp (base sp : Addr) (dst n : Nat) :
    ∀ ev ∈ expectedEvents base sp dst n, ev.sp = sp := by
  intro ev hev
  unfold expectedEvents at hev
  split at hev
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl) | (rfl | hev)
    · rfl
    · rfl
    · rfl
    · exact wideEvents_sp base sp dst (n / 8) 0 (n % 8) ev hev
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl) | hev
    · rfl
    · rfl
    · exact tailEvents_sp base sp dst n 0 ev hev

private theorem foldl_max_zero {α : Type} (l : List α) (f : α → Nat) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).foldl max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    have ha : f a = 0 := hf a List.mem_cons_self
    rw [ha, show max 0 0 = 0 from rfl]
    exact ih fun x hx => hf x (List.mem_cons_of_mem a hx)

private theorem project_expected (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFit : Fits a.dst a.n)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (fCpu : CPU) :
    let r := project e fCpu (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n)
    r.reads = [] ∧ r.writes = expectedWrites a.dst a.n ∧
      r.calls = [] ∧ r.effects = [] ∧ r.stack = 0 ∧
      r.steps = (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n).length := by
  have hreads : Contract.dataBytes e false (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n) = [] := by
    unfold Contract.dataBytes
    have hf : ((expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n).flatMap Event.accesses).filter
        (fun d => d.write == false) = [] := by
      unfold expectedEvents; split
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append]
        exact wideEvents_reads e.base (e.cpu.reg 2#5) a.dst (a.n / 8) 0 (a.n % 8)
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append]
        exact tailEvents_reads e.base (e.cpu.reg 2#5) a.dst a.n 0
    rw [hf]; rfl
  have hwrites : Contract.dataBytes e true (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n) =
      expectedWrites a.dst a.n := by
    unfold Contract.dataBytes
    have hf : (((expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n).flatMap Event.accesses).filter
        (fun d => d.write == true)).flatMap DataAccess.addresses = expectedWrites a.dst a.n := by
      unfold expectedEvents expectedWrites; split
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append]
        exact wideEvents_writes e.base (e.cpu.reg 2#5) a.dst (a.n / 8) 0 (a.n % 8)
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append]
        exact tailEvents_writes e.base (e.cpu.reg 2#5) a.dst a.n 0
    rw [hf]
    apply List.filter_eq_self.mpr
    intro p hp
    have hwin := expectedWrites_within a.dst a.n hFit p hp
    have hns : ¬Contract.stack e p := fun hs => (hadm.stackApart p hs).2.2 hwin
    have hni : ¬Contract.image e p := fun hi => hadm.dataApart p hwin hi
    simp [hns, hni]
  have hcalls : Contract.calls e (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n) = [] := by
    unfold Contract.calls
    unfold expectedEvents; split
    · simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        Option.map_none, List.nil_append]
      exact wideEvents_calls e.base (e.cpu.reg 2#5) a.dst e.calleeName (a.n / 8) 0 (a.n % 8)
    · simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        Option.map_none, List.nil_append]
      exact tailEvents_calls e.base (e.cpu.reg 2#5) a.dst e.calleeName a.n 0
  have hstack : Contract.stackUse e (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n) = 0 := by
    unfold Contract.stackUse
    apply foldl_max_zero
    intro ev hev
    rw [expectedEvents_sp e.base (e.cpu.reg 2#5) a.dst a.n ev hev]
    simp
  exact ⟨hreads, hwrites, hcalls, rfl, hstack, rfl⟩

private theorem expectedEvents_len_eq (b₁ b₂ sp₁ sp₂ : Addr) (dst n : Nat) :
    (expectedEvents b₁ sp₁ dst n).length = (expectedEvents b₂ sp₂ dst n).length := by
  unfold expectedEvents
  split <;> simp [wideEvents_length, tailEvents_length]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, hwalk, hpc_f, hpres_f, hzero_f, hunch_f⟩ :=
    eval_fn e m a hent hfix hadm
  have hrun : e.execRun e.sail e.cpu fSail fCpu
      (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n) := by
    rw [hfix.2.2.2.2.2.2.2]; exact hwalk
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu (expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n),
      expectedEvents e.base (e.cpu.reg 2#5) a.dst a.n, hrun, rfl⟩, ?_⟩
  rintro ⟨fSail', fCpu'⟩ run ⟨evs, hrun', hproj⟩
  have hrun'' : SailWalk e.canRead e.sail e.cpu fSail' fCpu' evs := by
    rw [← hfix.2.2.2.2.2.2.2]; exact hrun'
  obtain ⟨_, hcpu_eq, hevs_eq⟩ := SailWalk.unique hrun'' hwalk
  subst hproj
  cases hcpu_eq
  rw [hevs_eq]
  obtain ⟨hr_eq, hw_eq, hc_eq, _, hstk_eq, hst_eq⟩ :=
    project_expected e m a hent.2.2 hadm fCpu
  refine ⟨?_, ⟨hpc_f, hpres_f⟩⟩
  exact
    { result := hzero_f
      writes := fun p hp => by rw [hw_eq] at hp; exact Or.inl (expectedWrites_within a.dst a.n hent.2.2 p hp)
      reads := fun p hp => by rw [hr_eq] at hp; simp at hp
      unchanged := fun p hnw _ _ => hunch_f p hnw
      rollback := fun _ _ hf => False.elim hf
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hc_eq] at hc; simp at hc
      stack := by rw [hstk_eq]; exact Nat.zero_le _
      steps := by rw [hst_eq]; exact expectedEvents_length e.base (e.cpu.reg 2#5) a.dst a.n
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩ _hpub _hmem
    ⟨evs₁, hrun₁, hr₁⟩ ⟨evs₂, hrun₂, hr₂⟩
  change Env at e₁ e₂
  have hrun₁' : SailWalk e₁.canRead e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁ := by
    rw [← hfix₁.2.2.2.2.2.2.2]; exact hrun₁
  have hrun₂' : SailWalk e₂.canRead e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂ := by
    rw [← hfix₂.2.2.2.2.2.2.2]; exact hrun₂
  obtain ⟨_, _, hw₁, _⟩ := eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨_, _, hw₂, _⟩ := eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  have hu₁ := SailWalk.unique hrun₁' hw₁
  have hu₂ := SailWalk.unique hrun₂' hw₂
  subst hr₁ hr₂
  rw [hu₁.2.2, hu₂.2.2]
  obtain ⟨hr1, hw1, hc1, he1, _, hs1⟩ := project_expected e₁ m₁ a hent₁.2.2 hadm₁ f₁.cpu
  obtain ⟨hr2, hw2, hc2, he2, _, hs2⟩ := project_expected e₂ m₂ a hent₂.2.2 hadm₂ f₂.cpu
  refine ⟨hr1.trans hr2.symm, hw1.trans hw2.symm, hc1.trans hc2.symm, he1.trans he2.symm, ?_⟩
  rw [hs1, hs2]
  exact expectedEvents_len_eq e₁.base e₂.base (e₁.cpu.reg 2#5) (e₂.cpu.reg 2#5) a.dst a.n

namespace Witness

private def nvBase : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x80020000, 1⟩
private def nvSp : Addr := 0x80010000#64
private def nvRa : Addr := 0x80004000#64

private def nvMem (p : Addr) : BitVec 8 :=
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 36 then
    linkedByte (p.toNat - 0x80001000)
  else 0#8

private def nvRegFn (r : Reg) : Addr :=
  if r = 1#5 then nvRa
  else if r = 2#5 then nvSp
  else if r = 10#5 then addr nvArgs.dst
  else if r = 11#5 then addr nvArgs.n
  else 0#64

private def nvCpu : CPU :=
  { pc := nvBase, regs := nvRegFn, mem := nvMem }

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (0x80001000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80001024) ∨
  (0x80020000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020001)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  0x80020000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020001

private def nvAddrs : List Nat :=
  List.range' 0x80001000 36 ++ List.range' 0x80020000 1

private def nvInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun p => (p, nvMem (BitVec.ofNat 64 p)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvInitMem

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvInitMem
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvInitMem
  have hram : RAMAgrees nvCanRead nvMem nvSail := by
    intro p hp
    have hmem_eq : nvSail.mem = nvInitMem := rfl
    rw [hmem_eq]
    have hnodup : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun a b => (a.1 == b.1) = false) := by decide
    have hmem : p.toNat ∈ nvAddrs := by
      dsimp only [nvCanRead] at hp
      rw [decide_eq_true_eq] at hp
      simp only [nvAddrs, List.mem_append, List.mem_range'_1]
      rcases hp with h | h
      · exact Or.inl ⟨h.1, by omega⟩
      · exact Or.inr ⟨h.1, by omega⟩
    have hpair : (p.toNat, nvMem (BitVec.ofNat 64 p.toNat)) ∈
        nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem, rfl⟩
    have hp_eq : BitVec.ofNat 64 p.toNat = p := by simp
    have hmap : nvInitMem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap, Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hnodup hpair]
    simp [hp_eq]
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := 36
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := Loaded nvBase nvCpu
      imageRead := ∀ p, Within nvBase.toNat 36 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : Loaded nvBase nvCpu := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi36 : i < 36 := by rw [bytes0_size] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      simp [nvBase, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 36 := by omega
    dsimp only [nvCpu, nvMem]; simp [hnat, hc]
  have hent : spec.entry nvMem nvArgs := by
    refine ⟨by unfold nvArgs; decide, by unfold nvArgs; decide, by unfold Fits nvArgs; decide⟩
  have hfix : fixEnv e :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      dsimp only [e, nvCanRead] at hp
      rw [decide_eq_true_eq] at hp
      rcases hp with h | h <;> exact ⟨by omega, by omega⟩, rfl⟩
  refine ⟨e, nvMem, nvArgs, hent, ⟨hfix, ?_⟩⟩
  refine
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p hp => by
        simp only [Within, nvBase] at hp
        have hbn : (0x80001000#64).toNat = 0x80001000 := by decide
        rw [hbn] at hp
        dsimp only [e, nvCanRead]
        rw [decide_eq_true_eq]
        exact Or.inl ⟨hp.1, by omega⟩
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList, Zero.argsList] at hi; omega
      argFit := fun x hx => by simp [argsList, Zero.argsList, nvArgs] at hx; rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      dataApart := fun p hp hc => by
        have hp' : Within nvArgs.dst nvArgs.n p := hp
        unfold Within at hp'; dsimp only [nvArgs] at hp'
        have hc' : Within nvBase.toNat 36 p := hc
        unfold Within at hc'; dsimp only [nvBase] at hc'
        rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hc'
        omega
      stackPerm := fun p hp => by
        simp only [Contract.stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      readPerm := fun _ hp => False.elim hp
      writePerm := fun p hp => by
        have h' : Within nvArgs.dst nvArgs.n p := hp
        unfold Within at h'; dsimp only [nvArgs] at h'
        refine ⟨?_, ?_⟩
        · dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr ⟨h'.1, by omega⟩
        · dsimp only [e, nvCanWrite]
          rw [decide_eq_true_eq]
          exact ⟨h'.1, by omega⟩ }

end Witness

abbrev nonVacuity := Witness.nonVacuity

end Lantern.RISCV64.lantern_zero
end
