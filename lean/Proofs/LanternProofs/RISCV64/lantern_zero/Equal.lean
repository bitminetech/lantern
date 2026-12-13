import LanternReference.Zero
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_zeroImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal equivalence, public-trace non-interference, and
non-vacuity proofs for `lantern_zero` (`common` object, 32 bytes).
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

attribute [local irreducible] count

set_option maxHeartbeats 500000

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  5 * count m a + 5

private theorem bytes0_size : bytes0.size = 32 := by decide

/-- Resolve the four local branch displacements in the built common object. -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 =
        [⟨0x4, ".local+0x12", "R_RISCV_BRANCH"⟩,
         ⟨0x10, ".local+0x4", "R_RISCV_RVC_BRANCH"⟩,
         ⟨0x12, ".local+0x1e", "R_RISCV_RVC_JUMP"⟩,
         ⟨0x1c, ".local+0x12", "R_RISCV_RVC_BRANCH"⟩] then
      if i = 0x5 then 0x67
      else if i = 0x10 then 0xd5
      else if i = 0x11 then 0xbf
      else if i = 0x12 then 0x11
      else if i = 0x13 then 0xc5
      else if i = 0x1c then 0xdd
      else if i = 0x1d then 0xbf
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

private def lHalf (off : Nat) : BitVec 16 :=
  (linkedByte (off + 1)).append (linkedByte off)

private def lWord (off : Nat) : BitVec 32 :=
  (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
    (linkedByte (off + 1))).append (linkedByte off)

private theorem lh_02 : lHalf 0x02 = 0x4621#16 := by decide
private theorem lw_04 : lWord 0x04 = 0x00c56763#32 := by decide
private theorem lw_08 : lWord 0x08 = 0x0005b023#32 := by decide
private theorem lh_0c : lHalf 0x0c = 0x05a1#16 := by decide
private theorem lh_0e : lHalf 0x0e = 0x1561#16 := by decide
private theorem lh_10 : lHalf 0x10 = 0xbfd5#16 := by decide
private theorem lh_12 : lHalf 0x12 = 0xc511#16 := by decide
private theorem lw_14 : lWord 0x14 = 0x00058023#32 := by decide
private theorem lh_18 : lHalf 0x18 = 0x0585#16 := by decide
private theorem lh_1a : lHalf 0x1a = 0x157d#16 := by decide
private theorem lh_1c : lHalf 0x1c = 0xbfdd#16 := by decide
private theorem lh_1e : lHalf 0x1e = 0x8082#16 := by decide

private theorem nrvc_04 : isRVC (lHalf 0x04) = false := by decide
private theorem nrvc_08 : isRVC (lHalf 0x08) = false := by decide
private theorem nrvc_14 : isRVC (lHalf 0x14) = false := by decide

private theorem lh_00 : lHalf 0 = 0x6108#16 := by decide

private abbrev i_ld : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 2#3))
private abbrev i_li8   : instruction := .Make_instruction_C (.C_LI (8#6, .Regidx 12#5))
private abbrev i_bltu  : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 12#5, .Regidx 10#5, .BLTU))
private abbrev i_sd    : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 11#5, 8))
private abbrev i_add8  : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 11#5))
private abbrev i_sub8  : instruction := .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 10#5))
private abbrev i_j_w   : instruction := .Make_instruction_C (.C_J 0x7fa#11)
private abbrev i_beqz  : instruction := .Make_instruction_C (.C_BEQZ (6#8, .Cregidx 2#3))
private abbrev i_sb    : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 11#5, 1))
private abbrev i_add1  : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 11#5))
private abbrev i_sub1  : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 10#5))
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
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 2#3)) =>
      [⟨false, s.reg 10#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 11#5, 8)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 11#5, 1)) =>
      [⟨true, s.reg 11#5, 1⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 2#3)) =>
      cpuPut (cpuAdvance s 2) 10#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_C (.C_LI (8#6, .Regidx 12#5)) =>
      cpuPut (cpuAdvance s 2) 12#5 8#64
  | .Make_instruction_B (.BTYPE (14#13, .Regidx 12#5, .Regidx 10#5, .BLTU)) =>
      { s with pc := if (s.reg 10#5).toNat < (s.reg 12#5).toNat then s.pc + 14#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 11#5, 8)) =>
      { s with pc := (cpuAdvance s 4).pc, mem := store64Mem s.mem (s.reg 11#5) 0#64 }
  | .Make_instruction_C (.C_ADDI (8#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 8#64)
  | .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 0xfffffffffffffff8#64)
  | .Make_instruction_C (.C_J 0x7fa#11) =>
      { s with pc := s.pc + 0xfffffffffffffff4#64 }
  | .Make_instruction_C (.C_BEQZ (6#8, .Cregidx 2#3)) =>
      { s with pc := if s.reg 10#5 = 0#64 then s.pc + 12#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 11#5, 1)) =>
      { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 11#5) 0#8 }
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 11#5)) =>
      cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 1#64)
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 0xffffffffffffffff#64)
  | .Make_instruction_C (.C_J 0x7fb#11) =>
      { s with pc := s.pc + 0xfffffffffffffff6#64 }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_ld (s : CPU) :
    cpuStep s i_ld = cpuPut (cpuAdvance s 2) 10#5 (read64Mem s.mem (s.reg 10#5)) := rfl

private theorem cpuStep_li8 (s : CPU) :
    cpuStep s i_li8 = cpuPut (cpuAdvance s 2) 12#5 8#64 := rfl
private theorem cpuStep_bltu (s : CPU) :
    cpuStep s i_bltu = { s with pc := if (s.reg 10#5).toNat < (s.reg 12#5).toNat then s.pc + 14#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_sd (s : CPU) :
    cpuStep s i_sd = { s with pc := (cpuAdvance s 4).pc, mem := store64Mem s.mem (s.reg 11#5) 0#64 } := rfl
private theorem cpuStep_add8 (s : CPU) :
    cpuStep s i_add8 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 8#64) := rfl
private theorem cpuStep_sub8 (s : CPU) :
    cpuStep s i_sub8 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 0xfffffffffffffff8#64) := rfl
private theorem cpuStep_jw (s : CPU) :
    cpuStep s i_j_w = { s with pc := s.pc + 0xfffffffffffffff4#64 } := rfl
private theorem cpuStep_beqz (s : CPU) :
    cpuStep s i_beqz = { s with pc := if s.reg 10#5 = 0#64 then s.pc + 12#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_sb (s : CPU) :
    cpuStep s i_sb = { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 11#5) 0#8 } := rfl
private theorem cpuStep_add1 (s : CPU) :
    cpuStep s i_add1 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 + 1#64) := rfl
private theorem cpuStep_sub1 (s : CPU) :
    cpuStep s i_sub1 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 0xffffffffffffffff#64) := rfl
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
  { Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv with
    returned := fun e f => Returned e f ∧ SystemRegistersAgree e.sail f.sail }

/-! ## Concrete Instruction Decodes -/

private theorem run_pause_ok (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_encdec_reg_ok (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem dec_ld (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6108#16).run s = .ok i_ld s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_ld
  simp (config := {decide := true}) [run_andM, Functions.xlen, encdec_creg_backwards,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_li8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4621#16).run s = .ok i_li8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00c56763#32).run s = .ok i_bltu s := by
  unfold ext_decode encdec_backwards i_bltu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0005b023#32).run s = .ok i_sd s := by
  unfold ext_decode encdec_backwards i_sd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_add8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x05a1#16).run s = .ok i_add8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_add8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sub8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1561#16).run s = .ok i_sub8 s := by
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
    (ext_decode_compressed 0xc511#16).run s = .ok i_beqz s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_beqz
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sb (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00058023#32).run s = .ok i_sb s := by
  unfold ext_decode encdec_backwards i_sb
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    run_pause_ok, run_zicfilp_off s b.bare,
    run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_add1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0585#16).run s = .ok i_add1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_add1
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sub1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x157d#16).run s = .ok i_sub1 s := by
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

private theorem pc_mod2_at (base : Addr) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 32)
    (off : Nat) (hoff : off < 32) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hnat]; omega

private theorem codeSpan_ok {canRead : Addr → Nat → Bool} {base : Addr}
    (hwin : RAMWindow base 32)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (off k : Nat) (hk : off + k ≤ 32) :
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
    (hmem : ∀ i < 32, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 2 ≤ 32) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  simp only [readValue, lHalf]
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  rw [h1, hmem (off + 1) (by omega), hmem off (by omega)]

private theorem wordAt_readValue {base : Addr} {mem : Lantern.Reference.Memory}
    (hmem : ∀ i < 32, mem (base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off + 4 ≤ 32) :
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
    (hba : base.toNat % 4 = 0) (hwin : RAMWindow base 32) (hoff : off ≤ 30) (heven : off % 2 = 0)
    (hal : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
    off + 4 ≤ 32 := by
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

/-! The retire witnesses below also relate the Sail system registers. The
integer register projection alone does not represent the LP64D floating state. -/

private theorem retire_gpr_expanded_preserves_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst val) ∧ SystemRegistersAgree m m' := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (SailData.RegistersAgree.put (agree.regs.next pc) dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc)

private theorem retire_branch_preserves_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } ∧ SystemRegistersAgree m m' := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexec, ite_true, run_bind, run_pure]
      rw [run_tick_pc _ target (lookup_setNextPC next target)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
    · exact ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target)
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexec, Bool.false_eq_true, ite_false, run_bind, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl
    · exact (SystemRegistersAgree.setNextPC m fall).trans (SystemRegistersAgree.setPC next fall)

private theorem retire_branch_expanded_preserves_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (cond : Bool) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } ∧ SystemRegistersAgree m m' := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, ite_true, run_pure]
      rw [run_tick_pc _ target (lookup_setNextPC next target)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
    · exact ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target)
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, Bool.false_eq_true, ite_false, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl
    · exact (SystemRegistersAgree.setNextPC m fall).trans (SystemRegistersAgree.setPC next fall)

private theorem retire_jump_expanded_preserves_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := target } ∧ SystemRegistersAgree m m' := by
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  let after := writeGpr (setNextPC next target) 0#5 fall
  have hafter : after = setNextPC next target := by simp [after, writeGpr]
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    rw [show writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc = after from hafter.symm]
    rw [run_tick_pc after target (by rw [hafter]; exact lookup_setNextPC next target)]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target))
  · exact hafter ▸ ((agree.regs.next fall).next target).setPC target
  · exact agree.ram.of_mem_eq (by rw [hafter]; rfl)
  · exact ((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target)

private theorem retire_store_byte_preserves_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base src : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨hexec, hboard', hram'⟩ :=
    execute_STORE1_RAM next s base src imm boardNext regsNext ramNext win
  let written := putByte next a.toNat v
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [putByte_regs]; exact lookup_setNextPC m _)]
  · exact hboard'.of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨(regsNext.setPC pc).pc, (regsNext.setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl
  · exact ((SystemRegistersAgree.setNextPC m pc).trans (by
      intro r _
      simp only [written, putByte_regs]
      rfl)).trans (SystemRegistersAgree.setPC written pc)

private theorem retire_store_8_preserves_system {canRead : Addr → Nat → Bool}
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
  · exact ((SystemRegistersAgree.setNextPC m pc).trans (by
      intro r _
      rw [hregs])).trans (SystemRegistersAgree.setPC written pc)

private theorem step_ld {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base)
    (hwinData : RAMWindow (s.reg 10#5) 8)
    (hal : (s.reg 10#5).toNat % 8 = 0)
    (hrd : canReadSpan canRead (s.reg 10#5) 8 = true) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_ld) m1 ∧
      s1 = cpuStep s i_ld ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin := hplaced.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; have := hplaced.2.1; omega
  have hread2 : readValue s.mem s.pc 2 = 0x6108#16 := by
    rw [hpc, ← BitVec.add_zero base, halfAt_readValue hmem 0 (by decide), lh_00]
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 10#5, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i_ld).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i_ld, exp]
    rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ())
      (writeGpr next 10#5 (read64Mem s.mem (s.reg 10#5))) := by
    have hb := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr := hagree.regs.next (cpuAdvance s 2).pc
    have hm := hagree.ram.of_mem_eq (after := next) rfl
    have hz : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    have he := execute_LOAD8_RAM next s 10#5 10#5 0#12 hb hr hm
      (by simpa only [hz, BitVec.add_zero] using hwinData)
      (by simpa only [hz, BitVec.add_zero] using hal)
      (by simpa only [hz, BitVec.add_zero] using hrd)
    simpa only [exp, hz, BitVec.add_zero] using he
  obtain ⟨m1, hret, hb1, ha1, hsys⟩ := retire_gpr_expanded_preserves_system m s hagree hboard 2 i_ld exp
    10#5 (read64Mem s.mem (s.reg 10#5)) hexpand hexec
  have hp2 : s.pc = base + BitVec.ofNat 64 0 := by simpa using hpc
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hp2]; exact hwin.offset (k := 0) (size := 2) (by decide))
    (fun _ => by rw [hp2]; exact hwin.offset (k := 0) (size := 4) (by decide))
    (fun _ => by rw [hp2]; exact codeSpan_ok hwin himgRead 0 2 (by decide))
    (fun _ => by rw [hp2]; exact codeSpan_ok hwin himgRead 0 4 (by decide))
    0x6108#16 hread2 (by decide) i_ld (dec_ld m hboard) hret
  exact ⟨m1, cpuStep s i_ld, hstep, rfl, hb1, ha1, hsys⟩

private theorem step_li8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x02#64) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_li8) m1 ∧
      s1 = cpuStep s i_li8 ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 2 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4621#16 := by
    rw [hpc, halfAt_readValue hmem 2 (by decide), lh_02]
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
  obtain ⟨m1, hret, hboard1, hagree1, hsys⟩ :=
    retire_gpr_expanded_preserves_system m s hagree hboard 2 i_li8 exp 12#5 8#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 2) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 2) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 2 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 2 4 (by decide))
    0x4621#16 hread2 (by decide) i_li8 (dec_li8 m hboard) hret
  exact ⟨m1, cpuStep s i_li8, hstep, rfl, hboard1, hagree1, hsys⟩

private theorem step_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x04#64) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_bltu) m1 ∧
      s1 = cpuStep s i_bltu ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 4 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00c56763#32 := by
    rw [hpc, wordAt_readValue hmem 4 (by decide), lw_04]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_readValue hmem 4 (by decide), nrvc_04]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported i_bltu).run next = .ok (.Retire_Success ())
      (if decide ((s.reg 10#5).toNat < (s.reg 12#5).toNat) then setNextPC next (s.pc + 14#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have he := run_BTYPE_BLTU next s hr1 hb1 10#5 12#5 14#13 (by decide) hpc2
    have h14 : (14#13 : BitVec 13).signExtend 64 = 14#64 := by decide
    rw [h14] at he
    by_cases hlt : (s.reg 10#5).toNat < (s.reg 12#5).toNat
    · simp [hlt, he]
    · simp [hlt, he]
  obtain ⟨m1, hret, hboard1, hagree1, hsys⟩ :=
    retire_branch_preserves_system m s hagree hboard 4 i_bltu (decide ((s.reg 10#5).toNat < (s.reg 12#5).toNat))
      (s.pc + 14#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 4) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 4 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 4 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 6 2 (by decide))
    0x00c56763#32 hread4 hnrvc i_bltu (dec_bltu m hboard) hret
  have hcpu : { s with pc := if decide ((s.reg 10#5).toNat < (s.reg 12#5).toNat) = true
      then s.pc + 14#64 else (cpuAdvance s 4).pc } = cpuStep s i_bltu := by simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, cpuStep s i_bltu, hstep, rfl, hboard1, hagree1, hsys⟩

private theorem step_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x08#64)
    (hwin_d : RAMWindow (s.reg 11#5) 8)
    (hal_d : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_sd) m1 ∧
      s1 = cpuStep s i_sd ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 8 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x0005b023#32 := by
    rw [hpc, wordAt_readValue hmem 8 (by decide), lw_08]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_readValue hmem 8 (by decide), nrvc_08]
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hret := retire_store_8_preserves_system m s hagree hboard 0#5 11#5 0#12
    (by simpa [h0, BitVec.add_zero] using hwin_d)
    (by simpa [h0, BitVec.add_zero] using hal_d)
  rcases hret with ⟨m1, hm1_ret, hboard1, hagree1, hsys⟩
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 8) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 8 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 8 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 10 2 (by decide))
    0x0005b023#32 hread4 hnrvc i_sd (dec_sd m hboard) hm1_ret
  have hzr : s.reg 0#5 = 0#64 := rfl
  have hcpu : { s with
      pc := (cpuAdvance s 4).pc
      mem := fun p =>
        if p = s.reg 11#5 + 7#64 then (0#64 : Addr).extractLsb' 56 8
        else if p = s.reg 11#5 + 6#64 then (0#64 : Addr).extractLsb' 48 8
        else if p = s.reg 11#5 + 5#64 then (0#64 : Addr).extractLsb' 40 8
        else if p = s.reg 11#5 + 4#64 then (0#64 : Addr).extractLsb' 32 8
        else if p = s.reg 11#5 + 3#64 then (0#64 : Addr).extractLsb' 24 8
        else if p = s.reg 11#5 + 2#64 then (0#64 : Addr).extractLsb' 16 8
        else if p = s.reg 11#5 + 1#64 then (0#64 : Addr).extractLsb' 8 8
        else if p = s.reg 11#5 then (0#64 : Addr).extractLsb' 0 8
        else s.mem p } = cpuStep s i_sd := by
    rfl
  have hagree1' : StateAgrees canRead m1 (cpuStep s i_sd) := by
    rw [← hcpu]
    simpa [h0, BitVec.add_zero, hzr, writeMem1] using hagree1
  exact ⟨m1, cpuStep s i_sd, hstep, rfl, hboard1, hagree1', hsys⟩

private theorem step_caddi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hw : BitVec 16)
    (imm6 : BitVec 6) (imm12 : BitVec 12) (rd : BitVec 5) (ins : instruction)
    (hins : ins = .Make_instruction_C (.C_ADDI (imm6, .Regidx rd)))
    (_hrd_nz : rd ≠ 0#5) (himm_eq : imm6.signExtend 12 = imm12)
    (himm64 : imm12.signExtend 64 = imm6.signExtend 64)
    (hoff : off + 4 ≤ 32) (heven : off % 2 = 0)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hlh : lHalf off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok ins m)
    (hstep_eq : cpuStep s ins = cpuPut (cpuAdvance s 2) rd (s.reg rd + imm6.signExtend 64)) :
    ∃ m1 s1, stepScalar.run m = .ok (some ins) m1 ∧
      s1 = cpuStep s ins ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin : RAMWindow base 32 := by simpa [bytes0_size] using hplaced.1
  have hba := hplaced.2.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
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
  obtain ⟨m1, hret, hboard1, hagree1, hsys⟩ :=
    retire_gpr_expanded_preserves_system m s hagree hboard 2 ins exp rd (s.reg rd + imm6.signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead off 4 hoff)
    hw hread2 hrvc ins hdec hret
  rw [← hstep_eq] at hagree1
  exact ⟨m1, cpuStep s ins, hstep, rfl, hboard1, hagree1, hsys⟩

private theorem step_cj {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat) (hw : BitVec 16)
    (imm11 : BitVec 11) (imm21 : BitVec 21) (ins : instruction)
    (hins : ins = .Make_instruction_C (.C_J imm11))
    (himm_eq : (imm11 +++ 0#1).signExtend 21 = imm21)
    (himm64 : imm21.signExtend 64 = (imm11 +++ 0#1).signExtend 64)
    (himm2 : (imm21.signExtend 64).toNat % 2 = 0)
    (hoff : off + 4 ≤ 32) (heven : off % 2 = 0)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hlh : lHalf off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok ins m)
    (hstep_eq : cpuStep s ins = { s with pc := s.pc + (imm11 +++ 0#1).signExtend 64 }) :
    ∃ m1 s1, stepScalar.run m = .ok (some ins) m1 ∧
      s1 = cpuStep s ins ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin : RAMWindow base 32 := by simpa [bytes0_size] using hplaced.1
  have hba := hplaced.2.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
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
  obtain ⟨m1, hret, hboard1, hagree1, hsys⟩ :=
    retire_jump_expanded_preserves_system m s hagree hboard 2 ins exp (s.pc + (imm11 +++ 0#1).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hwin.offset (k := off) (size := 4) hoff)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead off 4 hoff)
    hw hread2 hrvc ins hdec hret
  rw [← hstep_eq] at hagree1
  exact ⟨m1, cpuStep s ins, hstep, rfl, hboard1, hagree1, hsys⟩

private theorem step_beqz {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x12#64) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_beqz) m1 ∧
      s1 = cpuStep s i_beqz ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 18 (by decide) (by decide)
  have hread2 : readValue s.mem s.pc 2 = 0xc511#16 := by
    rw [hpc, halfAt_readValue hmem 18 (by decide), lh_12]
  let exp : instruction := .Make_instruction_B (.BTYPE (12#13, zreg, .Regidx 10#5, .BEQ))
  have hcr : creg2reg_idx (.Cregidx 2#3) = .Regidx 10#5 := rfl
  have hexpand : (executeSupported i_beqz).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    dsimp only [executeSupported, executeScalar, i_beqz, exp]
    simp [hcr, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ())
        (if decide (s.reg 10#5 = 0#64) then setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.pc + 12#64)
         else setNextPC m (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 2).pc) s hr1 hb1 10#5 0#5 12#13 (by decide) hpc2
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have h12 : (12#13 : BitVec 13).signExtend 64 = 12#64 := by decide
    simpa [exp, hz, h0, h12] using he
  obtain ⟨m1, hret, hboard1, hagree1, hsys⟩ :=
    retire_branch_expanded_preserves_system m s hagree hboard 2 i_beqz exp (decide (s.reg 10#5 = 0#64)) (s.pc + 12#64)
      hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 18) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hwin.offset (k := 18) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 18 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 18 4 (by decide))
    0xc511#16 hread2 (by decide) i_beqz (dec_beqz m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 10#5 = 0#64) = true then s.pc + 12#64 else (cpuAdvance s 2).pc } =
      cpuStep s i_beqz := by simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, cpuStep s i_beqz, hstep, rfl, hboard1, hagree1, hsys⟩

private theorem step_sb {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x14#64)
    (hwin_d : RAMWindow (s.reg 11#5) 1) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_sb) m1 ∧
      s1 = cpuStep s i_sb ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 20 (by decide) (by decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00058023#32 := by
    rw [hpc, wordAt_readValue hmem 20 (by decide), lw_14]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_readValue hmem 20 (by decide), nrvc_14]
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hret := retire_store_byte_preserves_system m s hagree hboard 11#5 0#5 0#12
    (by simpa [h0, BitVec.add_zero] using hwin_d)
  rcases hret with ⟨m1, hm1_ret, hboard1, hagree1, hsys⟩
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 20) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 20 4 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 20 2 (by decide))
    (fun _ => by rw [hpc, BitVec.add_assoc]; exact codeSpan_ok hwin himgRead 22 2 (by decide))
    0x00058023#32 hread4 hnrvc i_sb (dec_sb m hboard) hm1_ret
  have hzr : (s.reg 0#5).setWidth 8 = 0#8 := rfl
  have hcpu : (CPU.mk (cpuAdvance s 4).pc s.regs
      (writeMem1 s.mem (s.reg 11#5) 0#8)) = cpuStep s i_sb :=
    rfl
  have hagree1' : StateAgrees canRead m1 (cpuStep s i_sb) := by
    rw [← hcpu]
    simpa [h0, BitVec.add_zero, hzr] using hagree1
  exact ⟨m1, cpuStep s i_sb, hstep, rfl, hboard1, hagree1', hsys⟩

private theorem step_jr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Loaded base s)
    (himgRead : ∀ p, Within base.toNat 32 p → canRead p 1 = true)
    (hpc : s.pc = base + 0x1e#64)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m1 s1, stepScalar.run m = .ok (some i_jr) m1 ∧
      s1 = cpuStep s i_jr ∧ ScalarBoard m1 ∧ StateAgrees canRead m1 s1 ∧ SystemRegistersAgree m m1 := by
  have hwin := hplaced.1; have hba := hplaced.2.1
  have hmem : ∀ i < 32, s.mem (base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [bytes0_size] using hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpc]; exact pc_mod2_at base hba hwin 30 (by decide) (by decide)
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    by_cases hal : is_aligned_vaddr (.Virtaddr s.pc) 4 = true
    · exfalso
      rw [hpc] at hal
      have := aligned4_off_lt_32 hba hwin (by decide) (by decide) hal
      omega
    · exact Bool.eq_false_iff.mpr hal
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, halfAt_readValue hmem 30 (by decide), lh_1e]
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
  obtain ⟨m1, hret, hboard1, hagree1, hsys⟩ :=
    retire_jump_expanded_preserves_system m s hagree hboard 2 i_jr exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hwin.offset (k := 30) (size := 2) (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    (fun _ => by rw [hpc]; exact codeSpan_ok hwin himgRead 30 2 (by decide))
    (fun hal => by rw [hal] at hnot4; contradiction)
    0x8082#16 hread2 (by decide) i_jr (dec_jr m hboard) hret
  rw [← cpuStep_jr] at hagree1
  exact ⟨m1, cpuStep s i_jr, hstep, rfl, hboard1, hagree1, hsys⟩

/-! ## Canonical Event Traces (For `PublicTrace` Non-Interference) -/

private def tailEvents (base sp : Addr) (dst : Nat) : Nat → Nat → List Event
  | _, 0 =>
    [⟨base + 0x12#64, sp, [], none⟩,
     ⟨base + 0x1e#64, sp, [], none⟩]
  | written, rem + 1 =>
    [⟨base + 0x12#64, sp, [], none⟩,
     ⟨base + 0x14#64, sp, [⟨true, addr (dst + written), 1⟩], none⟩,
     ⟨base + 0x18#64, sp, [], none⟩,
     ⟨base + 0x1a#64, sp, [], none⟩,
     ⟨base + 0x1c#64, sp, [], none⟩] ++ tailEvents base sp dst (written + 1) rem

private def wideEvents (base sp : Addr) (dst : Nat) : Nat → Nat → Nat → List Event
  | written, 0, r =>
    [⟨base + 0x04#64, sp, [], none⟩] ++ tailEvents base sp dst written r
  | written, q + 1, r =>
    [⟨base + 0x04#64, sp, [], none⟩,
     ⟨base + 0x08#64, sp, [⟨true, addr (dst + written), 8⟩], none⟩,
     ⟨base + 0x0c#64, sp, [], none⟩,
     ⟨base + 0x0e#64, sp, [], none⟩,
     ⟨base + 0x10#64, sp, [], none⟩] ++ wideEvents base sp dst (written + 8) q r

/-- The retired PCs, raw data accesses and call targets of the leaf execution. -/
def expectedEvents (base sp : Addr) (lengthAddr dst n : Nat) : List Event :=
  ⟨base, sp, [⟨false, addr lengthAddr, 8⟩], none⟩ ::
    ⟨base + 2#64, sp, [], none⟩ :: wideEvents base sp dst 0 (n / 8) (n % 8)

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

private theorem expectedEvents_length (base sp : Addr) (lengthAddr dst n : Nat) :
    (expectedEvents base sp lengthAddr dst n).length ≤ 5 * n + 5 := by
  simp only [expectedEvents, List.length_cons, wideEvents_length]
  have hdiv := Nat.div_add_mod n 8
  omega

/-! ## Loop State & Two-Loop Execution -/

private structure LoopInv (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (written rem : Nat) (s : CPU) : Prop where
  placed : Loaded e.base s
  a0 : s.reg 11#5 = addr (a.dst + written)
  a1 : s.reg 10#5 = BitVec.ofNat 64 rem
  ra : s.reg 1#5 = e.cpu.reg 1#5
  sp : s.reg 2#5 = e.cpu.reg 2#5
  preserved : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  zeroed : ∀ j < written, s.mem (addr (a.dst + j)) = 0#8
  unchanged : ∀ p, ¬Within a.dst (count m a) p → s.mem p = m p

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
    BitVec.ofNat 5 r ≠ 11#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lp64dPreserved_ne_11 (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 10#5 := by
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
    (himgRead : ∀ p, Within e.base.toNat 32 p → e.canRead p 1 = true)
    (hwin_all : ∀ p, Within a.dst (count m a) p → RAMWindow p 1)
    (hApart : ∀ p, Within a.dst (count m a) p → ¬image e p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ rem written ms s, written + rem = (count m a) →
      s.pc = e.base + 0x12#64 → ScalarBoard ms → StateAgrees e.canRead ms s →
      LoopInv e m a written rem s →
      ∃ fSail fCpu,
        SailWalk e.canRead ms s fSail fCpu (tailEvents e.base (e.cpu.reg 2#5) a.dst written rem) ∧
        SystemRegistersAgree ms fSail ∧
        fCpu.pc = e.cpu.reg 1#5 ∧ fCpu.reg 10#5 = 0#64 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ j < (count m a), fCpu.mem (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst (count m a) p → fCpu.mem p = m p) := by
  intro rem
  induction rem with
  | zero =>
    intro written ms s hsum hpc hbd hag hs
    have hwn : written = (count m a) := by omega
    subst hwn
    obtain ⟨m1, s1, hm1, hs1, hbd1, hag1, hsys1⟩ := step_beqz ms s e.base hag hbd hs.placed himgRead hpc
    have hs1_pc : s1.pc = e.base + 0x1e#64 := by
      rw [hs1, cpuStep_beqz, hs.a1]
      simp [hpc, BitVec.add_assoc]
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by rw [hs1, cpuStep_beqz]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1, cpuStep_beqz]
    have hpl1 : Loaded e.base s1 := loaded_of_mem_eq hs.placed hs1_mem
    have hra1 : (s1.reg 1#5).toNat % 2 = 0 := by rw [hs1_reg 1#5, hs.ra]; exact hra_even
    obtain ⟨m2, s2, hm2, hs2, _, hag2, hsys2⟩ := step_jr m1 s1 e.base hag1 hbd1 hpl1 himgRead hs1_pc hra1
    have hs2_pc : s2.pc = e.cpu.reg 1#5 := by rw [hs2, cpuStep_jr, hs1_reg 1#5, hs.ra]
    have hs2_reg : ∀ r, s2.reg r = s.reg r := fun r => by rw [hs2, cpuStep_jr]; exact hs1_reg r
    have hs2_mem : s2.mem = s.mem := by rw [hs2, cpuStep_jr, hs1_mem]
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s i_beqz, none⟩ : Event) =
        ⟨e.base + 0x12#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hpc, hs.sp]; rfl
    have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_jr, none⟩ : Event) =
        ⟨e.base + 0x1e#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs1_pc, hs1_reg 2#5, hs.sp]; rfl
    refine ⟨m2, s2, ?_, hsys1.trans hsys2, hs2_pc, ?_, ?_, ?_, ?_⟩
    · dsimp only [tailEvents]
      rw [← hev0, ← hev1]
      exact GenericSailWalk.step (i := i_beqz) rfl hm1 hs1 hag1
        (GenericSailWalk.last (i := i_jr) rfl hm2 hs2 hag2)
    · rw [hs2_reg]; exact hs.a1
    · intro r hr; rw [hs2_reg]; exact hs.preserved r hr
    · intro j hj; rw [hs2_mem]; exact hs.zeroed j hj
    · intro p hp; rw [hs2_mem]; exact hs.unchanged p hp
  | succ rem ih =>
    intro written ms s hsum hpc hbd hag hs
    have hrem_lt : rem + 1 < 2 ^ 64 := by have := count_lt m a; omega
    have ha1_ne : s.reg 10#5 ≠ 0#64 := by
      rw [hs.a1]
      intro h0
      have htn := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at htn
    obtain ⟨m1, s1, hm1, hs1, hbd1, hag1, hsys1⟩ := step_beqz ms s e.base hag hbd hs.placed himgRead hpc
    have hs1_pc : s1.pc = e.base + 0x14#64 := by
      rw [hs1, cpuStep_beqz]
      simp [ha1_ne, cpuAdvance, hpc, BitVec.add_assoc]
    have hs1_reg : ∀ r, s1.reg r = s.reg r := fun r => by rw [hs1, cpuStep_beqz]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1, cpuStep_beqz]
    have hpl1 : Loaded e.base s1 := loaded_of_mem_eq hs.placed hs1_mem
    have hwin_w : Within a.dst (count m a) (addr (a.dst + written)) :=
      addr_within_self a.dst (count m a) written hent.dstFits (by omega)
    have hwin1 : RAMWindow (s1.reg 11#5) 1 := by
      rw [hs1_reg 11#5, hs.a0]; exact hwin_all _ hwin_w
    obtain ⟨m2, s2, hm2, hs2, hbd2, hag2, hsys2⟩ := step_sb m1 s1 e.base hag1 hbd1 hpl1 himgRead hs1_pc hwin1
    have hs2_pc : s2.pc = e.base + 0x18#64 := by
      rw [hs2, cpuStep_sb]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
    have hs2_reg : ∀ r, s2.reg r = s.reg r := fun r => by
      rw [hs2, cpuStep_sb]; exact hs1_reg r
    have hs2_mem : s2.mem = writeMem1 s.mem (addr (a.dst + written)) 0#8 := by
      rw [hs2, cpuStep_sb, hs1_reg 11#5, hs.a0, hs1_mem]
    have hpl2 : Loaded e.base s2 := by
      refine ⟨hs.placed.1, hs.placed.2.1, fun i hi => ?_⟩
      rw [hs2_mem]; unfold writeMem1
      have hne : e.base + BitVec.ofNat 64 i ≠ addr (a.dst + written) := by
        intro heq
        apply hApart _ hwin_w
        rw [← heq]
        have hi36 : i < 32 := by rw [bytes0_size] at hi; exact hi
        unfold Contract.image Within
        rw [hfix.1, bytes0_size]
        have hno := hs.placed.1.noWrap
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
      simp [hne, hs.placed.2.2 i hi]
    have hstep_add1 : cpuStep s2 i_add1 = cpuPut (cpuAdvance s2 2) 11#5 (s2.reg 11#5 + 1#64) :=
      cpuStep_add1 s2
    obtain ⟨m3, s3, hm3, hs3, hbd3, hag3, hsys3⟩ :=
      step_caddi m2 s2 e.base 24 0x0585#16 1#6 1#12 11#5 i_add1
        rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        hag2 hbd2 hpl2 himgRead hs2_pc lh_18 (by decide) (dec_add1 m2 hbd2) hstep_add1
    have hs3_pc : s3.pc = e.base + 0x1a#64 := by
      rw [hs3, cpuStep_add1, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
    have hs3_a0 : s3.reg 11#5 = addr (a.dst + (written + 1)) := by
      rw [hs3, cpuStep_add1, cpuPut_reg_eq _ _ _ (by decide), hs2_reg 11#5, hs.a0]
      simp only [addr, Lantern.Reference.addr]
      simpa [Nat.add_assoc] using (BitVec.ofNat_add (n := 64) (a.dst + written) 1).symm
    have hs3_reg_ne : ∀ r, r ≠ 11#5 → s3.reg r = s.reg r := fun r hr => by
      rw [hs3, cpuStep_add1, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]; exact hs2_reg r
    have hs3_mem : s3.mem = s2.mem := by rw [hs3, cpuStep_add1]; rfl
    have hpl3 : Loaded e.base s3 := loaded_of_mem_eq hpl2 hs3_mem
    have himm_sub1 : (0x3f#6 : BitVec 6).signExtend 12 = 0xfff#12 := by decide
    have himm_sub1_64 : (0xfff#12 : BitVec 12).signExtend 64 = (0x3f#6 : BitVec 6).signExtend 64 := by decide
    have hstep_sub1 : cpuStep s3 i_sub1 =
        cpuPut (cpuAdvance s3 2) 10#5 (s3.reg 10#5 + (0x3f#6 : BitVec 6).signExtend 64) := by
      rw [cpuStep_sub1]; rfl
    obtain ⟨m4, s4, hm4, hs4, hbd4, hag4, hsys4⟩ :=
      step_caddi m3 s3 e.base 26 0x157d#16 0x3f#6 0xfff#12 10#5 i_sub1
        rfl (by decide) himm_sub1 himm_sub1_64 (by decide) (by decide)
        hag3 hbd3 hpl3 himgRead hs3_pc lh_1a (by decide) (dec_sub1 m3 hbd3) hstep_sub1
    have hs4_pc : s4.pc = e.base + 0x1c#64 := by
      rw [hs4, cpuStep_sub1, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
    have hs4_a1 : s4.reg 10#5 = BitVec.ofNat 64 rem := by
      rw [hs4, cpuStep_sub1, cpuPut_reg_eq _ _ _ (by decide),
        hs3_reg_ne 10#5 (by decide), hs.a1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      have h1 : (BitVec.ofNat 64 (rem + 1)).toNat = rem + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (0xffffffffffffffff#64 : Addr).toNat = 2 ^ 64 - 1 := by decide
      have h3 : (BitVec.ofNat 64 rem).toNat = rem := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, h3, show rem + 1 + (2 ^ 64 - 1) = 2 ^ 64 + rem by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hs4_reg_ne : ∀ r, r ≠ 10#5 → s4.reg r = s3.reg r := fun r hr => by
      rw [hs4, cpuStep_sub1, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
    have hs4_mem : s4.mem = s3.mem := by rw [hs4, cpuStep_sub1]; rfl
    have hpl4 : Loaded e.base s4 := loaded_of_mem_eq hpl3 hs4_mem
    have hstep_jb : cpuStep s4 i_j_b = { s4 with pc := s4.pc + (0x7fb#11 +++ 0#1).signExtend 64 } := by
      rw [cpuStep_jb]; rfl
    obtain ⟨m5, s5, hm5, hs5, hbd5, hag5, hsys5⟩ :=
      step_cj m4 s4 e.base 28 0xbfdd#16 0x7fb#11 (-10#21) i_j_b
        rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        hag4 hbd4 hpl4 himgRead hs4_pc lh_1c (by decide) (dec_jb m4 hbd4) hstep_jb
    have hs5_pc : s5.pc = e.base + 0x12#64 := by
      rw [hs5, cpuStep_jb]; simp [hs4_pc, BitVec.add_assoc]
    have hs5_reg : ∀ r, s5.reg r = s4.reg r := fun r => by rw [hs5, cpuStep_jb]; simp [CPU.reg]
    have hs5_mem : s5.mem = s2.mem := by rw [hs5, cpuStep_jb, hs4_mem, hs3_mem]
    have hinv5 : LoopInv e m a (written + 1) rem s5 := by
      refine
        { placed := loaded_of_mem_eq hpl4 (by rw [hs5, cpuStep_jb])
          a0 := by rw [hs5_reg, hs4_reg_ne 11#5 (by decide), hs3_a0]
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
                have hf1 : a.dst + j < 2 ^ 64 := by have := hent.dstFits; unfold Fits at this; omega
                have hf2 : a.dst + written < 2 ^ 64 := by have := hent.dstFits; unfold Fits at this; omega
                simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hf1, Nat.mod_eq_of_lt hf2] at htn
                omega
              simp [hne, hs.zeroed j (by omega)]
          unchanged := fun p hp => by
            rw [hs5_mem, hs2_mem]; unfold writeMem1
            have hne : p ≠ addr (a.dst + written) := fun heq => hp (by rw [heq]; exact hwin_w)
            simp [hne, hs.unchanged p hp] }
    obtain ⟨fSail, fCpu, hwalk, hsystem, hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩ :=
      ih (written + 1) m5 s5 (by omega) hs5_pc hbd5 hag5 hinv5
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s i_beqz, none⟩ : Event) =
        ⟨e.base + 0x12#64, e.cpu.reg 2#5, [], none⟩ := by rw [hpc, hs.sp]; rfl
    have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_sb, none⟩ : Event) =
        ⟨e.base + 0x14#64, e.cpu.reg 2#5, [⟨true, addr (a.dst + written), 1⟩], none⟩ := by
      rw [hs1_pc, hs1_reg 2#5, hs.sp]
      simp [dataAccessesAt, i_sb, hs1_reg 11#5, hs.a0]
    have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_add1, none⟩ : Event) =
        ⟨e.base + 0x18#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs2_pc, hs2_reg 2#5, hs.sp]; rfl
    have hev3 : (⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_sub1, none⟩ : Event) =
        ⟨e.base + 0x1a#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs3_pc, hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    have hev4 : (⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_j_b, none⟩ : Event) =
        ⟨e.base + 0x1c#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs4_pc, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    refine ⟨fSail, fCpu, ?_, hsys1.trans (hsys2.trans (hsys3.trans (hsys4.trans (hsys5.trans hsystem)))),
      hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩
    dsimp only [tailEvents]
    rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4]
    exact GenericSailWalk.step (i := i_beqz) rfl hm1 hs1 hag1
      (GenericSailWalk.step (i := i_sb) rfl hm2 hs2 hag2
        (GenericSailWalk.step (i := i_add1) rfl hm3 hs3 hag3
          (GenericSailWalk.step (i := i_sub1) rfl hm4 hs4 hag4
            (GenericSailWalk.step (i := i_j_b) rfl hm5 hs5 hag5 hwalk))))

private theorem wideLoop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (himgRead : ∀ p, Within e.base.toNat 32 p → e.canRead p 1 = true)
    (hwin_all : ∀ p, Within a.dst (count m a) p → RAMWindow p 1)
    (hApart : ∀ p, Within a.dst (count m a) p → ¬image e p)
    (hra_even : (e.cpu.reg 1#5).toNat % 2 = 0) :
    ∀ q written r ms s, r < 8 → written + (8 * q + r) = (count m a) →
      a.dst % 8 = 0 → written % 8 = 0 →
      s.pc = e.base + 0x04#64 → s.reg 12#5 = 8#64 →
      ScalarBoard ms → StateAgrees e.canRead ms s →
      LoopInv e m a written (8 * q + r) s →
      ∃ fSail fCpu,
        SailWalk e.canRead ms s fSail fCpu (wideEvents e.base (e.cpu.reg 2#5) a.dst written q r) ∧
        SystemRegistersAgree ms fSail ∧
        fCpu.pc = e.cpu.reg 1#5 ∧ fCpu.reg 10#5 = 0#64 ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
        (∀ j < (count m a), fCpu.mem (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst (count m a) p → fCpu.mem p = m p) := by
  intro q
  induction q with
  | zero =>
    intro written r ms s hr hsum _hdmod _hwmod hpc ha2 hbd hag hs
    have hrem : 8 * 0 + r = r := by omega
    rw [hrem] at hsum hs
    have hlt : (s.reg 10#5).toNat < (s.reg 12#5).toNat := by
      rw [hs.a1, ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
      simpa using hr
    obtain ⟨m1, s1, hm1, hs1, hbd1, hag1, hsys1⟩ := step_bltu ms s e.base hag hbd hs.placed himgRead hpc
    have hs1_pc : s1.pc = e.base + 0x12#64 := by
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
    obtain ⟨fSail, fCpu, hwalk, hsystem, hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩ :=
      tailLoop e m a hent hfix himgRead hwin_all hApart hra_even r written m1 s1
        hsum hs1_pc hbd1 hag1 hinv1
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s i_bltu, none⟩ : Event) =
        ⟨e.base + 0x04#64, e.cpu.reg 2#5, [], none⟩ := by rw [hpc, hs.sp]; rfl
    refine ⟨fSail, fCpu, ?_, hsys1.trans hsystem, hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩
    dsimp only [wideEvents]
    rw [← hev0]
    exact GenericSailWalk.step (i := i_bltu) rfl hm1 hs1 hag1 hwalk
  | succ q ih =>
    intro written r ms s hr hsum hdmod hwmod hpc ha2 hbd hag hs
    have hrem_lt : 8 * (q + 1) + r < 2 ^ 64 := by have := count_lt m a; omega
    have hge : ¬((s.reg 10#5).toNat < (s.reg 12#5).toNat) := by
      rw [hs.a1, ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
      show ¬(8 * (q + 1) + r < 8)
      omega
    obtain ⟨m1, s1, hm1, hs1, hbd1, hag1, hsys1⟩ := step_bltu ms s e.base hag hbd hs.placed himgRead hpc
    have hs1_pc : s1.pc = e.base + 0x08#64 := by
      rw [hs1, cpuStep_bltu]
      simp [hge, cpuAdvance, hpc, BitVec.add_assoc]
    have hs1_reg : ∀ x, s1.reg x = s.reg x := fun x => by rw [hs1, cpuStep_bltu]; rfl
    have hs1_mem : s1.mem = s.mem := by rw [hs1, cpuStep_bltu]
    have hpl1 : Loaded e.base s1 := loaded_of_mem_eq hs.placed hs1_mem
    have hwin8 : RAMWindow (s1.reg 11#5) 8 := by
      rw [hs1_reg 11#5, hs.a0]
      exact ramWindow_of_sub hwin_all hent.dstFits (by omega : 0 < 8) (by omega : written + 8 ≤ (count m a))
    have hal8 : (s1.reg 11#5).toNat % 8 = 0 := by
      rw [hs1_reg 11#5, hs.a0]
      have hf : a.dst + written < 2 ^ 64 := by have := hent.dstFits; unfold Fits at this; omega
      simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
      omega
    obtain ⟨m2, s2, hm2, hs2, hbd2, hag2, hsys2⟩ := step_sd m1 s1 e.base hag1 hbd1 hpl1 himgRead hs1_pc hwin8 hal8
    have hs2_pc : s2.pc = e.base + 0x0c#64 := by
      rw [hs2, cpuStep_sd]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
    have hs2_reg : ∀ x, s2.reg x = s.reg x := fun x => by rw [hs2, cpuStep_sd]; exact hs1_reg x
    have hs2_mem : s2.mem = store64Mem s.mem (addr (a.dst + written)) 0#64 := by
      rw [hs2, cpuStep_sd, hs1_reg 11#5, hs.a0, hs1_mem]
    have hfit8 : Fits (a.dst + written) 8 := by
      have := hent.dstFits; unfold Fits at this ⊢; omega
    have hpl2 : Loaded e.base s2 := by
      refine ⟨hs.placed.1, hs.placed.2.1, fun i hi => ?_⟩
      rw [hs2_mem]
      have hnot_in : ¬Within (a.dst + written) 8 (e.base + BitVec.ofNat 64 i) := by
        intro hw8
        have hw_all : Within a.dst (count m a) (e.base + BitVec.ofNat 64 i) := by
          unfold Within at hw8 ⊢; omega
        apply hApart _ hw_all
        have hi36 : i < 32 := by rw [bytes0_size] at hi; exact hi
        unfold Contract.image Within
        rw [hfix.1, bytes0_size]
        have hno := hs.placed.1.noWrap
        have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [hnat]; omega
      rw [store64Mem_outside s.mem (a.dst + written) 0#64 hfit8 _ hnot_in]
      exact hs.placed.2.2 i hi
    have hstep_add8 : cpuStep s2 i_add8 = cpuPut (cpuAdvance s2 2) 11#5 (s2.reg 11#5 + 8#64) :=
      cpuStep_add8 s2
    obtain ⟨m3, s3, hm3, hs3, hbd3, hag3, hsys3⟩ :=
      step_caddi m2 s2 e.base 12 0x05a1#16 8#6 8#12 11#5 i_add8
        rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        hag2 hbd2 hpl2 himgRead hs2_pc lh_0c (by decide) (dec_add8 m2 hbd2) hstep_add8
    have hs3_pc : s3.pc = e.base + 0x0e#64 := by
      rw [hs3, cpuStep_add8, cpuPut_pc]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
    have hs3_a0 : s3.reg 11#5 = addr (a.dst + (written + 8)) := by
      rw [hs3, cpuStep_add8, cpuPut_reg_eq _ _ _ (by decide), hs2_reg 11#5, hs.a0]
      simp only [addr, Lantern.Reference.addr]
      simpa [Nat.add_assoc] using (BitVec.ofNat_add (n := 64) (a.dst + written) 8).symm
    have hs3_reg_ne : ∀ x, x ≠ 11#5 → s3.reg x = s.reg x := fun x hx => by
      rw [hs3, cpuStep_add8, cpuPut_reg_ne _ _ _ _ hx, cpuAdvance_reg]; exact hs2_reg x
    have hs3_mem : s3.mem = s2.mem := by rw [hs3, cpuStep_add8]; rfl
    have hpl3 : Loaded e.base s3 := loaded_of_mem_eq hpl2 hs3_mem
    have himm_sub8 : (0x38#6 : BitVec 6).signExtend 12 = 0xff8#12 := by decide
    have himm_sub8_64 : (0xff8#12 : BitVec 12).signExtend 64 = (0x38#6 : BitVec 6).signExtend 64 := by decide
    have hstep_sub8 : cpuStep s3 i_sub8 =
        cpuPut (cpuAdvance s3 2) 10#5 (s3.reg 10#5 + (0x38#6 : BitVec 6).signExtend 64) := by
      rw [cpuStep_sub8]; rfl
    obtain ⟨m4, s4, hm4, hs4, hbd4, hag4, hsys4⟩ :=
      step_caddi m3 s3 e.base 14 0x1561#16 0x38#6 0xff8#12 10#5 i_sub8
        rfl (by decide) himm_sub8 himm_sub8_64 (by decide) (by decide)
        hag3 hbd3 hpl3 himgRead hs3_pc lh_0e (by decide) (dec_sub8 m3 hbd3) hstep_sub8
    have hs4_pc : s4.pc = e.base + 0x10#64 := by
      rw [hs4, cpuStep_sub8, cpuPut_pc]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
    have hs4_a1 : s4.reg 10#5 = BitVec.ofNat 64 (8 * q + r) := by
      rw [hs4, cpuStep_sub8, cpuPut_reg_eq _ _ _ (by decide),
        hs3_reg_ne 10#5 (by decide), hs.a1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      have h1 : (BitVec.ofNat 64 (8 * (q + 1) + r)).toNat = 8 * (q + 1) + r := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (0xfffffffffffffff8#64 : Addr).toNat = 2 ^ 64 - 8 := by decide
      have h3 : (BitVec.ofNat 64 (8 * q + r)).toNat = 8 * q + r := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, h3, show 8 * (q + 1) + r + (2 ^ 64 - 8) = 2 ^ 64 + (8 * q + r) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hs4_reg_ne : ∀ x, x ≠ 10#5 → s4.reg x = s3.reg x := fun x hx => by
      rw [hs4, cpuStep_sub8, cpuPut_reg_ne _ _ _ _ hx, cpuAdvance_reg]
    have hs4_mem : s4.mem = s3.mem := by rw [hs4, cpuStep_sub8]; rfl
    have hpl4 : Loaded e.base s4 := loaded_of_mem_eq hpl3 hs4_mem
    have hstep_jw : cpuStep s4 i_j_w = { s4 with pc := s4.pc + (0x7fa#11 +++ 0#1).signExtend 64 } := by
      rw [cpuStep_jw]; rfl
    obtain ⟨m5, s5, hm5, hs5, hbd5, hag5, hsys5⟩ :=
      step_cj m4 s4 e.base 16 0xbfd5#16 0x7fa#11 (-12#21) i_j_w
        rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        hag4 hbd4 hpl4 himgRead hs4_pc lh_10 (by decide) (dec_jw m4 hbd4) hstep_jw
    have hs5_pc : s5.pc = e.base + 0x04#64 := by
      rw [hs5, cpuStep_jw]; simp [hs4_pc, BitVec.add_assoc]
    have hs5_reg : ∀ x, s5.reg x = s4.reg x := fun x => by rw [hs5, cpuStep_jw]; simp [CPU.reg]
    have hs5_a2 : s5.reg 12#5 = 8#64 := by
      rw [hs5_reg, hs4_reg_ne 12#5 (by decide), hs3_reg_ne 12#5 (by decide), ha2]
    have hs5_mem : s5.mem = s2.mem := by rw [hs5, cpuStep_jw, hs4_mem, hs3_mem]
    have hinv5 : LoopInv e m a (written + 8) (8 * q + r) s5 := by
      refine
        { placed := loaded_of_mem_eq hpl4 (by rw [hs5, cpuStep_jw])
          a0 := by rw [hs5_reg, hs4_reg_ne 11#5 (by decide), hs3_a0]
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
                have hf : a.dst + j < 2 ^ 64 := by have := hent.dstFits; unfold Fits at this; omega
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
    obtain ⟨fSail, fCpu, hwalk, hsystem, hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩ :=
      ih (written + 8) r m5 s5 hr (by omega) hdmod (by omega) hs5_pc hs5_a2 hbd5 hag5 hinv5
    have hev0 : (⟨s.pc, s.reg 2#5, dataAccessesAt s i_bltu, none⟩ : Event) =
        ⟨e.base + 0x04#64, e.cpu.reg 2#5, [], none⟩ := by rw [hpc, hs.sp]; rfl
    have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_sd, none⟩ : Event) =
        ⟨e.base + 0x08#64, e.cpu.reg 2#5, [⟨true, addr (a.dst + written), 8⟩], none⟩ := by
      rw [hs1_pc, hs1_reg 2#5, hs.sp]
      simp [dataAccessesAt, i_sd, hs1_reg 11#5, hs.a0]
    have hev2 : (⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_add8, none⟩ : Event) =
        ⟨e.base + 0x0c#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs2_pc, hs2_reg 2#5, hs.sp]; rfl
    have hev3 : (⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_sub8, none⟩ : Event) =
        ⟨e.base + 0x0e#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs3_pc, hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    have hev4 : (⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_j_w, none⟩ : Event) =
        ⟨e.base + 0x10#64, e.cpu.reg 2#5, [], none⟩ := by
      rw [hs4_pc, hs4_reg_ne 2#5 (by decide), hs3_reg_ne 2#5 (by decide), hs.sp]; rfl
    refine ⟨fSail, fCpu, ?_, hsys1.trans (hsys2.trans (hsys3.trans (hsys4.trans (hsys5.trans hsystem)))), hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩
    dsimp only [wideEvents]
    rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4]
    exact GenericSailWalk.step (i := i_bltu) rfl hm1 hs1 hag1
      (GenericSailWalk.step (i := i_sd) rfl hm2 hs2 hag2
        (GenericSailWalk.step (i := i_add8) rfl hm3 hs3 hag3
          (GenericSailWalk.step (i := i_sub8) rfl hm4 hs4 hag4
            (GenericSailWalk.step (i := i_j_w) rfl hm5 hs5 hag5 hwalk))))

/-! ## Full Function Execution & Equivalence (`Equal`, `PublicTrace`, `NonVacuity`) -/

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

/-- Execute the actual leaf through its return with the recorded events. -/
theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu,
      SailWalk e.canRead e.sail e.cpu fSail fCpu (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a)) ∧
      SystemRegistersAgree e.sail fSail ∧
      fCpu.pc = e.cpu.reg 1#5 ∧ fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ j < (count m a), fCpu.mem (addr (a.dst + j)) = 0#8) ∧
      (∀ p, ¬Within a.dst (count m a) p → fCpu.mem p = m p) := by
  have hboard : ScalarBoard e.sail := by
    have hb := hadm.board; rw [hfix.2.2.2.1] at hb; exact hb
  have hagree : StateAgrees e.canRead e.sail e.cpu := by
    have hv := hadm.view; rw [hfix.2.2.1] at hv; exact hv
  have hplaced : Loaded e.base e.cpu := by
    have hp := hadm.placed; rw [hfix.2.2.2.2.1] at hp; exact hp
  have himgRead : ∀ p, Within e.base.toNat 32 p → e.canRead p 1 = true := by
    have hir := hadm.imageRead
    rw [hfix.2.2.2.2.2.1, bytes0_size] at hir
    exact hir
  have hpc0 : e.cpu.pc = e.base := by
    have hpc := hadm.pc
    rw [hfix.2.1] at hpc
    simpa using hpc
  have harg0 : e.cpu.reg 10#5 = addr a.length := by
    simpa [argsList, Zero.argsList] using hadm.argRegs 0 (by simp [argsList, Zero.argsList])
  have harg1 : e.cpu.reg 11#5 = addr a.dst := by
    simpa [argsList, Zero.argsList] using hadm.argRegs 1 (by simp [argsList, Zero.argsList])
  have hmem_eq : e.cpu.mem = m := funext hadm.memory
  have hwin_all : ∀ p, Within a.dst (count m a) p → RAMWindow p 1 := fun p hp =>
    hfix.2.2.2.2.2.2.1 p (hadm.writePerm p hp).1
  have hApart : ∀ p, Within a.dst (count m a) p → ¬Contract.image e p := fun p hp himg =>
    hadm.dataApart p hp (by simpa [Contract.image] using himg)
  have hra_even : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
  have hfit := hent.lengthFits
  have halt : a.length < 2 ^ 64 := by unfold Fits at hfit; omega
  have hmod : (addr a.length).toNat = a.length := by
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt halt]
  have hr : ∀ i < 8, e.canRead (addr a.length + BitVec.ofNat 64 i) 1 = true := by
    intro i hi
    apply hadm.readPerm
    change Within a.length 8 _
    unfold Within
    rw [BitVec.toNat_add, hmod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.length + i < 2 ^ 64)]
    omega
  have hdata : RAMWindow (addr a.length) 8 := by
    have h0 := hfix.2.2.2.2.2.2.1 _ (hr 0 (by omega))
    have h7 := hfix.2.2.2.2.2.2.1 _ (hr 7 (by omega))
    change RAMWindow (addr a.length + 0#64) 1 at h0
    rw [BitVec.add_zero] at h0
    change RAMWindow (addr a.length + 7#64) 1 at h7
    have h7eq : (addr a.length + 7#64).toNat = a.length + 7 := by
      rw [BitVec.toNat_add, hmod]; simp [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : a.length + 7 < 2 ^ 64)]
    refine ⟨h0.1, ?_⟩
    have hlo := h7.2
    rw [h7eq] at hlo
    rw [hmod]; omega
  have hal : (addr a.length).toNat % 8 = 0 := by rw [hmod]; exact hent.lengthAligned
  have hspan : canReadSpan e.canRead (addr a.length) 8 = true := canReadSpan_of 8 hr
  obtain ⟨m1, s1, hm1, hs1, hbd1, hag1, hsys1⟩ :=
    step_ld e.sail e.cpu e.base hagree hboard hplaced himgRead hpc0
      (harg0 ▸ hdata) (harg0 ▸ hal) (harg0 ▸ hspan)
  have hs1_pc : s1.pc = e.base + 0x02#64 := by
    rw [hs1, cpuStep_ld, cpuPut_pc]; simp [cpuAdvance, hpc0]
  have hs1_len : s1.reg 10#5 = addr (count m a) := by
    rw [hs1, cpuStep_ld, cpuPut_reg_eq _ _ _ (by decide), harg0, hmem_eq]
    unfold count
    exact read64Mem_eq_ofNat_u64At m a.length hfit
  have hs1_reg : ∀ r, r ≠ 10#5 → s1.reg r = e.cpu.reg r := fun r hr => by
    rw [hs1, cpuStep_ld, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1, cpuStep_ld]; rfl
  have hpl1 := loaded_of_mem_eq hplaced hs1_mem
  obtain ⟨m2, s2, hm2, hs2, hbd2, hag2, hsys2⟩ :=
    step_li8 m1 s1 e.base hag1 hbd1 hpl1 himgRead hs1_pc
  have hs2_pc : s2.pc = e.base + 0x04#64 := by
    rw [hs2, cpuStep_li8, cpuPut_pc]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_a2 : s2.reg 12#5 = 8#64 := by
    rw [hs2, cpuStep_li8, cpuPut_reg_eq _ _ _ (by decide)]
  have hs2_reg : ∀ r, r ≠ 12#5 → s2.reg r = s1.reg r := fun r hr => by
    rw [hs2, cpuStep_li8, cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2, cpuStep_li8]; exact hs1_mem
  have hdiv := Nat.div_add_mod (count m a) 8
  have hinv2 : LoopInv e m a 0 (8 * (count m a / 8) + count m a % 8) s2 :=
    { placed := loaded_of_mem_eq hplaced hs2_mem
      a0 := by rw [hs2_reg 11#5 (by decide), hs1_reg 11#5 (by decide), harg1, Nat.add_zero]
      a1 := by rw [hs2_reg 10#5 (by decide), hs1_len, hdiv]
      ra := (hs2_reg 1#5 (by decide)).trans (hs1_reg 1#5 (by decide))
      sp := (hs2_reg 2#5 (by decide)).trans (hs1_reg 2#5 (by decide))
      preserved := fun r hr => (hs2_reg _ (lp64dPreserved_ne_12 r hr)).trans
        (hs1_reg _ (lp64dPreserved_ne_11 r hr))
      zeroed := fun j hj => by omega
      unchanged := fun p _ => by rw [hs2_mem, hmem_eq] }
  obtain ⟨fSail, fCpu, hwalk, hsystem, hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩ :=
    wideLoop e m a hent hfix himgRead hwin_all hApart hra_even
      (count m a / 8) 0 (count m a % 8) m2 s2 (Nat.mod_lt _ (by omega))
      (by omega) hent.dstAligned rfl hs2_pc hs2_a2 hbd2 hag2 hinv2
  have hev0 : (⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_ld, none⟩ : Event) =
      ⟨e.base, e.cpu.reg 2#5, [⟨false, addr a.length, 8⟩], none⟩ := by
    rw [hpc0]; simp [dataAccessesAt, i_ld, harg0]
  have hev1 : (⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_li8, none⟩ : Event) =
      ⟨e.base + 2#64, e.cpu.reg 2#5, [], none⟩ := by
    rw [hs1_pc, hs1_reg 2#5 (by decide)]; rfl
  refine ⟨fSail, fCpu, ?_, hsys1.trans (hsys2.trans hsystem), hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩
  dsimp only [expectedEvents]
  rw [← hev0, ← hev1]
  exact GenericSailWalk.step (i := i_ld) rfl hm1 hs1 hag1
    (GenericSailWalk.step (i := i_li8) rfl hm2 hs2 hag2 hwalk)

private def tailWrites (dst : Nat) : Nat → Nat → List Addr
  | _, 0 => []
  | written, rem + 1 => addr (dst + written) :: tailWrites dst (written + 1) rem

private def wideWrites (dst : Nat) : Nat → Nat → Nat → List Addr
  | written, 0, r => tailWrites dst written r
  | written, q + 1, r =>
      ((List.range 8).map fun j => addr (dst + written) + BitVec.ofNat 64 j) ++
      wideWrites dst (written + 8) q r

private def expectedWrites (dst n : Nat) : List Addr :=
  wideWrites dst 0 (n / 8) (n % 8)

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
  exact wideWrites_within dst n hFit (n / 8) 0 (n % 8) (by have := Nat.div_add_mod n 8; omega)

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

private theorem expectedEvents_sp (base sp : Addr) (lengthAddr dst n : Nat) :
    ∀ ev ∈ expectedEvents base sp lengthAddr dst n, ev.sp = sp := by
  intro ev hev
  simp only [expectedEvents, List.mem_cons] at hev
  rcases hev with rfl | rfl | hev
  · rfl
  · rfl
  · exact wideEvents_sp base sp dst (n / 8) 0 (n % 8) ev hev

/-- Raw caller-visible events, including the staged length read. -/
theorem expectedEvents_shape (base sp : Addr) (lengthAddr dst n : Nat)
    (hFit : Fits dst n) (hLen : Fits lengthAddr 8) :
    (expectedEvents base sp lengthAddr dst n).length ≤ 5 * n + 5 ∧
    ∀ ev ∈ expectedEvents base sp lengthAddr dst n, ev.sp = sp ∧ ev.target = none ∧
      ∀ da ∈ ev.accesses, ∀ p ∈ da.addresses,
        if da.write then Within dst n p else Within lengthAddr 8 p := by
  refine ⟨expectedEvents_length base sp lengthAddr dst n, fun ev hev => ⟨expectedEvents_sp _ _ _ _ _ ev hev, ?_, ?_⟩⟩
  · have hn : ((expectedEvents base sp lengthAddr dst n).filterMap fun ev => ev.target.map (fun _ => "")) = [] := by
      simp only [expectedEvents, List.filterMap_cons, Option.map_none]
      exact wideEvents_calls base sp dst (fun _ => "") (n / 8) 0 (n % 8)
    cases htarget : ev.target with
    | none => rfl
    | some target =>
      have hm : "" ∈ ((expectedEvents base sp lengthAddr dst n).filterMap fun ev => ev.target.map (fun _ => "")) :=
        List.mem_filterMap.mpr ⟨ev, hev, by rw [htarget]; rfl⟩
      rw [hn] at hm
      exact (List.not_mem_nil hm).elim
  · intro da hd p hp
    cases hw : da.write
    · have hread : (((expectedEvents base sp lengthAddr dst n).flatMap Event.accesses).filter
            fun a => a.write == false).flatMap DataAccess.addresses =
          (DataAccess.mk false (addr lengthAddr) 8).addresses := by
        simp only [expectedEvents, List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
          show (false == false) = true from rfl, ↓reduceIte, wideEvents_reads, List.flatMap_nil, List.append_nil]
      have hmem : p ∈ (((expectedEvents base sp lengthAddr dst n).flatMap Event.accesses).filter
          fun a => a.write == false).flatMap DataAccess.addresses :=
        List.mem_flatMap.mpr ⟨da, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨ev, hev, hd⟩, by simp [hw]⟩, hp⟩
      rw [hread] at hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      exact addr_within_sub (off := 0) hLen (by decide) (List.mem_range.mp hi)
    · have hwrite : (((expectedEvents base sp lengthAddr dst n).flatMap Event.accesses).filter
            fun a => a.write == true).flatMap DataAccess.addresses = expectedWrites dst n := by
        simp only [expectedEvents, expectedWrites, List.flatMap_cons, List.cons_append, List.nil_append,
          List.filter_cons, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, wideEvents_writes]
      have hmem : p ∈ (((expectedEvents base sp lengthAddr dst n).flatMap Event.accesses).filter
          fun a => a.write == true).flatMap DataAccess.addresses :=
        List.mem_flatMap.mpr ⟨da, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨ev, hev, hd⟩, by simp [hw]⟩, hp⟩
      rw [hwrite] at hmem
      exact expectedWrites_within dst n hFit p hmem

private theorem foldl_max_zero {α : Type} (l : List α) (f : α → Nat) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).foldl max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    have ha : f a = 0 := hf a List.mem_cons_self
    rw [ha, show max 0 0 = 0 from rfl]
    exact ih fun x hx => hf x (List.mem_cons_of_mem a hx)

private def expectedRead (e : Env) (a : Args) : List Addr :=
  (DataAccess.addresses ⟨false, addr a.length, 8⟩).filter
    fun p => !decide (stack e p) && !decide (image e p)

private theorem project_expected (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFit : Fits a.dst (count m a))
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (fCpu : CPU) :
    let r := project e fCpu (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a))
    r.reads = expectedRead e a ∧ r.writes = expectedWrites a.dst (count m a) ∧
      r.calls = [] ∧ r.effects = [] ∧ r.stack = 0 ∧
      r.steps = (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a)).length := by
  have hreads : Contract.dataBytes e false (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a)) =
      expectedRead e a := by
    unfold Contract.dataBytes expectedEvents expectedRead
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
      show (false == false) = true from rfl, ↓reduceIte, wideEvents_reads,
      List.flatMap_nil, List.append_nil]
  have hwrites : Contract.dataBytes e true (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a)) =
      expectedWrites a.dst (count m a) := by
    unfold Contract.dataBytes expectedEvents expectedWrites
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
      show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, wideEvents_writes]
    apply List.filter_eq_self.mpr
    intro p hp
    have hwin := expectedWrites_within a.dst (count m a) hFit p hp
    have hns : ¬Contract.stack e p := fun hs => (hadm.stackApart p hs).2.2 hwin
    have hni : ¬Contract.image e p := fun hi => hadm.dataApart p hwin hi
    simp [hns, hni]
  have hcalls : Contract.calls e (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a)) = [] := by
    unfold Contract.calls expectedEvents
    simp only [List.filterMap_cons, Option.map_none]
    exact wideEvents_calls e.base (e.cpu.reg 2#5) a.dst e.calleeName (count m a / 8) 0 (count m a % 8)
  have hstack : Contract.stackUse e (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a)) = 0 := by
    unfold Contract.stackUse
    apply foldl_max_zero
    intro ev hev
    rw [expectedEvents_sp e.base (e.cpu.reg 2#5) a.length a.dst (count m a) ev hev]
    simp
  exact ⟨hreads, hwrites, hcalls, rfl, hstack, rfl⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, hwalk, hsystem, hpc_f, hstatus_f, hpres_f, hzero_f, hunch_f⟩ :=
    eval_fn e m a hent hfix hadm
  have hrun : e.execRun e.sail e.cpu fSail fCpu
      (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a)) := by
    rw [hfix.2.2.2.2.2.2.2]; exact hwalk
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu (expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a)),
      expectedEvents e.base (e.cpu.reg 2#5) a.length a.dst (count m a), hrun, rfl⟩, ?_⟩
  rintro ⟨fSail', fCpu'⟩ run ⟨evs, hrun', hproj⟩
  have hrun'' : SailWalk e.canRead e.sail e.cpu fSail' fCpu' evs := by
    rw [← hfix.2.2.2.2.2.2.2]; exact hrun'
  obtain ⟨hsail_eq, hcpu_eq, hevs_eq⟩ := SailWalk.unique hrun'' hwalk
  subst hproj
  cases hcpu_eq
  cases hsail_eq
  rw [hevs_eq]
  obtain ⟨hr_eq, hw_eq, hc_eq, _, hstk_eq, hst_eq⟩ :=
    project_expected e m a hent.dstFits hadm fCpu
  refine ⟨?_, ⟨⟨hpc_f, hpres_f⟩, hsystem⟩⟩
  exact
    { result := ⟨by change (fCpu.reg 10#5).toNat = _; rw [hstatus_f]; rfl,
        (expected_iff m a _).2 hzero_f, hunch_f⟩
      writes := fun p hp => by rw [hw_eq] at hp; exact Or.inl (expectedWrites_within a.dst (count m a) hent.dstFits p hp)
      reads := fun p hp => by
        rw [hr_eq] at hp
        have ha := (List.mem_filter.mp hp).1
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        apply Or.inl
        change Within a.length 8 _
        have hf := hent.lengthFits
        have hb : a.length < 2 ^ 64 := by unfold Fits at hf; omega
        have hsum : a.length + j < 2 ^ 64 := by unfold Fits at hf; omega
        simp only [Within, addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hsum]
        omega
      unchanged := fun p hnw _ _ => hunch_f p hnw
      rollback := fun _ _ hf => False.elim hf
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hc_eq] at hc; simp at hc
      stack := by rw [hstk_eq]; exact Nat.zero_le _
      steps := by rw [hst_eq]; exact expectedEvents_length e.base (e.cpu.reg 2#5) a.length a.dst (count m a)
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩ hpub hmem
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
  obtain ⟨hr1, hw1, hc1, he1, _, hs1⟩ := project_expected e₁ m₁ a hent₁.dstFits hadm₁ f₁.cpu
  obtain ⟨hr2, hw2, hc2, he2, _, hs2⟩ := project_expected e₂ m₂ a hent₂.dstFits hadm₂ f₂.cpu
  have hn := count_public m₁ m₂ a hent₁ hmem
  obtain ⟨hb, ht, _, hbound, _, _, hsp, _⟩ := hpub
  have hev : expectedEvents e₁.base (e₁.cpu.reg 2#5) a.length a.dst (count m₁ a) =
      expectedEvents e₂.base (e₂.cpu.reg 2#5) a.length a.dst (count m₂ a) := by
    rw [show e₁.base = e₂.base from hb, show e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 from hsp, hn]
  have hreadEq : expectedRead e₁ a = expectedRead e₂ a := by
    unfold expectedRead
    apply List.filter_congr
    intro p _
    simp only [Contract.stack, Contract.image, hb, ht, hsp, hbound]
  refine ⟨hr1.trans (hreadEq.trans hr2.symm), hw1.trans ((congrArg (expectedWrites a.dst) hn).trans hw2.symm),
    hc1.trans hc2.symm, he1.trans he2.symm, ?_⟩
  rw [hs1, hs2, hev]

private def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Final) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ⟨hf₁, ha₁⟩ ⟨hf₂, ha₂⟩ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  rw [hf₁.2.2.2.2.2.2.2] at hw₁
  rw [hf₂.2.2.2.2.2.2.2] at hw₂
  obtain ⟨_, _, h₁, _⟩ := eval_fn e₁ m₁ a he₁ hf₁ ha₁
  obtain ⟨_, _, h₂, _⟩ := eval_fn e₂ m₂ a he₂ hf₂ ha₂
  obtain ⟨hb, _, _, _, _, _, hs, _⟩ := hpub
  rw [(SailWalk.unique hw₁ h₁).2.2, (SailWalk.unique hw₂ h₂).2.2,
    show e₁.base = e₂.base from hb, show e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 from hs,
    count_public m₁ m₂ a he₁ hmem]

namespace Witness

private def nvBase : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x80020008, 0x80020000⟩
private def nvSp : Addr := 0x80010000#64
private def nvRa : Addr := 0x80004000#64

private def nvMem (p : Addr) : BitVec 8 :=
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 32 then
    linkedByte (p.toNat - 0x80001000)
  else if p.toNat = 0x80020008 then 1#8 else 0#8

private def nvRegFn (r : Reg) : Addr :=
  if r = 1#5 then nvRa
  else if r = 2#5 then nvSp
  else if r = 11#5 then addr nvArgs.dst
  else if r = 10#5 then addr nvArgs.length
  else 0#64

private def nvCpu : CPU :=
  { pc := nvBase, regs := nvRegFn, mem := nvMem }

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (0x80001000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80001020) ∨
  (0x80020000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020001) ∨
  (0x80020008 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020010)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  0x80020000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020001

private def nvAddrs : List Nat :=
  List.range' 0x80001000 32 ++ List.range' 0x80020000 1 ++ List.range' 0x80020008 8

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
      · exact Or.inl (Or.inl ⟨h.1, by omega⟩)
      · rcases h with h | h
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
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := 32
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := Loaded nvBase nvCpu
      imageRead := ∀ p, Within nvBase.toNat 32 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : Loaded nvBase nvCpu := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi36 : i < 32 := by rw [bytes0_size] at hi; exact hi
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      simp [nvBase, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    have hc : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 32 := by omega
    dsimp only [nvCpu, nvMem]; simp [hnat, hc]
  have hn : count nvMem nvArgs = 1 := by unfold count; decide
  have hent : spec.entry nvMem nvArgs := by
    exact ⟨by decide, by unfold Fits; decide, by decide, by decide,
      by rw [hn]; unfold Fits; decide, .inr (by rw [hn]; unfold Apart; decide)⟩
  have hfix : fixEnv e :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      dsimp only [e, nvCanRead] at hp
      rw [decide_eq_true_eq] at hp
      rcases hp with h | h | h <;> exact ⟨by omega, by omega⟩, rfl⟩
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
        have hp' : Within nvArgs.dst (count nvMem nvArgs) p := hp
        rw [hn] at hp'
        unfold Within at hp'; dsimp only [nvArgs] at hp'
        have hc' : Within nvBase.toNat 32 p := hc
        unfold Within at hc'; dsimp only [nvBase] at hc'
        rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hc'
        omega
      stackPerm := fun p hp => by
        simp only [Contract.stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      readPerm := fun p hp => by
        have h' : Within nvArgs.length 8 p := hp
        unfold Within at h'; dsimp only [nvArgs] at h'
        dsimp only [e, nvCanRead]
        rw [decide_eq_true_eq]
        exact Or.inr (Or.inr ⟨h'.1, by omega⟩)
      writePerm := fun p hp => by
        have h' : Within nvArgs.dst (count nvMem nvArgs) p := hp
        rw [hn] at h'
        unfold Within at h'; dsimp only [nvArgs] at h'
        refine ⟨?_, ?_⟩
        · dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr (Or.inl ⟨h'.1, by omega⟩)
        · dsimp only [e, nvCanWrite]
          rw [decide_eq_true_eq]
          exact ⟨h'.1, by omega⟩ }

end Witness

abbrev nonVacuity := Witness.nonVacuity

end Lantern.RISCV64.lantern_zero
end
