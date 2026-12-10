import LanternReference.GetIndexForNewValidator
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_get_index_for_new_validatorImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_get_index_for_new_validator` (`<fork>.o`, phase0..gloas × 2 presets)
over the pinned `LeanRV64D` Sail model, reusing `LanternProofs.RISCV64.Helpers` and
`LanternProofs.RISCV64.SailDataHelpers` and covering all 7 `ARCHITECTURE.md` §8 guarantee groups.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_get_index_for_new_validator

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_index_for_new_validator
open Lantern.Reference
open Lantern.Reference.GetIndexForNewValidator
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.GetIndexForNewValidator.spec

def argsList (a : Args) : List Nat := [a.state, a.out]

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

/-! ## Preset Code Images & Concrete Decodes -/

def presetRawBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetTextBytes : Preset → Nat
  | .mainnet => 20
  | .minimal => 18

/-- Fetch-aligned text span for Sail's 4-byte `Ext_Ziccif` fetch at `0x10` (`minimal` ends at 18). -/
def fetchTextBytes (_ : Preset) : Nat := 20

def tailOff : Preset → Nat
  | .mainnet => 8
  | .minimal => 6

def rawByte (p : Preset) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (presetRawBytes p)[i]!.toNat

private abbrev rawHalf (p : Preset) (off : Nat) : BitVec 16 :=
  (rawByte p (off + 1)).append (rawByte p off)

private abbrev rawWord (p : Preset) (off : Nat) : BitVec 32 :=
  (((rawByte p (off + 3)).append (rawByte p (off + 2))).append
    (rawByte p (off + 1))).append (rawByte p off)

private theorem reloc_and_sizes :
    relocations0 = [] ∧ relocations1 = [] ∧ bytes0.size = 20 ∧ bytes1.size = 18 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

private theorem mw_00 : rawWord .mainnet 0 = 0x000808b7#32 := by decide
private theorem mw_04 : rawWord .mainnet 4 = 0x13088893#32 := by decide
private theorem nh_00 : rawHalf .minimal 0 = 0x6885#16 := by decide
private theorem nw_02 : rawWord .minimal 2 = 0x13088893#32 := by decide
private theorem tw_0 (p : Preset) : rawHalf p (tailOff p + 0) = 0x98aa#16 := by cases p <;> decide
private theorem tw_2 (p : Preset) : rawWord p (tailOff p + 2) = 0x0008b603#32 := by cases p <;> decide
private theorem tw_6 (p : Preset) : rawHalf p (tailOff p + 6) = 0xe190#16 := by cases p <;> decide
private theorem tw_8 (p : Preset) : rawHalf p (tailOff p + 8) = 0x4501#16 := by cases p <;> decide
private theorem tw_10 (p : Preset) : rawHalf p (tailOff p + 10) = 0x8082#16 := by cases p <;> decide

private abbrev im0 : instruction := .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI))
private abbrev in0 : instruction := .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5))
private abbrev iAddi : instruction := .Make_instruction_I (.ITYPE (0x130#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
private abbrev it2 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
private abbrev it3 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 12#5, false, 8))
private abbrev it4 : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3))
private abbrev it5 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev it6 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_im0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x000808b7#32).run m = .ok im0 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_in0 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6885#16).run m = .ok in0 m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x13088893#32).run m = .ok iAddi m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it2 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x98aa#16).run m = .ok it2 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [bne_regidx, run_andM, run_encdec_reg_ok, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_it3 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0008b603#32).run m = .ok it3 m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_it4 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0xe190#16).run m = .ok it4 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_it5 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x4501#16).run m = .ok it5 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

private theorem dec_it6 (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x8082#16).run m = .ok it6 m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m hb]

/-! ## Symbolic Transitions & `GenericSailWalk` -/

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m ∧ ∀ p, RAMWindow p 1 → True

def CodePlaced (p : Preset) (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchTextBytes p) ∧ base.toNat % 4 = 0 ∧
  ∀ i < presetTextBytes p, mem (base + BitVec.ofNat 64 i) = rawByte p i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 12#5, false, 8)) =>
      [⟨false, s.reg 17#5, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      [⟨true, s.reg 11#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (0x00080#20, .Regidx 17#5, .LUI)) =>
      cpuPut (cpuAdvance s 4) 17#5 0x80000#64
  | .Make_instruction_C (.C_LUI (1#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x1000#64
  | .Make_instruction_I (.ITYPE (0x130#12, .Regidx 17#5, .Regidx 17#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x130#64)
  | .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5)
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 12#5, false, 8)) =>
      cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 17#5))
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 3#3, .Cregidx 4#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s


private theorem cpuStep_im0 (s : CPU) : cpuStep s im0 = cpuPut (cpuAdvance s 4) 17#5 0x80000#64 := rfl
private theorem cpuStep_in0 (s : CPU) : cpuStep s in0 = cpuPut (cpuAdvance s 2) 17#5 0x1000#64 := rfl
private theorem cpuStep_iAddi (s : CPU) : cpuStep s iAddi = cpuPut (cpuAdvance s 4) 17#5 (s.reg 17#5 + 0x130#64) := rfl
private theorem cpuStep_it2 (s : CPU) : cpuStep s it2 = cpuPut (cpuAdvance s 2) 17#5 (s.reg 17#5 + s.reg 10#5) := rfl
private theorem cpuStep_it3 (s : CPU) : cpuStep s it3 = cpuPut (cpuAdvance s 4) 12#5 (read64Mem s.mem (s.reg 17#5)) := rfl
private theorem cpuStep_it4 (s : CPU) : cpuStep s it4 = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 11#5) (s.reg 12#5) } := rfl
private theorem cpuStep_it5 (s : CPU) : cpuStep s it5 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_it6 (s : CPU) : cpuStep s it6 = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textBytes = presetTextBytes p ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = (ScalarBoard e.sail ∧ ∀ q, e.canRead q 1 = true → RAMWindow q 1) ∧
  e.placed = CodePlaced p e.base e.cpu.mem ∧
  e.imageRead = (∀ q, Within e.base.toNat (fetchTextBytes p) q → e.canRead q 1 = true) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList (fun _ => False)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .riscv64 m a)
        (spec.readable m a) (spec.writable m a) e m }

/-! ## Address, Memory, Fetch, and Decode Helpers -/

private theorem addr_add_nat_unbounded (x y : Nat) :
    addr x + BitVec.ofNat 64 y = addr (x + y) :=
  (BitVec.ofNat_add x y).symm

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

private theorem code_readValue_2 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 2 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = rawHalf p off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have had : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [had, h0, h1]

private theorem code_readValue_4 {p : Preset} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p base mem) {off : Nat} (hoff : off + 4 ≤ presetTextBytes p) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = rawWord p off := by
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
  rw [ha1, ha2, ha3, h0, h1, h2, h3]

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

private theorem code_canReadSpan {p : Preset} {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchTextBytes p))
    {off n : Nat} (hoff : off + n ≤ fetchTextBytes p) :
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

private theorem pc_mod2_zero {p : Preset} {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (heven : off % 2 = 0)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  have hoff64 : off < 2 ^ 64 := by omega
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hsum]
  omega

private theorem pc_align4_false {p : Preset} {base : Addr} (hal : base.toNat % 4 = 0)
    {off : Nat} (hmod : off % 4 = 2)
    (hwin : RAMWindow base (fetchTextBytes p)) (hoff : off < fetchTextBytes p) :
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

private theorem c_sd_expand (m : SailMachine) (base : BitVec 3) (src : BitVec 3) (uimm : BitVec 5) :
    (executeSupported (.Make_instruction_C (.C_SD (uimm, .Cregidx base, .Cregidx src)))).run m =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE
        ((zero_extend (m := 12) (uimm +++ 0b000#3)),
          creg2reg_idx (.Cregidx src), creg2reg_idx (.Cregidx base), 8)))) m := by
  dsimp only [executeSupported, executeScalar]
  rfl

private theorem c_sd_retire_8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (win : RAMWindow (s.reg 11#5) 8) (aligned : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', (retireScalar 2 it4).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' (cpuStep s it4) := by
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m fall)
  have regsNext := agree.regs.next fall
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexp : (executeSupported it4).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8)))) next := by
    dsimp only [it4]
    rw [c_sd_expand]
    rfl
  have hwin' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using win
  have halign' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa using aligned
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 12#5 11#5 0#12 boardNext regsNext ramNext hwin' halign'
  refine ⟨setPC written fall, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, fall] at hexp hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexp, run_bind, hexec, run_pure]
    dsimp only [fall]
    rw [run_tick_pc written (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written fall)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC fall).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC fall).gprs⟩
  · have hs0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := by decide
    simp only [hs0, BitVec.add_zero] at hram'
    change RAMAgrees canRead (store64Mem s.mem (s.reg 11#5) (s.reg 12#5)) (setPC written fall)
    rw [show store64Mem s.mem (s.reg 11#5) (s.reg 12#5) = _ from rfl]
    exact hram'.of_mem_eq rfl

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_im0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some im0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s im0) := by
  have hread4 : readValue s.mem s.pc 4 = 0x000808b7#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans mw_00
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
  have hexec : (executeSupported im0).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x80000#64) := by
    simpa [im0, show ((0x00080#20 : BitVec 20) +++ 0#12 : BitVec 32).signExtend 64 = 0x80000#64 from rfl] using
      exec_UTYPE_LUI next 0x00080#20 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 im0 17#5 0x80000#64 hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x000808b7#32 hread4 hnrvc im0 (dec_im0 m hboard.bare) hret, hb', hag'⟩

private theorem step_in0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some in0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s in0) := by
  have hread2 : readValue s.mem s.pc 2 = 0x6885#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by decide)).trans nh_00
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_zero hpl.2.1 (by decide) hpl.1 (by decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by decide)
  let exp : instruction := .Make_instruction_U (.UTYPE ((1#6).signExtend 20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported in0).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 17#5 0x1000#64) := by
    simpa [exp, show (((1#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x1000#64 from rfl] using
      exec_UTYPE_LUI next ((1#6).signExtend 20) 17#5
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 in0 exp 17#5 0x1000#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x6885#16 hread2 (by decide) in0 (dec_in0 m hboard.bare) hret, hb', hag'⟩

private theorem step_addi_main {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .mainnet base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .mainnet) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some iAddi) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi) := by
  have hread4 : readValue s.mem s.pc 4 = 0x13088893#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans mw_04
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
  have hexec : (executeSupported iAddi).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + 0x130#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0x130#12 17#5 17#5 .ADDI
    simpa [iAddi, show (0x130#12 : BitVec 12).signExtend 64 = 0x130#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iAddi 17#5 (s.reg 17#5 + 0x130#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x13088893#32 hread4 hnrvc iAddi (dec_addi m hboard.bare) hret, hb', hag'⟩

private theorem step_addi_min {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced .minimal base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes .minimal) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2) :
    ∃ m', stepScalar.run m = .ok (some iAddi) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi) := by
  have hread4 : readValue s.mem s.pc 4 = 0x13088893#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by decide)).trans nw_02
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
  have hexec : (executeSupported iAddi).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + 0x130#64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') 0x130#12 17#5 17#5 .ADDI
    simpa [iAddi, show (0x130#12 : BitVec 12).signExtend 64 = 0x130#64 from by decide] using he
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s hagree hboard 4 iAddi 17#5 (s.reg 17#5 + 0x130#64) hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x13088893#32 hread4 hnrvc iAddi (dec_addi m hboard.bare) hret, hb', hag'⟩

private theorem step_it2 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 0)) :
    ∃ m', stepScalar.run m = .ok (some it2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it2) := by
  have hread2 : readValue s.mem s.pc 2 = 0x98aa#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (tw_0 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    cases hp' : p
    · rw [hpc, hp']; exact (hp' ▸ hpl.1).offset (by decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · rw [hpc, hp']; exact code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by decide)
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 17#5, .Regidx 17#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it2).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 (s.reg 17#5 + s.reg 10#5)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') 10#5 17#5 17#5 .ADD
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 it2 exp 17#5 (s.reg 17#5 + s.reg 10#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x98aa#16 hread2 (by decide) it2 (dec_it2 m hboard.bare) hret, hb', hag'⟩

private theorem step_it3 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 2))
    (ha17 : s.reg 17#5 = addr (a.state + validatorsCountOffset a.preset))
    (hfit_c : Fits (a.state + validatorsCountOffset a.preset) 8)
    (hal_c : (a.state + validatorsCountOffset a.preset) % 8 = 0)
    (hwin_c : RAMWindow (addr (a.state + validatorsCountOffset a.preset)) 8)
    (hspan_c : canReadSpan canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some it3) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it3) := by
  have hread4 : readValue s.mem s.pc 4 = 0x0008b603#32 := by
    rw [hpc]; exact (code_readValue_4 hpl (by cases p <;> decide)).trans (tw_2 p)
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by cases p <;> decide)]
    cases p <;> decide
  have hwin4 : RAMWindow s.pc 4 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true := fun _ => by
    rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hadd : s.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 17#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hea : s.reg 17#5 + (0#12 : BitVec 12).signExtend 64 = addr (a.state + validatorsCountOffset a.preset) := by
    rw [hadd, ha17]
  have hal_a : (s.reg 17#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hea]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_c; omega : a.state + validatorsCountOffset a.preset < 2 ^ 64), hal_c]
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hret : ∃ m', (retireScalar 4 it3).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it3) := by
    refine retire_gpr m s hagree hboard 4 it3 12#5 (read64Mem s.mem (s.reg 17#5)) ?_
    exact hadd ▸ execute_LOAD8_RAM next s 17#5 12#5 0#12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl)
      (hea ▸ hwin_c) hal_a (hea ▸ hspan_c)
  obtain ⟨m', hret', hb', hag'⟩ := hret
  exact ⟨m', stepScalar_base m m' s hagree hboard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0008b603#32 hread4 hnrvc it3 (dec_it3 m hboard.bare) hret', hb', hag'⟩

private theorem step_it4 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr) (a : Args)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 6))
    (ha1 : s.reg 11#5 = addr a.out)
    (hfit_o : Fits a.out 8) (hal_o : a.out % 8 = 0)
    (hwin_o : RAMWindow (addr a.out) 8) :
    ∃ m', stepScalar.run m = .ok (some it4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it4) := by
  have hread2 : readValue s.mem s.pc 2 = 0xe190#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (tw_6 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · rw [hpc, hp']; exact (hp' ▸ hpl.1).offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · rw [hpc, hp']; exact code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by decide)
  have hal_a : (s.reg 11#5).toNat % 8 = 0 := by
    rw [ha1]
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega : a.out < 2 ^ 64), hal_o]
  obtain ⟨m', hret, hb', hag'⟩ := c_sd_retire_8 m s hagree hboard (ha1 ▸ hwin_o) hal_a
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0xe190#16 hread2 (by decide) it4 (dec_it4 m hboard.bare) hret, hb', hag'⟩

private theorem step_it5 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 8)) :
    ∃ m', stepScalar.run m = .ok (some it5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it5) := by
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (tw_8 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ =>
    hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported it5).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [exp, CPU.reg] using exec_ITYPE next s (hagree.regs.next pc') ((0#6).signExtend 12) 0#5 10#5 .ADDI
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 it5 exp 10#5 0#64 hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 (by decide) it5 (dec_it5 m hboard.bare) hret, hb', hag'⟩

private theorem step_it6 {canRead : Addr → Nat → Bool}
    (p : Preset) (m : SailMachine) (s : CPU) (base : Addr)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p base s.mem)
    (him : ∀ q, Within base.toNat (fetchTextBytes p) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (tailOff p + 10))
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some it6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s it6) := by
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl (by cases p <;> decide)).trans (tw_10 p)
  have hwin2 : RAMWindow s.pc 2 := hpc ▸ hpl.1.offset (by cases p <;> decide)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · rw [hpc, hp']; exact (hp' ▸ hpl.1).offset (by decide)
  have hmod2 : s.pc.toNat % 2 = 0 :=
    hpc ▸ pc_mod2_zero hpl.2.1 (by cases p <;> decide) hpl.1 (by cases p <;> decide)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true := fun _ =>
    hpc ▸ code_canReadSpan him hpl.1 (by cases p <;> decide)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true := fun hal => by
    cases hp' : p
    · have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
        rw [hpc, hp']; exact pc_align4_false hpl.2.1 (by decide) (hp' ▸ hpl.1) (by decide)
      rw [hna] at hal; cases hal
    · rw [hpc, hp']; exact code_canReadSpan (hp' ▸ him) (hp' ▸ hpl.1) (by decide)
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hexp : (executeSupported it6).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := rfl
  have hexec0 := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hra_even
  have hexec : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec0
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s hagree hboard 2 it6
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
    (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) it6 (dec_it6 m hboard.bare) hret, hb', hag'⟩

/-! ## Public Filter & Preserved Register Helpers -/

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
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

private theorem cpuPut_reg_ne (s : CPU) {r r' : Reg} (h0 : r' ≠ 0#5) (hne : r' ≠ r) (v : Addr) :
    (cpuPut s r v).reg r' = s.reg r' := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_right hne]

private theorem cpuPut_reg_eq (s : CPU) {r : Reg} (h0 : r ≠ 0#5) (v : Addr) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right (by simpa using h0), ite_eq_left rfl]

private theorem offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem offset_aligned (p : Preset) :
    validatorsCountOffset p % 8 = 0 := by
  cases p <;> decide

/-! ## Prefix & Tail Execution -/

private theorem eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mMid sMid pfxEvs,
      (∀ mf f tailEvs,
        SailWalk e.canRead mMid sMid mf f tailEvs →
        SailWalk e.canRead e.sail e.cpu mf f (pfxEvs ++ tailEvs)) ∧
      ScalarBoard mMid ∧
      StateAgrees e.canRead mMid sMid ∧
      sMid.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) ∧
      sMid.mem = m ∧
      sMid.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset a.preset) ∧
      sMid.reg 10#5 = addr a.state ∧
      sMid.reg 11#5 = addr a.out ∧
      sMid.reg 1#5 = e.cpu.reg 1#5 ∧
      sMid.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, sMid.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      pfxEvs = [
        ⟨e.cpu.pc, e.cpu.reg 2#5, [], none⟩,
        ⟨e.base + BitVec.ofNat 64 (match a.preset with | .mainnet => 4 | .minimal => 2),
          e.cpu.reg 2#5, [], none⟩] := by
  rcases hImg with ⟨_hText, hEntOff, hViewProp, hBoardProp, hPlacedProp, hImgProp, _hExecRun⟩
  have hBoard0 : ScalarBoard e.sail := (hBoardProp ▸ hAdm.board).1
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewProp ▸ hAdm.view
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := hPlacedProp ▸ hAdm.placed
  have hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hAdm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntOff]
  have hMem0 : e.cpu.mem = m := funext hAdm.memory
  have hA0 : e.cpu.reg 10#5 = addr a.state := by simpa [argsList, addr] using hAdm.argRegs 0 (by simp [argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.out := by simpa [argsList, addr] using hAdm.argRegs 1 (by simp [argsList])
  cases hp : a.preset
  · -- mainnet: im0 (lui) at 0, iAddi at 4
    have hPlM : CodePlaced .mainnet e.base e.cpu.mem := hp ▸ hPl0
    have hImM : ∀ q, Within e.base.toNat (fetchTextBytes .mainnet) q → e.canRead q 1 = true := hp ▸ hIm0
    obtain ⟨m1, hs0, hb1, hv1⟩ := step_im0 e.sail e.cpu e.base hBoard0 hView0 hPlM hImM hPc0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu im0 := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by
      rw [hs1_def, cpuStep_im0]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; rfl
    have hs1_pl : CodePlaced .mainnet e.base s1.mem := by rw [hs1_mem]; exact hPlM
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi_main m1 s1 e.base hb1 hv1 hs1_pl hImM hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iAddi := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have h17_1 : s1.reg 17#5 = 0x80000#64 := by
      rw [hs1_def, cpuStep_im0]; exact cpuPut_reg_eq _ (by decide) _
    have h17_2 : s2.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset a.preset) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), h17_1, hp]; decide
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs2_def, cpuStep_iAddi]; dsimp only [cpuAdvance]; rw [hs1_pc, hp, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = m := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem, hMem0]
    have h10_2 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs1_def, cpuStep_im0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
      exact hA0
    have h11_2 : s2.reg 11#5 = addr a.out := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs1_def, cpuStep_im0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
      exact hA1
    have h1_2 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs1_def, cpuStep_im0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs1_def, cpuStep_im0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hPr_2 : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have ⟨_, _, hne17⟩ := lp64d_preserved_ne hr
      have h0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg,
        hs1_def, cpuStep_im0, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]
    refine ⟨m2, s2, [⟨e.cpu.pc, e.cpu.reg 2#5, [], none⟩, ⟨s1.pc, s1.reg 2#5, [], none⟩],
      fun mf f tailEvs hT => .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 hT),
      hb2, hv2, hp ▸ hs2_pc, hs2_mem, hp ▸ h17_2, h10_2, h11_2, h1_2, h2_2, hPr_2, ?_⟩
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_def, cpuStep_im0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    rw [hs1_pc, hs1_2]
  · -- minimal: in0 (c.lui) at 0, iAddi at 2
    have hPlN : CodePlaced .minimal e.base e.cpu.mem := hp ▸ hPl0
    have hImN : ∀ q, Within e.base.toNat (fetchTextBytes .minimal) q → e.canRead q 1 = true := hp ▸ hIm0
    obtain ⟨m1, hs0, hb1, hv1⟩ := step_in0 e.sail e.cpu e.base hBoard0 hView0 hPlN hImN hPc0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = cpuStep e.cpu in0 := ⟨_, rfl⟩
    rw [← hs1_def] at hv1
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
      rw [hs1_def, cpuStep_in0]; dsimp only [cpuAdvance]; rw [hPc0, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_def]; rfl
    have hs1_pl : CodePlaced .minimal e.base s1.mem := by rw [hs1_mem]; exact hPlN
    obtain ⟨m2, hs1, hb2, hv2⟩ := step_addi_min m1 s1 e.base hb1 hv1 hs1_pl hImN hs1_pc
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = cpuStep s1 iAddi := ⟨_, rfl⟩
    rw [← hs2_def] at hv2
    have h17_1 : s1.reg 17#5 = 0x1000#64 := by
      rw [hs1_def, cpuStep_in0]; exact cpuPut_reg_eq _ (by decide) _
    have h17_2 : s2.reg 17#5 = BitVec.ofNat 64 (validatorsCountOffset a.preset) := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_eq _ (by decide), h17_1, hp]; decide
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs2_def, cpuStep_iAddi]; dsimp only [cpuAdvance]; rw [hs1_pc, hp, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = m := by rw [hs2_def, cpuStep_iAddi, cpuPut_mem, cpuAdvance_mem, hs1_mem, hMem0]
    have h10_2 : s2.reg 10#5 = addr a.state := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs1_def, cpuStep_in0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
      exact hA0
    have h11_2 : s2.reg 11#5 = addr a.out := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs1_def, cpuStep_in0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
      exact hA1
    have h1_2 : s2.reg 1#5 = e.cpu.reg 1#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs1_def, cpuStep_in0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have h2_2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg,
        hs1_def, cpuStep_in0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    have hPr_2 : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have ⟨_, _, hne17⟩ := lp64d_preserved_ne hr
      have h0 : BitVec.ofNat 5 r ≠ 0#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega
      rw [hs2_def, cpuStep_iAddi, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg,
        hs1_def, cpuStep_in0, cpuPut_reg_ne _ h0 hne17, cpuAdvance_reg]
    refine ⟨m2, s2, [⟨e.cpu.pc, e.cpu.reg 2#5, [], none⟩, ⟨s1.pc, s1.reg 2#5, [], none⟩],
      fun mf f tailEvs hT => .step rfl hs0 hs1_def hv1 (.step rfl hs1 hs2_def hv2 hT),
      hb2, hv2, hp ▸ hs2_pc, hs2_mem, hp ▸ h17_2, h10_2, h11_2, h1_2, h2_2, hPr_2, ?_⟩
    have hs1_2 : s1.reg 2#5 = e.cpu.reg 2#5 := by
      rw [hs1_def, cpuStep_in0, cpuPut_reg_ne _ (by decide) (by decide), cpuAdvance_reg]
    rw [hs1_pc, hs1_2]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf f evs, e.execRun e.sail e.cpu mf f evs ∧
      spec.Guarantees .riscv64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Returned e ⟨mf, f⟩ ∧
      (Contract.project e f evs).reads =
        ((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (Contract.project e f evs).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).effects = [] ∧
      (Contract.project e f evs).steps = 7 := by
  have hImgCopy := hImg
  rcases hImg with ⟨hText, _hEntOff, _hViewProp, hBoardProp, hPlacedProp, hImgProp, hExecRun⟩
  have hRamAll : ∀ q, e.canRead q 1 = true → RAMWindow q 1 := (hBoardProp ▸ hAdm.board).2
  have hPl0 : CodePlaced a.preset e.base e.cpu.mem := hPlacedProp ▸ hAdm.placed
  have hIm0 : ∀ q, Within e.base.toNat (fetchTextBytes a.preset) q → e.canRead q 1 = true :=
    hImgProp ▸ hAdm.imageRead
  rcases hEnt with ⟨hSAlign, hSFits, hOAlign, hOFits, _⟩
  have hCountFit : Fits (a.state + validatorsCountOffset a.preset) 8 := by
    unfold Fits at hSFits ⊢
    have := offset_fits a.preset
    omega
  have hCountAlign : (a.state + validatorsCountOffset a.preset) % 8 = 0 := by
    have := offset_aligned a.preset
    omega
  have hCountRead : ∀ j < 8, spec.readable m a (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) := by
    intro j hj
    show Within a.state (beaconStateMinBytes a.preset) (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j)
    simpa using addr_within_sub hSFits (offset_fits a.preset) hj
  have hCountCan : ∀ j < 8, e.canRead (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => hAdm.readPerm _ (hCountRead j hj)
  have hWinCount : RAMWindow (addr (a.state + validatorsCountOffset a.preset)) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hCountFit hCountCan
  have hSpanCount : canReadSpan e.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canReadSpan_of_all _ 8 hCountCan
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
    intro j hj
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (by omega) hj
  have hOutCan : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).1
  have hWinOut : RAMWindow (addr a.out) 8 :=
    ramWindow_8_of_pointwise hRamAll _ hOFits hOutCan
  have hAlignOut : (addr a.out).toNat % 8 = 0 := by
    have hlt : a.out < 2 ^ 64 := by unfold Fits at hOFits; omega
    simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hOAlign]
  obtain ⟨m2, s2, pfxEvs, hPfxWalk, hb2, hv2, hs2_pc, hs2_mem, hs2_17, hs2_10, hs2_11, hs2_1, hs2_2, hs2_pr, hpfx⟩ :=
    eval_prefix e m a hImgCopy hAdm
  have hs2_pl : CodePlaced a.preset e.base s2.mem := by
    rw [hs2_mem]; have := funext hAdm.memory; rw [← this]; exact hPl0
  -- Step 2: c.add a7, a0
  obtain ⟨m3, hs2, hb3, hv3⟩ := step_it2 a.preset m2 s2 e.base hb2 hv2 hs2_pl hIm0 hs2_pc
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = cpuStep s2 it2 := ⟨_, rfl⟩
  rw [← hs3_def] at hv3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 2) := by
    rw [hs3_def, cpuStep_it2, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = m := by rw [hs3_def, cpuStep_it2, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_pl : CodePlaced a.preset e.base s3.mem := by
    rw [hs3_mem]; have := funext hAdm.memory; rw [← this]; exact hPl0
  have hs3_17 : s3.reg 17#5 = addr (a.state + validatorsCountOffset a.preset) := by
    rw [hs3_def, cpuStep_it2, cpuPut_reg_eq _ (by decide), hs2_17, hs2_10, BitVec.add_comm]
    exact addr_add_nat_unbounded a.state (validatorsCountOffset a.preset)
  have hs3_11 : s3.reg 11#5 = addr a.out := by
    rw [hs3_def, cpuStep_it2, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_11
  have hs3_1 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs3_def, cpuStep_it2, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_1
  have hs3_2 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_def, cpuStep_it2, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs2_2
  have hs3_pr : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨_, _, hne17⟩ := lp64d_preserved_ne hr
    have h0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega
    rw [hs3_def, cpuStep_it2, cpuPut_reg_ne _ h0 hne17]; exact hs2_pr r hr
  -- Step 3: ld a2, 0(a7)
  obtain ⟨m4, hs3, hb4, hv4⟩ :=
    step_it3 a.preset m3 s3 e.base a hb3 hv3 hs3_pl hIm0 hs3_pc hs3_17 hCountFit hCountAlign hWinCount hSpanCount
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = cpuStep s3 it3 := ⟨_, rfl⟩
  rw [← hs4_def] at hv4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 6) := by
    rw [hs4_def, cpuStep_it3, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_mem : s4.mem = m := by rw [hs4_def, cpuStep_it3, cpuPut_mem, cpuAdvance_mem, hs3_mem]
  have hs4_pl : CodePlaced a.preset e.base s4.mem := by
    rw [hs4_mem]; have := funext hAdm.memory; rw [← this]; exact hPl0
  let val : Addr := read64Mem m (addr (a.state + validatorsCountOffset a.preset))
  have hs4_12 : s4.reg 12#5 = val := by
    rw [hs4_def, cpuStep_it3, cpuPut_reg_eq _ (by decide), hs3_mem, hs3_17]
  have hs4_11 : s4.reg 11#5 = addr a.out := by
    rw [hs4_def, cpuStep_it3, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_11
  have hs4_1 : s4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs4_def, cpuStep_it3, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_1
  have hs4_2 : s4.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs4_def, cpuStep_it3, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs3_2
  have hs4_pr : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨_, hne12, _⟩ := lp64d_preserved_ne hr
    have h0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega
    rw [hs4_def, cpuStep_it3, cpuPut_reg_ne _ h0 hne12]; exact hs3_pr r hr
  -- Step 4: c.sd a2, 0(a1)
  obtain ⟨m5, hs4, hb5, hv5⟩ :=
    step_it4 a.preset m4 s4 e.base a hb4 hv4 hs4_pl hIm0 hs4_pc hs4_11 hOFits hOAlign hWinOut
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = cpuStep s4 it4 := ⟨_, rfl⟩
  rw [← hs5_def] at hv5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 8) := by
    rw [hs5_def, cpuStep_it4]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_mem : s5.mem = store64Mem m (addr a.out) val := by
    rw [hs5_def, cpuStep_it4]; dsimp only [cpuAdvance]; rw [hs4_mem, hs4_11, hs4_12]
  have hs5_pl : CodePlaced a.preset e.base s5.mem := by
    refine ⟨hPl0.1, hPl0.2.1, fun i hi => ?_⟩
    have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hAdm.dataApart _ hw
      show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      rw [hText]
      have hno := hPl0.1.noWrap
      have hi64 : i < 2 ^ 64 := by cases hp' : a.preset <;> simp [presetTextBytes, hp'] at hi <;> omega
      have hsum : e.base.toNat + i < 2 ^ 64 := by
        cases hp' : a.preset <;> simp [presetTextBytes, hp'] at hi <;> simp [fetchTextBytes] at hno <;> omega
      unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hsum]
      omega
    rw [hs5_mem, store64Mem_outside m a.out val hOFits _ hnw]
    have hm := hAdm.memory (e.base + BitVec.ofNat 64 i)
    rw [← hm]; exact hPl0.2.2 i hi
  have hs5_1 : s5.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs5_def, cpuStep_it4]; dsimp only [cpuAdvance, CPU.reg]; exact hs4_1
  have hs5_2 : s5.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs5_def, cpuStep_it4]; dsimp only [cpuAdvance, CPU.reg]; exact hs4_2
  have hs5_pr : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hs5_def, cpuStep_it4]; dsimp only [cpuAdvance, CPU.reg]; exact hs4_pr r hr
  -- Step 5: c.li a0, 0
  obtain ⟨m6, hs5, hb6, hv6⟩ := step_it5 a.preset m5 s5 e.base hb5 hv5 hs5_pl hIm0 hs5_pc
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = cpuStep s5 it5 := ⟨_, rfl⟩
  rw [← hs6_def] at hv6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 10) := by
    rw [hs6_def, cpuStep_it5, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_mem : s6.mem = store64Mem m (addr a.out) val := by rw [hs6_def, cpuStep_it5, cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hs6_pl : CodePlaced a.preset e.base s6.mem := by
    refine ⟨hPl0.1, hPl0.2.1, fun i hi => ?_⟩
    rw [hs6_mem, ← hs5_mem]; exact hs5_pl.2.2 i hi
  have hs6_10 : s6.reg 10#5 = 0#64 := by rw [hs6_def, cpuStep_it5, cpuPut_reg_eq _ (by decide)]
  have hs6_1 : s6.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_1
  have hs6_2 : s6.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs6_def, cpuStep_it5, cpuPut_reg_ne _ (by decide) (by decide)]; exact hs5_2
  have hs6_pr : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨hne10, _, _⟩ := lp64d_preserved_ne hr
    have h0 : BitVec.ofNat 5 r ≠ 0#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega
    rw [hs6_def, cpuStep_it5, cpuPut_reg_ne _ h0 hne10]; exact hs5_pr r hr
  -- Step 6: c.jr ra
  obtain ⟨mf, hs6, _hbf, hvf⟩ :=
    step_it6 a.preset m6 s6 e.base hb6 hv6 hs6_pl hIm0 hs6_pc (by rw [hs6_1]; exact hAdm.raEven)
  obtain ⟨f, hf_def⟩ : ∃ f, f = cpuStep s6 it6 := ⟨_, rfl⟩
  rw [← hf_def] at hvf
  let tailEvs : List Event := [
    ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 it2, none⟩,
    ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 it3, none⟩,
    ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 it4, none⟩,
    ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 it5, none⟩,
    ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 it6, none⟩
  ]
  have hTailWalk : SailWalk e.canRead m2 s2 mf f tailEvs :=
    .step rfl hs2 hs3_def hv3
      (.step rfl hs3 hs4_def hv4
        (.step rfl hs4 hs5_def hv5
          (.step rfl hs5 hs6_def hv6
            (.last rfl hs6 hf_def hvf))))
  let evs := pfxEvs ++ tailEvs
  have hWalk : SailWalk e.canRead e.sail e.cpu mf f evs := hPfxWalk mf f tailEvs hTailWalk
  have hExec : e.execRun e.sail e.cpu mf f evs := hExecRun ▸ hWalk
  have hStat : (f.reg 10#5).toNat = Status.OK := by
    rw [hf_def, cpuStep_it6]; dsimp only [CPU.reg]; change (s6.reg 10#5).toNat = Status.OK; rw [hs6_10]; rfl
  have hMemF : f.mem = store64Mem m (addr a.out) val := by
    rw [hf_def, cpuStep_it6]; exact hs6_mem
  have hHold : HoldsU64 f.mem a.out (newValidatorIndex m a) := by
    rw [newValidatorIndex_eq, hMemF]
    refine ⟨SailData.Mem.u64At_lt m _, ?_⟩
    rw [u64At_store64Mem m a.out val hOFits]
    have hr := congrArg BitVec.toNat (read64Mem_eq_ofNat_u64At m (a.state + validatorsCountOffset a.preset) hCountFit)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (SailData.Mem.u64At_lt m _)] at hr
    exact hr
  have hUnch : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem p = m p := by
    intro p hnw _; rw [hMemF]; exact store64Mem_outside m a.out val hOFits p hnw
  have hRet : Returned e ⟨mf, f⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hf_def, cpuStep_it6]
      change s6.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5
      rw [hs6_1]; exact mask1_eq_of_even _ hAdm.raEven
    · intro r hr; rw [hf_def, cpuStep_it6]; dsimp only [CPU.reg]; exact hs6_pr r hr
  have hda2 : dataAccessesAt s2 it2 = [] := rfl
  have hda3 : dataAccessesAt s3 it3 = [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] := by
    simp [dataAccessesAt, it3, hs3_17]
  have hda4 : dataAccessesAt s4 it4 = [⟨true, addr a.out, 8⟩] := by
    simp [dataAccessesAt, it4, hs4_11]
  have hda5 : dataAccessesAt s5 it5 = [] := rfl
  have hda6 : dataAccessesAt s6 it6 = [] := rfl
  have hReadsEq : (Contract.project e f evs).reads =
      ((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) := by
    change Contract.dataBytes e false (pfxEvs ++ tailEvs) = _
    rw [hpfx]
    simp only [Contract.dataBytes, tailEvs, hda2, hda3, hda4, hda5, hda6,
      List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, beq_self_eq_true, show (true == false) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  have hWritesEq : (Contract.project e f evs).writes =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) := by
    change Contract.dataBytes e true (pfxEvs ++ tailEvs) = _
    rw [hpfx]
    simp only [Contract.dataBytes, tailEvs, hda2, hda3, hda4, hda5, hda6,
      List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, beq_self_eq_true, show (false == true) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  have hCallsEq : (Contract.project e f evs).calls = [] := by
    change Contract.calls e (pfxEvs ++ tailEvs) = []
    rw [hpfx]; simp [Contract.calls, tailEvs]
  have hStackEq : (Contract.project e f evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    dsimp only [evs] at hev
    rw [hpfx] at hev
    simp only [tailEvs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact hs2_2
    · exact hs3_2
    · exact hs4_2
    · exact hs5_2
    · exact hs6_2
  have hLenEq : (Contract.project e f evs).steps = 7 := by
    change (pfxEvs ++ tailEvs).length = 7
    rw [hpfx]; rfl
  refine ⟨mf, f, evs, hExec, ?_, hRet, hReadsEq, hWritesEq, hCallsEq, rfl, hLenEq⟩
  refine
    { result := ⟨hStat, hHold⟩
      writes := fun p hp => by
        rw [hWritesEq] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
        exact Or.inl (hOutWrite j hj)
      reads := fun p hp => by
        rw [hReadsEq] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
        exact Or.inl (hCountRead j hj)
      unchanged := fun p hnw _ hns => hUnch p hnw hns
      rollback := fun _ p hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCallsEq] at hc; simp at hc
      stack := by rw [hStackEq]; exact Nat.zero_le _
      steps := by dsimp only [stepBound]; rw [hLenEq]; exact Nat.le_refl _
      effects := rfl }

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hImg, hAdm⟩
  obtain ⟨mf, f, evs, hExec, hGuar, hRet, _⟩ := eval_fn e m a hent hImg hAdm
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, hExec, rfl⟩⟩, ?_⟩
  rintro ⟨mf', f'⟩ run ⟨evs', hExec', rfl⟩
  rw [hImg.2.2.2.2.2.2] at hExec hExec'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hExec hExec'
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hImg1, hAdm1⟩ ⟨hImg2, hAdm2⟩ hpub _ hex1 hex2
  obtain ⟨mf1, f1', evs1', hEx1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hImg1 hAdm1
  obtain ⟨mf2, f2', evs2', hEx2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hImg2 hAdm2
  rcases hex1 with ⟨evs1, hEx1, rfl⟩
  rcases hex2 with ⟨evs2, hEx2, rfl⟩
  rw [hImg1.2.2.2.2.2.2] at hEx1 hEx1'
  rw [hImg2.2.2.2.2.2.2] at hEx2 hEx2'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx1' hEx1
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx2' hEx2
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, heff1.trans heff2.symm, hstp1.trans hstp2.symm⟩
  · rw [hrds1, hrds2, hpf]
  · rw [hwrs1, hwrs2, hpf]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wArgs : Args := ⟨.minimal, 0x80010000, 0x80020000⟩

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
      (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001014) ||
      (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80011be8) ||
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | p, 1 => (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008)
  | _, _ => false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001012 then
    rawByte .minimal (p.toNat - 0x80001000)
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (rawByte .minimal n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros (insertCode {} 0x80001000 18) 0x80001012 2) 0x80010000 0x1be8) 0x80020000 8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (rawByte .minimal (k - base)) else m[k]?
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode, Std.ExtHashMap.getElem?_insert, insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with (hCode | hState) | hOut
  · have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
    have h1 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x1be8) := by omega
    by_cases h12 : p.toNat < 0x80001012
    · have h0 : ¬(0x80001012 ≤ p.toNat ∧ p.toNat < 0x80001012 + 2) := by omega
      have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 18 := by omega
      simp only [h2, h1, h0, hc, and_self, ↓reduceIte]
      dsimp only [wRefMem]
      simp only [hCode.1, h12, and_self, ↓reduceDIte]
    · have h0 : 0x80001012 ≤ p.toNat ∧ p.toNat < 0x80001012 + 2 := by omega
      simp only [h2, h1, h0, and_self, ↓reduceIte]
      dsimp only [wRefMem]
      simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001012) by omega, ↓reduceDIte]
  · have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
    have h1 : 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 0x1be8 := hState
    simp only [h2, h1, and_self, ↓reduceIte]
    dsimp only [wRefMem]
    simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001012) by omega, ↓reduceDIte]
  · have h2 : 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8 := hOut
    simp only [h2, and_self, ↓reduceIte]
    dsimp only [wRefMem]
    simp only [show ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001012) by omega, ↓reduceDIte]

private def wRegs : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => addr wArgs.state
  | 11#5 => addr wArgs.out
  | _    => 0#64

private def wCpu : CPU :=
  { pc := wBase, regs := wRegs, mem := wRefMem }

private def wSail : SailMachine :=
  scalarStateInit wCpu.pc wCpu.reg wInitMem

private theorem wSail_board : ScalarBoard wSail :=
  scalarStateInit_board wCpu.pc wCpu.reg wInitMem

private theorem wSail_regs : RegistersAgree wSail wCpu :=
  scalarStateInit_regsAgree wCpu wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCpu
    base := wBase
    textBytes := 18
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees wCanRead wSail wCpu
    board := ScalarBoard wSail ∧ ∀ q, wCanRead q 1 = true → RAMWindow q 1
    placed := CodePlaced .minimal wBase wCpu.mem
    imageRead := ∀ q, Within wBase.toNat (fetchTextBytes .minimal) q → wCanRead q 1 = true
    canRead := wCanRead
    canWrite := wCanWrite
    execRun := SailWalk wCanRead }

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨Witness.wEnv, Witness.wRefMem, Witness.wArgs, ?_, ?_⟩
  · refine ⟨by decide, by simp [Fits, beaconStateMinBytes, Witness.wArgs], by decide,
      by simp [Fits, Witness.wArgs], by simp [Apart, Witness.wArgs, beaconStateMinBytes]⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { board := ⟨Witness.wSail_board, fun q hq => by
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hq
          unfold RAMWindow
          omega⟩
        view := ⟨Witness.wSail_regs, Witness.wInitMem_get⟩
        placed := ⟨⟨by decide, by decide⟩, by decide, fun i hi => by
          change Witness.wRefMem (Witness.wBase + BitVec.ofNat 64 i) = rawByte .minimal i
          have hhi : i < 18 := hi
          have hnat : (Witness.wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
            simp only [Witness.wBase, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 0x80001000 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
          dsimp only [Witness.wRefMem]
          rw [hnat]
          split
          · simp
          · omega⟩
        imageRead := fun q hq => by
          simp only [Within, Witness.wBase, fetchTextBytes,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hq
          simp [Witness.wCanRead]; omega
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | n + 2 => exfalso; revert hi; simp [argsList]
        argFit := fun x hx => by
          simp only [argsList, Witness.wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg,
            Witness.wSp] at hp
          omega
        dataApart := fun p hw hi => by
          change Within Witness.wArgs.out 8 p at hw
          simp only [Within, Contract.image, Witness.wEnv, Witness.wBase, Witness.wArgs,
            show (0x80001000#64 : Addr).toNat = 0x80001000 from by decide] at hw hi
          omega
        stackPerm := fun p hp => by
          simp only [Contract.stack, Witness.wEnv, Witness.wCpu, Witness.wRegs, CPU.reg,
            Witness.wSp] at hp
          omega
        readPerm := fun p hp => by
          change Within Witness.wArgs.state (beaconStateMinBytes Witness.wArgs.preset) p at hp
          simp only [Within, Witness.wArgs, beaconStateMinBytes] at hp
          change Witness.wCanRead p 1 = true
          simp only [Witness.wCanRead, Bool.or_eq_true, decide_eq_true_eq]; omega
        writePerm := fun p hp => by
          change Within Witness.wArgs.out 8 p at hp
          simp only [Within, Witness.wArgs] at hp
          change Witness.wCanRead p 1 = true ∧ Witness.wCanWrite p 1 = true
          simp only [Witness.wCanRead, Witness.wCanWrite, Bool.or_eq_true, decide_eq_true_eq]; omega }

end Lantern.RISCV64.lantern_get_index_for_new_validator
