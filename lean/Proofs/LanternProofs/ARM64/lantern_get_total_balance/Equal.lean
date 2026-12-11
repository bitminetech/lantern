import LanternReference.GetTotalBalance
import LanternModels.ARM64.lantern_get_total_balanceImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_total_balance` (`phase0..gloas` × `mainnet`/`minimal`, 0-call leaf).
-/
namespace Lantern.Proofs.ARM64.lantern_get_total_balance

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_total_balance
open Lantern.Reference
open Lantern.Reference.GetTotalBalance
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetTotalBalance.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetTotalBalance.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  18 + 7 * indicesCount m a

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, _, _⟩ => words0
  | ⟨none, .minimal, _, _⟩ => words1
  | _ => words0

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 24 | .minimal => 20 := by
  cases p <;> decide

private theorem relocs_empty : relocations0 = [] ∧ relocations1 = [] := ⟨rfl, rfl⟩

def HasImage (e : Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = 4 * (variantWords v).size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

private theorem variantWords_eq_presetWords {v : Variant} (hv : v ∈ variants)
    {p : Preset} (hp : v.preset = p) : variantWords v = presetWords p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> · subst hp; rfl

/-! ### Decoded Machine Instructions -/

-- Shared prologue instructions
@[reducible] private def iAddBase    : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 0#5) (.gpr 3#5) .LSL 0
@[reducible] private def iLdrIndCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 1#5) 0x10#64)
@[reducible] private def iAddIndBase : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 6#5) (.gpr 1#5) 0x18#12 false
@[reducible] private def iMovZeroAcc : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 7#5) 0#16 0

-- Mainnet-only prologue (`words0` indices 0..5)
@[reducible] private def imMovzOff : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x128#16 0
@[reducible] private def imMovk    : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def imLdrPtr  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
@[reducible] private def imLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal-only prologue (`words1` indices 0..1)
@[reducible] private def inLdrPtr  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x1128#64)
@[reducible] private def inLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x1130#64)

-- Shared loop + tail (from `loopBase p`: 10 for mainnet, 6 for minimal)
@[reducible] private def iCbzExit : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x1c#64
@[reducible] private def iLdrIdx  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.PostIndex (.gpr 6#5) 8#64)
@[reducible] private def iAddVal  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 3#5) (.gpr 8#5) .LSL 7
@[reducible] private def iLdrEff  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x50#64)
@[reducible] private def iAddAcc  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 7#5) (.gpr 7#5) (.gpr 8#5) .LSL 0
@[reducible] private def iSubRem  : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 5#5) (.gpr 5#5) 1#12 false
@[reducible] private def iLoopB   : Arm64.Instr := .b 0xffffffffffffffe8#64
@[reducible] private def iMovzEbi : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 8#5) 0xca00#16 0
@[reducible] private def iMovkEbi : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 8#5) 0x3b9a#16 16
@[reducible] private def iCmpEbi  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 7#5) (.gpr 8#5) .LSL 0
@[reducible] private def iCsel    : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 7#5) (.gpr 7#5) (.gpr 8#5) .HI
@[reducible] private def iStrOut  : Arm64.Instr := .str .X64 (.gpr 7#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def iRetMov0 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet     : Arm64.Instr := .ret (.gpr 30#5)

private def loopBase : Preset → Nat
  | .mainnet => 10
  | .minimal => 6

-- Mainnet decodes
private theorem dec_m0 : Arm64.decode words0[0] = some imMovzOff   := by decide
private theorem dec_m1 : Arm64.decode words0[1] = some imMovk      := by decide
private theorem dec_m2 : Arm64.decode words0[2] = some imLdrPtr    := by decide
private theorem dec_m3 : Arm64.decode words0[3] = some imMovzCnt   := by decide
private theorem dec_m4 : Arm64.decode words0[4] = some imMovk      := by decide
private theorem dec_m5 : Arm64.decode words0[5] = some imLdrCnt    := by decide
private theorem dec_m6 : Arm64.decode words0[6] = some iAddBase    := by decide
private theorem dec_m7 : Arm64.decode words0[7] = some iLdrIndCnt  := by decide
private theorem dec_m8 : Arm64.decode words0[8] = some iAddIndBase := by decide
private theorem dec_m9 : Arm64.decode words0[9] = some iMovZeroAcc := by decide

-- Minimal decodes
private theorem dec_n0 : Arm64.decode words1[0] = some inLdrPtr    := by decide
private theorem dec_n1 : Arm64.decode words1[1] = some inLdrCnt    := by decide
private theorem dec_n2 : Arm64.decode words1[2] = some iAddBase    := by decide
private theorem dec_n3 : Arm64.decode words1[3] = some iLdrIndCnt  := by decide
private theorem dec_n4 : Arm64.decode words1[4] = some iAddIndBase := by decide
private theorem dec_n5 : Arm64.decode words1[5] = some iMovZeroAcc := by decide

-- Shared loop/tail decodes parameterized by preset
private theorem dec_lt0  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 0]'(by cases p <;> decide))  = some iCbzExit := by cases p <;> decide
private theorem dec_lt1  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 1]'(by cases p <;> decide))  = some iLdrIdx  := by cases p <;> decide
private theorem dec_lt2  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 2]'(by cases p <;> decide))  = some iAddVal  := by cases p <;> decide
private theorem dec_lt3  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 3]'(by cases p <;> decide))  = some iLdrEff  := by cases p <;> decide
private theorem dec_lt4  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 4]'(by cases p <;> decide))  = some iAddAcc  := by cases p <;> decide
private theorem dec_lt5  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 5]'(by cases p <;> decide))  = some iSubRem  := by cases p <;> decide
private theorem dec_lt6  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 6]'(by cases p <;> decide))  = some iLoopB   := by cases p <;> decide
private theorem dec_lt7  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 7]'(by cases p <;> decide))  = some iMovzEbi := by cases p <;> decide
private theorem dec_lt8  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 8]'(by cases p <;> decide))  = some iMovkEbi := by cases p <;> decide
private theorem dec_lt9  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 9]'(by cases p <;> decide))  = some iCmpEbi  := by cases p <;> decide
private theorem dec_lt10 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 10]'(by cases p <;> decide)) = some iCsel    := by cases p <;> decide
private theorem dec_lt11 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 11]'(by cases p <;> decide)) = some iStrOut  := by cases p <;> decide
private theorem dec_lt12 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 12]'(by cases p <;> decide)) = some iRetMov0 := by cases p <;> decide
private theorem dec_lt13 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 13]'(by cases p <;> decide)) = some iRet     := by cases p <;> decide

/-! ### Bitvector & Memory Helpers -/

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setMem (s : Arm64.State) (mem : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem mem).readReg64 r = s.readReg64 r := rfl

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1

private theorem pc_jump (base : BitVec 64) (k off : Nat) :
    base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * off) =
      base + BitVec.ofNat 64 (4 * (k + off)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem pc_back_jump (base : BitVec 64) (lb : Nat) :
    base + BitVec.ofNat 64 (4 * (lb + 6)) + 0xffffffffffffffe8#64 =
      base + BitVec.ofNat 64 (4 * lb) := by
  have hsum : BitVec.ofNat 64 (4 * (lb + 6)) = BitVec.ofNat 64 (4 * lb) + 24#64 := by
    rw [show 4 * (lb + 6) = 4 * lb + 24 from by omega, BitVec.ofNat_add]
  have h0 : BitVec.ofNat 64 (4 * lb) + (24#64 + 0xffffffffffffffe8#64) = BitVec.ofNat 64 (4 * lb) := by
    have h24 : (24#64 : BitVec 64) + 0xffffffffffffffe8#64 = 0#64 := by decide
    rw [h24, BitVec.add_zero]
  rw [BitVec.add_assoc, hsum, BitVec.add_assoc, h0]

private theorem read64_eq_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (GetTotalBalance.u64At_lt m a)]

private theorem u64At_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m1 (addr (a + off + j)) = m2 (addr (a + off + j))) →
      readLE m1 (a + off) n = readLE m2 (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hsub' := hsub (j + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub')
      simp only [readLE, byteAt, h0]
      rw [show a + off + 1 = a + (off + 1) from by omega, hrest]
  simpa [u64At] using hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem canRead8_of_within (m : Arm64.Memory) (base off : Nat)
    (h : ∀ p, Within base off p → m.canRead p 1 = true)
    (a : Nat) (hfit : Fits a 8) (hw : ∀ j < 8, Within base off (addr (a + j))) :
    m.canRead (addr a) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  exact h _ (hw j hj)

private theorem canWrite8_of_within (m : Arm64.Memory) (a : Nat)
    (h : ∀ p, Within a 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (hfit : Fits a 8) :
    m.canWrite (addr a) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact (h _ (addr_within_sub hfit (off := 0) (by omega) hj)).2

private theorem codeLoaded_write64_outside {prog : Arm64.Program} {base : BitVec 64} {mem : Arm64.Memory}
    {len : Nat} (hcl : prog.CodeLoaded mem) (hbase : prog.base = base) (hlen : prog.code.length = len)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat len p) :
    prog.CodeLoaded (mem.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  have hnot : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    unfold Within
    have hlen_lt : prog.base.toNat + i < 2 ^ 64 := by omega
    rw [← hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hlen_lt]
    rw [hlen] at hi
    exact ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨by rw [read8_write64_outside mem a hfit v _ hnot, hr],
    by rw [perm_write64, hp],
    isLazyFree_write64_false _ _ _ _ hl⟩

private theorem cmp_cs_flag (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  rw [BitVec.msb_eq_decide]
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsum]
  by_cases hle : y.toNat ≤ x.toNat <;> · simp [hle]; omega

private theorem cmp_hi_flag (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) =
      decide (y.toNat < x.toNat) := by
  have hc := cmp_cs_flag x y
  have hz : (AddWithCarry64 x (~~~y) true).2.z = decide (x.toNat = y.toNat) := by
    unfold AddWithCarry64
    dsimp only
    change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x.toNat = y.toNat)
    have hx := x.isLt
    have hy := y.isLt
    have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
    have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
      rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
    have hx65 : (x.setWidth 65).toNat = x.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
        1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65, show (1#65 : BitVec 65).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h0 : ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat = 0 := by rw [h]; rfl
      rw [BitVec.truncate, BitVec.toNat_setWidth, hsum] at h0
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate, BitVec.toNat_setWidth, hsum, h, show (0#64 : BitVec 64).toNat = 0 from rfl]
      have : 1 + (2 ^ 64 - 1 - y.toNat + y.toNat) = 2 ^ 64 := by omega
      rw [this, Nat.mod_self]
  rw [hc, hz]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem index_list_count_fits (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a)) :
    Fits (a.indices + indexListCountOffset) 8 := by
  unfold Fits at hfit ⊢; unfold indexListCountOffset indexListFixedOffset at *; omega

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  unfold Fits at hfit
  have hlt : a.state + off + j < 2 ^ 64 := by omega
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_indices_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    (off : Nat) (hoff : off + 8 ≤ indexListFixedOffset + 8 * indicesCount m a)
    (j : Nat) (hj : j < 8) :
    Within a.indices (indexListFixedOffset + 8 * indicesCount m a) (addr (a.indices + off + j)) := by
  unfold Fits at hfit
  have hlt : a.indices + off + j < 2 ^ 64 := by omega
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_validator_eff_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {vidx : Nat} (hvidx : vidx < validatorsCount m a) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a vidx + validatorEffectiveBalanceOffset + j)) := by
  unfold Fits at hfit
  have hmul : validatorMemBytes * vidx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
    calc validatorMemBytes * vidx + validatorMemBytes
        = validatorMemBytes * vidx + validatorMemBytes * 1 := by rw [Nat.mul_one]
      _ = validatorMemBytes * (vidx + 1) := by rw [← Nat.mul_add]
      _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hvidx
  have h128 : validatorMemBytes = 128 := rfl
  have hoff : validatorEffectiveBalanceOffset = 80 := rfl
  have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
  rw [h128] at hfit hmul
  have hlt : validatorAddr m a vidx + validatorEffectiveBalanceOffset + j < 2 ^ 64 := by
    unfold validatorAddr validatorAddrAt
    rw [← hvpo, h128, hoff]
    omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold validatorAddr validatorAddrAt
  rw [← hvpo, h128, hoff]
  omega

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

private theorem dwalk_step_nc {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (rest : DWalk prog mkEv 0 (prog.evalInst i s) f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, hnc, hnr]
  exact .step hrun hf (fun h => by simp [hnr] at h) (by rw [hd]; exact rest)

private theorem calls_append (e : Contract.Env) (l1 l2 : List Event) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  simp [calls, List.filterMap_append]

private theorem stackUse_append (e : Contract.Env) (l1 l2 : List Event)
    (h1 : stackUse e l1 = 0) : stackUse e (l1 ++ l2) = stackUse e l2 := by
  simp only [stackUse, List.map_append, List.foldl_append]
  change (List.map (fun ev => (e.state.sp - ev.low).toNat) l2).foldl max (stackUse e l1) = _
  rw [h1]

private theorem fetch_at (e : Env) (p : Preset) (mem : Arm64.Memory)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords p).toList)
    (hlod : e.prog.CodeLoaded mem) (k : Nat) (hk : k < (presetWords p).size) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode ((presetWords p)[k]'hk) := by
  rw [himg]
  exact fetch_word_at e.base (presetWords p) mem (himg ▸ hlod) ⟨k, hk⟩

/-! ### Instruction Step Lemmas -/

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = imm.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s =
      (s.writeReg64 (.gpr rd) (imm.setWidth 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, BitVec.shiftLeft_zero]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk16 (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm 16) s
    let oldVal := s.readReg64 (.gpr rd)
    let newVal := (oldVal &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = newVal ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm 16) s =
      (s.writeReg64 (.gpr rd)
        ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, Arm64.State.readReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt rn rm : BitVec 5) (hrt : rt ≠ 31#5)
    (ea : BitVec 64) (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [BitVec.shiftLeft_zero, hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5)
    (off ea : BitVec 64) (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_post (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (hrn : rn ≠ 31#5) (hne_tn : rt ≠ rn)
    (off ea : BitVec 64) (hea : s.readReg64 (.gpr rn) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.PostIndex (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    s'.readReg64 (.gpr rn) = ea + off ∧
    (∀ k : BitVec 5, k ≠ rt → k ≠ rn → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.PostIndex (.gpr rn) off) = (ea, some (.gpr rn, ea + off)) := by
    dsimp only [evalAddrMode]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.PostIndex (.gpr rn) off)) s =
      ((s.writeReg64 (.gpr rn) (ea + off)).writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact writeReg64_readReg64_same _ _ hrt _
  · rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne_tn.symm]
    exact writeReg64_readReg64_same _ _ hrn _
  · intro k hkt hkn
    rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hkt,
      writeReg64_readReg64_diff _ _ _ _ hkn]

private theorem step_add_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) (sh : Nat) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL sh) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) <<< (sh % 64)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL sh) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) <<< (sh % 64)))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Bool.false_eq_true, ite_false, addWithCarry64_false_res,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_sub_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsub : (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm12.zeroExtend 64)) true).1 =
      s.readReg64 (.gpr rn) - imm12.zeroExtend 64 := by
    unfold AddWithCarry64
    dsimp only
    apply BitVec.eq_of_toNat_eq
    have hx := (s.readReg64 (.gpr rn)).isLt
    have hy := (imm12.zeroExtend 64).isLt
    have hnot : (~~~(imm12.zeroExtend 64)).toNat = 2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat := BitVec.toNat_not
    have hy65 : ((~~~(imm12.zeroExtend 64)).setWidth 65).toNat = 2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat := by
      rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
    have hx65 : ((s.readReg64 (.gpr rn)).setWidth 65).toNat = (s.readReg64 (.gpr rn)).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hlt1 : 2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat < 2 ^ 65 := by omega
    have hlt2 : 1 + (2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat) < 2 ^ 65 := by omega
    rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, hy65, hx65,
      show (if true = true then 1#65 else 0#65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, BitVec.toNat_sub]
    by_cases hle : (imm12.zeroExtend 64).toNat ≤ (s.readReg64 (.gpr rn)).toNat
    · have hlt_diff : (s.readReg64 (.gpr rn)).toNat - (imm12.zeroExtend 64).toNat < 2 ^ 64 := by omega
      have h1 : (1 + (2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat)) =
          2 ^ 64 + ((s.readReg64 (.gpr rn)).toNat - (imm12.zeroExtend 64).toNat) := by omega
      have h2 : (2 ^ 64 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat) =
          2 ^ 64 + ((s.readReg64 (.gpr rn)).toNat - (imm12.zeroExtend 64).toNat) := by omega
      rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt hlt_diff, Nat.mod_eq_of_lt hlt_diff]
    · have h1 : (1 + (2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat)) =
          2 ^ 64 - (imm12.zeroExtend 64).toNat + (s.readReg64 (.gpr rn)).toNat := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  have heq : prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, Arm64.State.readReg, Arm64.State.writeReg]
    rw [hsub]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cmp_subs (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    let ps := (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = ps ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_csel_hi (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .HI) s
    let res := if (s.pstate.c && !s.pstate.z) then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = res ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .HI) s =
      (s.writeReg64 (.gpr rd)
        (if (s.pstate.c && !s.pstate.z) then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect, ConditionHolds,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr rt) == 0#64) = true
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_b (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.b off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.b off) s = s.setPC (s.pc + off) := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iRet s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ### Abstract Trace & Access Specification -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    ⟨false, addr (indexAddr a idx), 8⟩ ::
    ⟨false, addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset), 8⟩ ::
    loopAccesses m a (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
   ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
   ⟨false, addr (a.indices + indexListCountOffset), 8⟩] ++
    loopAccesses m a 0 (indicesCount m a) ++
    [⟨true, addr a.out, 8⟩]

private def loopSteps (rem : Nat) : Nat :=
  8 + 7 * rem

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false
  | 0, _, _, ha => by simp [loopAccesses] at ha
  | rem + 1, idx, acc, ha => by
    simp only [loopAccesses, List.mem_cons] at ha
    rcases ha with rfl | rfl | hrest
    · rfl
    · rfl
    · exact loopAccesses_writes_empty m a rem (idx + 1) acc hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc,
      idx + rem ≤ indicesCount m a →
      Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) →
      Fits a.indices (indexListFixedOffset + 8 * indicesCount m a) →
      (∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a) →
      acc ∈ loopAccesses m a idx rem →
      ∀ p ∈ DataAccess.addresses acc, spec.readable m a p := by
  intro rem
  induction rem with
  | zero => intro idx acc _ _ _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro idx acc hsum hfit_part hfit_ind hbounds ha p hp
    simp only [loopAccesses, List.mem_cons] at ha
    have hidx : idx < indicesCount m a := by omega
    rcases ha with rfl | rfl | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hoff : indexListFixedOffset + 8 * idx + 8 ≤ indexListFixedOffset + 8 * indicesCount m a := by omega
      have hfit_i : Fits (indexAddr a idx) 8 := by
        unfold Fits at hfit_ind ⊢; unfold indexAddr indexListFixedOffset at *; omega
      rw [addr_add_nat _ j (by unfold Fits at hfit_i; omega)]
      exact Or.inr (Or.inr (by
        simpa [indexAddr, Nat.add_assoc] using within_indices_field m a hfit_ind (indexListFixedOffset + 8 * idx) hoff j hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hv := hbounds idx hidx
      have hfit_v : Fits (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset) 8 := by
        unfold Fits at hfit_part ⊢
        have hmul : validatorMemBytes * indexAt m a idx + validatorMemBytes ≤
            validatorMemBytes * validatorsCount m a := by
          calc validatorMemBytes * indexAt m a idx + validatorMemBytes
              = validatorMemBytes * indexAt m a idx + validatorMemBytes * 1 := by rw [Nat.mul_one]
            _ = validatorMemBytes * (indexAt m a idx + 1) := by rw [← Nat.mul_add]
            _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hv
        unfold validatorAddr validatorAddrAt validatorMemBytes validatorEffectiveBalanceOffset at *
        have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
        rw [hvpo] at hfit_part; omega
      rw [addr_add_nat _ j (by unfold Fits at hfit_v; omega)]
      exact Or.inr (Or.inl (within_validator_eff_field m a hfit_part hv j hj))
    · exact ih (idx + 1) acc (by omega) hfit_part hfit_ind hbounds hrest p hp

/-! ### Tail & Loop Execution -/

private theorem tail_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (hnoOv : sumBalances m a < 2 ^ 64)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx7 : s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumBalances m a))
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 7 ∧
      evs.flatMap Event.accesses = [⟨true, addr a.out, 8⟩] ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  have hlen_code : e.prog.code.length = 4 * (presetWords a.preset).size := by
    rw [himg]; simpa [Array.length_toList] using ofWords_code_length e.base (presetWords a.preset).toList
  -- +7: movz x8, #0xca00
  have hf7 : e.prog.fetchMem s.mem s.pc = some iMovzEbi := by
    rw [hpc, fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset + 7)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt7 a.preset
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iMovzEbi s := ⟨_, rfl⟩
  have hs1_st := step_movz e.prog s 8#5 (by decide) 0xca00#16
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_x8_raw, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 8)) := by
    rw [hs1_pc_raw, hpc]; exact pc_step e.base (loopBase a.preset + 7)
  have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
  have hs1_x7 : s1.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumBalances m a) := by
    rw [hs1_reg 7#5 (by decide), hx7]
  -- +8: movk x8, #0x3b9a, lsl #16
  have hf8 : e.prog.fetchMem s1.mem s1.pc = some iMovkEbi := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 8)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt8 a.preset
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iMovkEbi s1 := ⟨_, rfl⟩
  have hs2_st := step_movk16 e.prog s1 8#5 (by decide) 0x3b9a#16
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x8_raw, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 9)) := by
    rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base (loopBase a.preset + 8)
  have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
  have hs2_x8 : s2.readReg64 (.gpr 8#5) = BitVec.ofNat 64 effectiveBalanceIncrement := by
    rw [hs2_x8_raw, hs1_x8_raw]
    unfold effectiveBalanceIncrement
    decide
  have hs2_x7 : s2.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumBalances m a) := by
    rw [hs2_reg 7#5 (by decide), hs1_x7]
  -- +9: cmp x7, x8
  have hf9 : e.prog.fetchMem s2.mem s2.pc = some iCmpEbi := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 9)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt9 a.preset
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iCmpEbi s2 := ⟨_, rfl⟩
  have hs3_st := step_cmp_subs e.prog s2 7#5 8#5
  rw [← hs3] at hs3_st
  obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, hs3_ps_raw, hs3_reg⟩ := hs3_st
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 10)) := by
    rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base (loopBase a.preset + 9)
  have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
  have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
  have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
  have hs3_x7 : s3.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumBalances m a) := by
    rw [hs3_reg 7#5, hs2_x7]
  have hs3_x8 : s3.readReg64 (.gpr 8#5) = BitVec.ofNat 64 effectiveBalanceIncrement := by
    rw [hs3_reg 8#5, hs2_x8]
  have hebi_lt : effectiveBalanceIncrement < 2 ^ 64 := by unfold effectiveBalanceIncrement; decide
  have hs3_hi : (s3.pstate.c && !s3.pstate.z) = decide (effectiveBalanceIncrement < sumBalances m a) := by
    rw [hs3_ps_raw, hs2_x7, hs2_x8, cmp_hi_flag, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hebi_lt, Nat.mod_eq_of_lt hnoOv]
  -- +10: csel x7, x7, x8, hi
  have hf10 : e.prog.fetchMem s3.mem s3.pc = some iCsel := by
    rw [hs3_mem, hs3_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 10)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt10 a.preset
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iCsel s3 := ⟨_, rfl⟩
  have hs4_st := step_csel_hi e.prog s3 7#5 7#5 8#5 (by decide)
  rw [← hs4] at hs4_st
  obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x7_raw, hs4_reg⟩ := hs4_st
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 11)) := by
    rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base (loopBase a.preset + 10)
  have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
  have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
  have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
  have hs4_x7 : s4.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (expectedTotalBalance m a) := by
    rw [hs4_x7_raw, hs3_hi, hs3_x7, hs3_x8]
    unfold expectedTotalBalance
    by_cases hgt : effectiveBalanceIncrement < sumBalances m a
    · simp [hgt, Nat.max_eq_right (Nat.le_of_lt hgt)]
    · simp [hgt, Nat.max_eq_left (Nat.not_lt.mp hgt)]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs4_reg 2#5 (by decide), hs3_reg 2#5, hs2_reg 2#5 (by decide), hs1_reg 2#5 (by decide), hx2]
  -- +11: str x7, [x2]
  have hf11 : e.prog.fetchMem s4.mem s4.pc = some iStrOut := by
    rw [hs4_mem, hs4_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 11)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt11 a.preset
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iStrOut s4 := ⟨_, rfl⟩
  have hs5_st := step_str_off e.prog s4 7#5 2#5 0#64 (addr a.out)
    (BitVec.ofNat 64 (expectedTotalBalance m a))
    (by rw [hs4_x2, BitVec.add_zero]) hs4_x7 (by rw [hs4_mem]; exact hcanW_out)
  rw [← hs5] at hs5_st
  obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, hs5_reg⟩ := hs5_st
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 12)) := by
    rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base (loopBase a.preset + 11)
  have hs5_mem : s5.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) := by
    rw [hs5_mem_raw, hs4_mem]
  have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
  have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
  have hcl5 : e.prog.CodeLoaded s5.mem := by
    rw [hs5_mem]
    refine codeLoaded_write64_outside hlod (by rw [himg]) hlen_code a.out _ hfit_out ?_
    intro p hp hw
    apply hdataApart p hp
    change Within e.base.toNat e.textBytes p
    rw [htb]
    simpa [Arm64.Program.ofWords, himg] using hw
  -- +12: mov x0, #0
  have hf12 : e.prog.fetchMem s5.mem s5.pc = some iRetMov0 := by
    rw [hs5_pc, fetch_at e a.preset s5.mem himg hcl5 (loopBase a.preset + 12)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt12 a.preset
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iRetMov0 s5 := ⟨_, rfl⟩
  have hs6_st := step_movz e.prog s5 0#5 (by decide) 0#16
  rw [← hs6] at hs6_st
  obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x0_raw, hs6_reg⟩ := hs6_st
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 13)) := by
    rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base (loopBase a.preset + 12)
  have hs6_mem : s6.mem = s5.mem := hs6_mem_raw
  have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
  have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
  have hcl6 : e.prog.CodeLoaded s6.mem := hs6_mem ▸ hcl5
  -- +13: ret
  have hf13 : e.prog.fetchMem s6.mem s6.pc = some iRet := by
    rw [hs6_pc, fetch_at e a.preset s6.mem himg hcl6 (loopBase a.preset + 13)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt13 a.preset
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet s6 := ⟨_, rfl⟩
  have hf_st := step_ret e.prog s6
  rw [← hf] at hf_st
  obtain ⟨hf_pc_raw, hf_mem_raw, hf_run_raw, hf_sp_raw, hf_reg⟩ := hf_st
  have hf_run : f.status = .Running := hf_run_raw.trans hs6_run
  have hf_mem : f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) :=
    hf_mem_raw.trans (hs6_mem.trans hs5_mem)
  have hf_sp : f.sp = e.state.sp := hf_sp_raw.trans hs6_sp
  have hreg_kept : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 7#5 → r ≠ 8#5 →
      f.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr0 hr7 hr8
    rw [hf_reg r, hs6_reg r hr0, hs5_reg r, hs4_reg r hr7, hs3_reg r, hs2_reg r hr8, hs1_reg r hr8]
  have hf_pc : f.pc = ret e := by
    rw [hf_pc_raw, ← hf_reg 30#5]; exact (hreg_kept 30#5 (by decide) (by decide) (by decide)).trans hx30
  have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : (BitVec.ofNat 5 k) ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have hne7 : (BitVec.ofNat 5 k) ≠ 7#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have hne8 : (BitVec.ofNat 5 k) ≠ 8#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    simpa [argReg] using (hreg_kept _ hne0 hne7 hne8).trans (hsaved k hk1 hk2)
  have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    simpa [argReg] using (hreg_kept 18#5 (by decide) (by decide) (by decide)).trans hx18
  have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by
    simpa [argReg] using (hf_reg 0#5).trans hs6_x0_raw
  -- Events & Walk
  have hev1 : e.mkEvent iMovzEbi s = ⟨s.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
  have hev2 : e.mkEvent iMovkEbi s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
  have hev3 : e.mkEvent iCmpEbi s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
  have hev4 : e.mkEvent iCsel s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
  have hev5 : e.mkEvent iStrOut s4 = ⟨s4.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]
    rw [hs4_sp, hs4_x2, BitVec.add_zero]
  have hev6 : e.mkEvent iRetMov0 s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
  have hev7 : e.mkEvent iRet s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
  have hwalk : DWalk e.prog e.mkEvent 0 s f
      [e.mkEvent iMovzEbi s, e.mkEvent iMovkEbi s1, e.mkEvent iCmpEbi s2,
       e.mkEvent iCsel s3, e.mkEvent iStrOut s4, e.mkEvent iRetMov0 s5, e.mkEvent iRet s6] := by
    apply dwalk_step_nc hrun hf7 rfl rfl; rw [← hs1]
    apply dwalk_step_nc hs1_run hf8 rfl rfl; rw [← hs2]
    apply dwalk_step_nc hs2_run hf9 rfl rfl; rw [← hs3]
    apply dwalk_step_nc hs3_run hf10 rfl rfl; rw [← hs4]
    apply dwalk_step_nc hs4_run hf11 rfl rfl; rw [← hs5]
    apply dwalk_step_nc hs5_run hf12 rfl rfl; rw [← hs6]
    rw [hf]; exact DWalk.last hs6_run hf13 rfl (by rw [← hf]; exact hf_run)
  refine ⟨f, _, hwalk, rfl, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
  · simp [hev1, hev2, hev3, hev4, hev5, hev6, hev7]
  · simp [calls, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
  · exact stackUse_eq_zero_of_sp e _ (by simp [hev1, hev2, hev3, hev4, hev5, hev6, hev7])

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hfit_ind : Fits a.indices (indexListFixedOffset + 8 * indicesCount m a))
    (hbounds : ∀ k, k < indicesCount m a → indexAt m a k < validatorsCount m a)
    (hnoOv : sumBalances m a < 2 ^ 64)
    (hfit_out : Fits a.out 8)
    (hcanR_part : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      e.state.mem.canRead p 1 = true)
    (hcanR_ind : ∀ p, Within a.indices (indexListFixedOffset + 8 * indicesCount m a) p →
      e.state.mem.canRead p 1 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem) :
    ∀ (rem idx acc : Nat) (s : Arm64.State),
      idx + rem = indicesCount m a →
      acc + sumBalancesRem m a idx rem 0 = sumBalances m a →
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) →
      s.mem = e.state.mem →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 2#5) = addr a.out →
      s.readReg64 (.gpr 3#5) = addr (a.state + validatorsPartOffset m a) →
      s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 6#5) = addr (indexAddr a idx) →
      s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (.gpr 30#5) = ret e →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        evs.flatMap Event.accesses = loopAccesses m a idx rem ++ [⟨true, addr a.out, 8⟩] ∧
        evs.length = loopSteps rem ∧
        calls e evs = [] ∧
        stackUse e evs = 0 ∧
        f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        f.readReg64 (argReg 0) = 0#64 := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s _ hacc hrun hpc hmem hsp hx2 hx3 hx5 hx6 hx7 hsaved hx18 hx30
    have hsum0 : sumBalancesRem m a idx 0 0 = 0 := rfl
    have hacc_eq : acc = sumBalances m a := by omega
    -- +0: cbz x5, +0x1c -> loopBase + 7
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzExit := by
      rw [hpc, show loopBase a.preset = loopBase a.preset + 0 from rfl,
        fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset + 0)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt0 a.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzExit s := ⟨_, rfl⟩
    have hs1_st := step_cbz e.prog s 5#5 0x1c#64
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_reg⟩ := hs1_st
    have hzero : (s.readReg64 (.gpr 5#5) == 0#64) = true := by rw [hx5]; decide
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)) := by
      simp only [hs1_pc_raw, hzero, ite_true, hpc]
      exact pc_jump e.base (loopBase a.preset) 7
    have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
    have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_reg 2#5, hx2]
    have hs1_x7 : s1.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (sumBalances m a) := by
      rw [hs1_reg 7#5, hx7, hacc_eq]
    have hs1_saved : ∀ k, 19 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; simpa [argReg] using (hs1_reg (BitVec.ofNat 5 k)).trans (hsaved k hk1 hk2)
    have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      simpa [argReg] using (hs1_reg 18#5).trans hx18
    have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e := (hs1_reg 30#5).trans hx30
    obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl,
      hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
      tail_eval e m a himg hmk htb hfit_out hdataApart hlod hnoOv s1 hs1_run hs1_pc hs1_mem hs1_sp
        hs1_x2 hs1_x7 hcanW_out hs1_saved hs1_x18 hs1_x30
    have hev0 : e.mkEvent iCbzExit s = ⟨s.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent iCbzExit s :: evs_tl) := by
      apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]; exact hwalk_tl
    refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
    · simp [loopAccesses, hev0, hacc_tl]
    · simp [loopSteps, hlen_tl]
    · change calls e ([e.mkEvent iCbzExit s] ++ evs_tl) = []
      rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0]
    · change stackUse e ([e.mkEvent iCbzExit s] ++ evs_tl) = 0
      rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by simp [hev0]))]
      exact hstack_tl
  | succ rem ih =>
    intro idx acc s hidx_sum hacc hrun hpc hmem hsp hx2 hx3 hx5 hx6 hx7 hsaved hx18 hx30
    have hidx_cnt : idx < indicesCount m a := by omega
    have hvidx : indexAt m a idx < validatorsCount m a := hbounds idx hidx_cnt
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      unfold Fits at hfit_ind; unfold indexListFixedOffset at hfit_ind; omega
    have hrem_ne : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at this
      change rem + 1 = 0 at this
      omega
    have hfit_i : Fits (indexAddr a idx) 8 := by
      unfold Fits at hfit_ind ⊢; unfold indexAddr indexListFixedOffset at *; omega
    have hcan_i : e.state.mem.canRead (addr (indexAddr a idx)) 8 = true := by
      apply canRead8_of_within e.state.mem a.indices (indexListFixedOffset + 8 * indicesCount m a) hcanR_ind _ hfit_i
      intro j hj
      have hoff : indexListFixedOffset + 8 * idx + 8 ≤ indexListFixedOffset + 8 * indicesCount m a := by omega
      simpa [indexAddr, Nat.add_assoc] using within_indices_field m a hfit_ind (indexListFixedOffset + 8 * idx) hoff j hj
    -- +0: cbz x5, +0x1c (not taken)
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzExit := by
      rw [hpc, show loopBase a.preset = loopBase a.preset + 0 from rfl,
        fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset + 0)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt0 a.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzExit s := ⟨_, rfl⟩
    have hs1_st := step_cbz e.prog s 5#5 0x1c#64
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_reg⟩ := hs1_st
    have hnz : (s.readReg64 (.gpr 5#5) == 0#64) = false := by
      rw [hx5]; simp [hrem_ne]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 1)) := by
      simp only [hs1_pc_raw, hnz, Bool.false_eq_true, ite_false, hpc]
      exact pc_step e.base (loopBase a.preset + 0)
    have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
    have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
    have hs1_x6 : s1.readReg64 (.gpr 6#5) = addr (indexAddr a idx) := by rw [hs1_reg 6#5, hx6]
    -- +1: ldr x8, [x6], #8
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iLdrIdx := by
      rw [hs1_mem, hs1_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 1)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt1 a.preset
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrIdx s1 := ⟨_, rfl⟩
    have hs2_st := step_ldr_post e.prog s1 8#5 6#5 (by decide) (by decide) (by decide) 8#64
      (addr (indexAddr a idx)) hs1_x6 (by rw [hs1_mem]; exact hcan_i)
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x8_raw, hs2_x6_raw, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 2)) := by
      rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base (loopBase a.preset + 1)
    have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
    have hs2_x8 : s2.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (indexAt m a idx) := by
      rw [hs2_x8_raw, hs1_mem]
      exact read64_eq_u64At e.state.mem m hmem0 _
    have hs2_x6 : s2.readReg64 (.gpr 6#5) = addr (indexAddr a (idx + 1)) := by
      rw [hs2_x6_raw]
      unfold addr indexAddr
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      congr 1
    have hs2_x3 : s2.readReg64 (.gpr 3#5) = addr (a.state + validatorsPartOffset m a) := by
      rw [hs2_reg 3#5 (by decide) (by decide), hs1_reg 3#5, hx3]
    -- +2: add x8, x3, x8, lsl #7
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iAddVal := by
      rw [hs2_mem, hs2_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 2)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt2 a.preset
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iAddVal s2 := ⟨_, rfl⟩
    have hs3_st := step_add_shift e.prog s2 8#5 3#5 8#5 (by decide) 7
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x8_raw, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 3)) := by
      rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base (loopBase a.preset + 2)
    have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
    have hs3_x8 : s3.readReg64 (.gpr 8#5) = addr (validatorAddr m a (indexAt m a idx)) := by
      rw [hs3_x8_raw, hs2_x3, hs2_x8]
      have hidx_lt : indexAt m a idx < 2 ^ 64 := GetTotalBalance.u64At_lt m (indexAddr a idx)
      have hshift : BitVec.ofNat 64 (indexAt m a idx) <<< (7 % 64) =
          BitVec.ofNat 64 (128 * indexAt m a idx) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (7 % 64 : Nat) = 7 from rfl, BitVec.toNat_shiftLeft,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt, Nat.shiftLeft_eq]
        have h128 : 2 ^ 7 = 128 := by decide
        rw [h128, Nat.mul_comm]
      rw [hshift]
      unfold addr validatorAddr validatorAddrAt
      rw [← BitVec.ofNat_add]
      rfl
    -- +3: ldr x8, [x8, #0x50]
    have hfit_v : Fits (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset) 8 := by
      unfold Fits at hfit_part ⊢
      have hmul : validatorMemBytes * indexAt m a idx + validatorMemBytes ≤
          validatorMemBytes * validatorsCount m a := by
        calc validatorMemBytes * indexAt m a idx + validatorMemBytes
            = validatorMemBytes * indexAt m a idx + validatorMemBytes * 1 := by rw [Nat.mul_one]
          _ = validatorMemBytes * (indexAt m a idx + 1) := by rw [← Nat.mul_add]
          _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hvidx
      unfold validatorAddr validatorAddrAt validatorMemBytes validatorEffectiveBalanceOffset at *
      have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
      rw [hvpo] at hfit_part; omega
    have hea3 : s3.readReg64 (.gpr 8#5) + 0x50#64 =
        addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset) := by
      rw [hs3_x8, show (0x50#64 : BitVec 64) = BitVec.ofNat 64 validatorEffectiveBalanceOffset from rfl]
      exact addr_add_nat _ _ (by unfold Fits at hfit_v; omega)
    have hcan_v : e.state.mem.canRead
        (addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset)) 8 = true := by
      apply canRead8_of_within e.state.mem (a.state + validatorsPartOffset m a)
        (validatorMemBytes * validatorsCount m a) hcanR_part _ hfit_v
      intro j hj
      exact within_validator_eff_field m a hfit_part hvidx j hj
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some iLdrEff := by
      rw [hs3_mem, hs3_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 3)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt3 a.preset
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iLdrEff s3 := ⟨_, rfl⟩
    have hs4_st := step_ldr_off e.prog s3 8#5 8#5 (by decide) 0x50#64 _ hea3 (by rw [hs3_mem]; exact hcan_v)
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x8_raw, hs4_reg⟩ := hs4_st
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 4)) := by
      rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base (loopBase a.preset + 3)
    have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
    have hs4_x8 : s4.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (validatorEffectiveBalance m a (indexAt m a idx)) := by
      rw [hs4_x8_raw, hs3_mem]
      exact read64_eq_u64At e.state.mem m hmem0 _
    have hs4_x7 : s4.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc := by
      rw [hs4_reg 7#5 (by decide), hs3_reg 7#5 (by decide), hs2_reg 7#5 (by decide) (by decide),
        hs1_reg 7#5, hx7]
    -- +4: add x7, x7, x8
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some iAddAcc := by
      rw [hs4_mem, hs4_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 4)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt4 a.preset
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAddAcc s4 := ⟨_, rfl⟩
    have hs5_st := step_add_shift e.prog s4 7#5 7#5 8#5 (by decide) 0
    rw [← hs5] at hs5_st
    obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x7_raw, hs5_reg⟩ := hs5_st
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 5)) := by
      rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base (loopBase a.preset + 4)
    have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
    have hs5_x7 : s5.readReg64 (.gpr 7#5) =
        BitVec.ofNat 64 (acc + validatorEffectiveBalance m a (indexAt m a idx)) := by
      rw [hs5_x7_raw, show (0 % 64 : Nat) = 0 from rfl, BitVec.shiftLeft_zero, hs4_x7, hs4_x8,
        ← BitVec.ofNat_add]
    have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by
      rw [hs5_reg 5#5 (by decide), hs4_reg 5#5 (by decide), hs3_reg 5#5 (by decide),
        hs2_reg 5#5 (by decide) (by decide), hs1_reg 5#5, hx5]
    -- +5: sub x5, x5, #1
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some iSubRem := by
      rw [hs5_mem, hs5_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 5)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt5 a.preset
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iSubRem s5 := ⟨_, rfl⟩
    have hs6_st := step_sub_imm e.prog s5 5#5 5#5 (by decide) 1#12
    rw [← hs6] at hs6_st
    obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x5_raw, hs6_reg⟩ := hs6_st
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 6)) := by
      rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base (loopBase a.preset + 5)
    have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
    have hs6_x5 : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
      have hadd : BitVec.ofNat 64 (rem + 1) = BitVec.ofNat 64 rem + 1#64 := by
        rw [← BitVec.ofNat_add]
      rw [hs6_x5_raw, hs5_x5, hadd, show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl,
        BitVec.add_sub_cancel]
    -- +6: b -0x18 -> loopBase
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some iLoopB := by
      rw [hs6_mem, hs6_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 6)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt6 a.preset
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iLoopB s6 := ⟨_, rfl⟩
    have hs7_st := step_b e.prog s6 0xffffffffffffffe8#64
    rw [← hs7] at hs7_st
    obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_reg⟩ := hs7_st
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
      rw [hs7_pc_raw, hs6_pc]; exact pc_back_jump e.base (loopBase a.preset)
    have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
    have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
    have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
    have hs7_keep : ∀ k : BitVec 5, k ≠ 5#5 → k ≠ 6#5 → k ≠ 7#5 → k ≠ 8#5 →
        s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k hk5 hk6 hk7 hk8
      rw [hs7_reg k, hs6_reg k hk5, hs5_reg k hk7, hs4_reg k hk8, hs3_reg k hk8,
        hs2_reg k hk8 hk6, hs1_reg k]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.out :=
      (hs7_keep 2#5 (by decide) (by decide) (by decide) (by decide)).trans hx2
    have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr (a.state + validatorsPartOffset m a) :=
      (hs7_keep 3#5 (by decide) (by decide) (by decide) (by decide)).trans hx3
    have hs7_x5 : s7.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by rw [hs7_reg 5#5, hs6_x5]
    have hs7_x6 : s7.readReg64 (.gpr 6#5) = addr (indexAddr a (idx + 1)) := by
      rw [hs7_reg 6#5, hs6_reg 6#5 (by decide), hs5_reg 6#5 (by decide),
        hs4_reg 6#5 (by decide), hs3_reg 6#5 (by decide), hs2_x6]
    have hs7_x7 : s7.readReg64 (.gpr 7#5) =
        BitVec.ofNat 64 (acc + validatorEffectiveBalance m a (indexAt m a idx)) := by
      rw [hs7_reg 7#5, hs6_reg 7#5 (by decide), hs5_x7]
    have hs7_saved : ∀ k, 19 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      have hk6 : BitVec.ofNat 5 k ≠ 6#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      have hk7 : BitVec.ofNat 5 k ≠ 7#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      have hk8 : BitVec.ofNat 5 k ≠ 8#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      simpa [argReg] using (hs7_keep _ hk5 hk6 hk7 hk8).trans (hsaved k hk1 hk2)
    have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      simpa [argReg] using (hs7_keep 18#5 (by decide) (by decide) (by decide) (by decide)).trans hx18
    have hs7_x30 : s7.readReg64 (.gpr 30#5) = ret e :=
      (hs7_keep 30#5 (by decide) (by decide) (by decide) (by decide)).trans hx30
    have hacc_next : acc + validatorEffectiveBalance m a (indexAt m a idx) +
        sumBalancesRem m a (idx + 1) rem 0 = sumBalances m a := by
      have hsr : sumBalancesRem m a idx (rem + 1) 0 =
          validatorEffectiveBalance m a (indexAt m a idx) + sumBalancesRem m a (idx + 1) rem 0 := by
        simp only [sumBalancesRem, Nat.zero_add]
        exact sumBalancesRem_acc m a rem (idx + 1) _
      omega
    obtain ⟨f, evs_tl, hwalk_tl, hacc_tl, hlen_tl, hcalls_tl, hstack_tl,
      hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
      ih (idx + 1) (acc + validatorEffectiveBalance m a (indexAt m a idx)) s7
        (by omega) hacc_next hs7_run hs7_pc hs7_mem hs7_sp hs7_x2 hs7_x3 hs7_x5 hs7_x6 hs7_x7
        hs7_saved hs7_x18 hs7_x30
    have hev0 : e.mkEvent iCbzExit s = ⟨s.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hev1 : e.mkEvent iLdrIdx s1 = ⟨s1.pc, e.state.sp, [⟨false, addr (indexAddr a idx), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs1_sp, hs1_x6]
    have hev2 : e.mkEvent iAddVal s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
    have hev3 : e.mkEvent iLdrEff s3 = ⟨s3.pc, e.state.sp,
        [⟨false, addr (validatorAddr m a (indexAt m a idx) + validatorEffectiveBalanceOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs3_sp, hea3]
    have hev4 : e.mkEvent iAddAcc s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
    have hev5 : e.mkEvent iSubRem s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
    have hev6 : e.mkEvent iLoopB s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
    have hwalk : DWalk e.prog e.mkEvent 0 s f
        (e.mkEvent iCbzExit s :: e.mkEvent iLdrIdx s1 :: e.mkEvent iAddVal s2 ::
         e.mkEvent iLdrEff s3 :: e.mkEvent iAddAcc s4 :: e.mkEvent iSubRem s5 ::
         e.mkEvent iLoopB s6 :: evs_tl) := by
      apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
      apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
      apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
      apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
      apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
      apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
      apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]
      exact hwalk_tl
    refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
    · simp [loopAccesses, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hacc_tl]
    · simp [loopSteps, hlen_tl]; omega
    · change calls e ([e.mkEvent iCbzExit s, e.mkEvent iLdrIdx s1, e.mkEvent iAddVal s2,
          e.mkEvent iLdrEff s3, e.mkEvent iAddAcc s4, e.mkEvent iSubRem s5,
          e.mkEvent iLoopB s6] ++ evs_tl) = []
      rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
    · change stackUse e ([e.mkEvent iCbzExit s, e.mkEvent iLdrIdx s1, e.mkEvent iAddVal s2,
          e.mkEvent iLdrEff s3, e.mkEvent iAddAcc s4, e.mkEvent iSubRem s5,
          e.mkEvent iLoopB s6] ++ evs_tl) = 0
      rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6]))]
      exact hstack_tl

/-! ### Full Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = loopBase a.preset + loopSteps (indicesCount m a) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  have hent_orig := hent
  rcases hent with ⟨hstate_al, hstate_fit, hpart_al, hpart_ge, hfit_part,
    hind_al, hfit_ind, hbounds, hnodup, hnoOv, hout_al, hfit_out, hdisj_st, hdisj_part, hdisj_ind⟩
  rcases hadm with ⟨⟨_, hadm⟩, ⟨v, hv, hp, himg, htb, hmk, hentry0⟩⟩
  rw [variantWords_eq_presetWords hv hp] at himg htb
  have hmem0 : ∀ p, e.state.mem.read8 p = m p := hadm.memory
  have hrun0 : e.state.status = .Running := hadm.running
  have hpc0 : e.state.pc = e.base := by rw [hadm.pc, hentry0, BitVec.add_zero]
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h0 := hadm.argRegs 0 (by simp [argsList, GetTotalBalance.argsList])
    simpa [argsList, GetTotalBalance.argsList, argReg, addr] using h0
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.indices := by
    have h1 := hadm.argRegs 1 (by simp [argsList, GetTotalBalance.argsList])
    simpa [argsList, GetTotalBalance.argsList, argReg, addr] using h1
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    have h2 := hadm.argRegs 2 (by simp [argsList, GetTotalBalance.argsList])
    simpa [argsList, GetTotalBalance.argsList, argReg, addr] using h2
  have hlod : e.prog.CodeLoaded e.state.mem := hadm.loaded
  have hcanR_state : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → e.state.mem.canRead p 1 = true :=
    fun p hp => hadm.readPerm p (Or.inl hp)
  have hcanR_part : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      e.state.mem.canRead p 1 = true :=
    fun p hp => hadm.readPerm p (Or.inr (Or.inl hp))
  have hcanR_ind : ∀ p, Within a.indices (indexListFixedOffset + 8 * indicesCount m a) p →
      e.state.mem.canRead p 1 = true :=
    fun p hp => hadm.readPerm p (Or.inr (Or.inr hp))
  have hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_within e.state.mem a.out (fun p hp => hadm.writePerm p hp) hfit_out
  have hfit_ptr : Fits (a.state + validatorsOffset a.preset) 8 := by
    unfold Fits at hstate_fit ⊢; have := validators_offset_fits a.preset; omega
  have hfit_cnt : Fits (a.state + validatorsCountOffset a.preset) 8 := by
    unfold Fits at hstate_fit ⊢; have := validators_count_offset_fits a.preset; omega
  have hfit_ic : Fits (a.indices + indexListCountOffset) 8 := index_list_count_fits m a hfit_ind
  have hcan_ptr : e.state.mem.canRead (addr (a.state + validatorsOffset a.preset)) 8 = true :=
    canRead8_of_within e.state.mem a.state (beaconStateMinBytes a.preset) hcanR_state _ hfit_ptr
      (fun j hj => within_state_field a hstate_fit _ (validators_offset_fits a.preset) j hj)
  have hcan_cnt : e.state.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canRead8_of_within e.state.mem a.state (beaconStateMinBytes a.preset) hcanR_state _ hfit_cnt
      (fun j hj => within_state_field a hstate_fit _ (validators_count_offset_fits a.preset) j hj)
  have hcan_ic : e.state.mem.canRead (addr (a.indices + indexListCountOffset)) 8 = true :=
    canRead8_of_within e.state.mem a.indices (indexListFixedOffset + 8 * indicesCount m a) hcanR_ind _ hfit_ic
      (fun j hj => within_indices_field m a hfit_ind indexListCountOffset (by unfold indexListCountOffset indexListFixedOffset; omega) j hj)
  have hdataApart : ∀ p, spec.writable m a p → ¬image e p := hadm.dataApart
  -- Prologue dispatch on preset
  have hpre : ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = loopBase a.preset + loopSteps (indicesCount m a) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a)) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
    cases hp : a.preset
    · -- Mainnet prologue (10 instructions)
      have hp0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hpc0]; simp
      -- 0: movz x16, #0x128
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some imMovzOff := by
        rw [hp0, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 0 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m0
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst imMovzOff e.state := ⟨_, rfl⟩
      have hs1_st := step_movz e.prog e.state 16#5 (by decide) 0x128#16
      rw [← hs1] at hs1_st
      obtain ⟨hs1_pc_raw, hs1_mem, hs1_run_raw, hs1_sp, _, hs1_x16_raw, hs1_reg⟩ := hs1_st
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc_raw, hpc0]
      have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
      -- 1: movk x16, #0x8, lsl #16
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some imMovk := by
        rw [hs1_mem, hs1_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 1 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m1
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst imMovk s1 := ⟨_, rfl⟩
      have hs2_st := step_movk16 e.prog s1 16#5 (by decide) 0x8#16
      rw [← hs2] at hs2_st
      obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x16_raw, hs2_reg⟩ := hs2_st
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
      have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
        rw [hs2_x16_raw, hs1_x16_raw]; unfold validatorsOffset; decide
      have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
      -- 2: ldr x3, [x0, x16]
      have hea2 : s2.readReg64 (.gpr 0#5) + s2.readReg64 (.gpr 16#5) =
          addr (a.state + validatorsOffset .mainnet) := by
        rw [hs2_x0, hs2_x16]; exact addr_add_nat _ _ (by unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega)
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some imLdrPtr := by
        rw [hs2_mem, hs2_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 2 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m2
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imLdrPtr s2 := ⟨_, rfl⟩
      have hs3_st := step_ldr_reg e.prog s2 3#5 0#5 16#5 (by decide) _ hea2 (by rw [hs2_mem, ← hp]; exact hcan_ptr)
      rw [← hs3] at hs3_st
      obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x3_raw, hs3_reg⟩ := hs3_st
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
      have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hs3_x3_raw, hs2_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 3: movz x16, #0x130
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some imMovzCnt := by
        rw [hs3_mem, hs3_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 3 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m3
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imMovzCnt s3 := ⟨_, rfl⟩
      have hs4_st := step_movz e.prog s3 16#5 (by decide) 0x130#16
      rw [← hs4] at hs4_st
      obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x16_raw, hs4_reg⟩ := hs4_st
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
      -- 4: movk x16, #0x8, lsl #16
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some imMovk := by
        rw [hs4_mem, hs4_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 4 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imMovk s4 := ⟨_, rfl⟩
      have hs5_st := step_movk16 e.prog s4 16#5 (by decide) 0x8#16
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x16_raw, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
        rw [hs5_x16_raw, hs4_x16_raw]; unfold validatorsCountOffset validatorsOffset; decide
      have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs5_reg 0#5 (by decide), hs4_reg 0#5 (by decide), hs3_reg 0#5 (by decide), hs2_x0]
      -- 5: ldr x4, [x0, x16]
      have hea5 : s5.readReg64 (.gpr 0#5) + s5.readReg64 (.gpr 16#5) =
          addr (a.state + validatorsCountOffset .mainnet) := by
        rw [hs5_x0, hs5_x16]; exact addr_add_nat _ _ (by unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega)
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some imLdrCnt := by
        rw [hs5_mem, hs5_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 5 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imLdrCnt s5 := ⟨_, rfl⟩
      have hs6_st := step_ldr_reg e.prog s5 4#5 0#5 16#5 (by decide) _ hea5 (by rw [hs5_mem, ← hp]; exact hcan_cnt)
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, _, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base 5
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      -- 6: add x3, x0, x3
      have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.state := by rw [hs6_reg 0#5 (by decide), hs5_x0]
      have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hs6_reg 3#5 (by decide), hs5_reg 3#5 (by decide), hs4_reg 3#5 (by decide), hs3_x3]
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some iAddBase := by
        rw [hs6_mem, hs6_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 6 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m6
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iAddBase s6 := ⟨_, rfl⟩
      have hs7_st := step_add_shift e.prog s6 3#5 0#5 3#5 (by decide) 0
      rw [← hs7] at hs7_st
      obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_x3_raw, hs7_reg⟩ := hs7_st
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc_raw, hs6_pc]; exact pc_step e.base 6
      have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
      have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
      have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
      have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr (a.state + validatorsPartOffset m a) := by
        rw [hs7_x3_raw, BitVec.shiftLeft_zero, hs6_x0, hs6_x3]
        unfold addr; rw [← BitVec.ofNat_add]
      have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.indices := by
        rw [hs7_reg 1#5 (by decide), hs6_reg 1#5 (by decide), hs5_reg 1#5 (by decide),
          hs4_reg 1#5 (by decide), hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide), hs1_reg 1#5 (by decide), hx1]
      -- 7: ldr x5, [x1, #0x10]
      have hea7 : s7.readReg64 (.gpr 1#5) + 0x10#64 = addr (a.indices + indexListCountOffset) := by
        rw [hs7_x1, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 indexListCountOffset from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_ic; omega)
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some iLdrIndCnt := by
        rw [hs7_mem, hs7_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 7 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m7
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iLdrIndCnt s7 := ⟨_, rfl⟩
      have hs8_st := step_ldr_off e.prog s7 5#5 1#5 (by decide) 0x10#64 _ hea7 (by rw [hs7_mem]; exact hcan_ic)
      rw [← hs8] at hs8_st
      obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x5_raw, hs8_reg⟩ := hs8_st
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base 7
      have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
      have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
      have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
      have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (indicesCount m a) := by
        rw [hs8_x5_raw, hs7_mem]; exact read64_eq_u64At e.state.mem m hmem0 _
      have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.indices := by rw [hs8_reg 1#5 (by decide), hs7_x1]
      -- 8: add x6, x1, #0x18
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some iAddIndBase := by
        rw [hs8_mem, hs8_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 8 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m8
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iAddIndBase s8 := ⟨_, rfl⟩
      have hs9_st := step_add_imm e.prog s8 6#5 1#5 (by decide) 0x18#12
      rw [← hs9] at hs9_st
      obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_x6_raw, hs9_reg⟩ := hs9_st
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc_raw, hs8_pc]; exact pc_step e.base 8
      have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
      have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
      have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
      have hs9_x6 : s9.readReg64 (.gpr 6#5) = addr (indexAddr a 0) := by
        rw [hs9_x6_raw, hs8_x1]
        unfold indexAddr indexListFixedOffset addr
        rw [Nat.mul_zero, Nat.add_zero, show (0x18#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add]
      -- 9: movz x7, #0
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some iMovZeroAcc := by
        rw [hs9_mem, hs9_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 9 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m9
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iMovZeroAcc s9 := ⟨_, rfl⟩
      have hs10_st := step_movz e.prog s9 7#5 (by decide) 0#16
      rw [← hs10] at hs10_st
      obtain ⟨hs10_pc_raw, hs10_mem_raw, hs10_run_raw, hs10_sp_raw, _, hs10_x7_raw, hs10_reg⟩ := hs10_st
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs10_pc_raw, hs9_pc, hp]; exact pc_step e.base 9
      have hs10_mem : s10.mem = e.state.mem := hs10_mem_raw.trans hs9_mem
      have hs10_run : s10.status = .Running := hs10_run_raw.trans hs9_run
      have hs10_sp : s10.sp = e.state.sp := hs10_sp_raw.trans hs9_sp
      have hs10_other : ∀ k : BitVec 5, k ≠ 3#5 → k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 → k ≠ 7#5 → k ≠ 16#5 →
          s10.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
        intro k hk3 hk4 hk5 hk6 hk7 hk16
        rw [hs10_reg k hk7, hs9_reg k hk6, hs8_reg k hk5, hs7_reg k hk3, hs6_reg k hk4,
          hs5_reg k hk16, hs4_reg k hk16, hs3_reg k hk3, hs2_reg k hk16, hs1_reg k hk16]
      have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr a.out :=
        (hs10_other 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2
      have hs10_x3 : s10.readReg64 (.gpr 3#5) = addr (a.state + validatorsPartOffset m a) := by
        rw [hs10_reg 3#5 (by decide), hs9_reg 3#5 (by decide), hs8_reg 3#5 (by decide), hs7_x3]
      have hs10_x5 : s10.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (indicesCount m a) := by
        rw [hs10_reg 5#5 (by decide), hs9_reg 5#5 (by decide), hs8_x5]
      have hs10_x6 : s10.readReg64 (.gpr 6#5) = addr (indexAddr a 0) := by
        rw [hs10_reg 6#5 (by decide), hs9_x6]
      have hs10_x7 : s10.readReg64 (.gpr 7#5) = BitVec.ofNat 64 0 := by rw [hs10_x7_raw]; rfl
      have hs10_saved : ∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : ∀ c ∈ ([3, 4, 5, 6, 7, 16] : List Nat), BitVec.ofNat 5 k ≠ BitVec.ofNat 5 c := by
          intro c hc heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)] at this
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        exact hs10_other (BitVec.ofNat 5 k)
          (hne 3 (by simp)) (hne 4 (by simp)) (hne 5 (by simp))
          (hne 6 (by simp)) (hne 7 (by simp)) (hne 16 (by simp))
      have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        hs10_other 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hs10_x30 : s10.readReg64 (.gpr 30#5) = ret e :=
        hs10_other 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨f, evs_lp, hwalk_lp, hacc_lp, hlen_lp, hcalls_lp, hstack_lp,
        hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
        loop_eval e m a himg hmk htb hmem0 hfit_part hfit_ind hbounds hnoOv hfit_out
          hcanR_part hcanR_ind hcanW_out hdataApart hlod
          (indicesCount m a) 0 0 s10 (Nat.zero_add _) (Nat.zero_add _)
          hs10_run hs10_pc hs10_mem hs10_sp hs10_x2 hs10_x3 hs10_x5 hs10_x6 hs10_x7
          hs10_saved hs10_x18 hs10_x30
      have hev0 : e.mkEvent imMovzOff e.state = ⟨e.state.pc, e.state.sp, [], none⟩ := by rw [hmk]; rfl
      have hev1 : e.mkEvent imMovk s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
      have hev2 : e.mkEvent imLdrPtr s2 = ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + validatorsOffset .mainnet), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]
        rw [BitVec.shiftLeft_zero, hs2_sp, hea2]
      have hev3 : e.mkEvent imMovzCnt s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
      have hev4 : e.mkEvent imMovk s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev5 : e.mkEvent imLdrCnt s5 = ⟨s5.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset .mainnet), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]
        rw [BitVec.shiftLeft_zero, hs5_sp, hea5]
      have hev6 : e.mkEvent iAddBase s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      have hev7 : e.mkEvent iLdrIndCnt s7 = ⟨s7.pc, e.state.sp, [⟨false, addr (a.indices + indexListCountOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs7_sp, hea7]
      have hev8 : e.mkEvent iAddIndBase s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
      have hev9 : e.mkEvent iMovZeroAcc s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs9_sp]
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f
          (e.mkEvent imMovzOff e.state :: e.mkEvent imMovk s1 :: e.mkEvent imLdrPtr s2 ::
           e.mkEvent imMovzCnt s3 :: e.mkEvent imMovk s4 :: e.mkEvent imLdrCnt s5 ::
           e.mkEvent iAddBase s6 :: e.mkEvent iLdrIndCnt s7 :: e.mkEvent iAddIndBase s8 ::
           e.mkEvent iMovZeroAcc s9 :: evs_lp) := by
        apply dwalk_step_nc hrun0 hf0 rfl rfl; rw [← hs1]
        apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
        apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
        apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
        apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
        apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
        apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]
        apply dwalk_step_nc hs7_run hf7 rfl rfl; rw [← hs8]
        apply dwalk_step_nc hs8_run hf8 rfl rfl; rw [← hs9]
        apply dwalk_step_nc hs9_run hf9 rfl rfl; rw [← hs10]
        exact hwalk_lp
      refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
      · simp [fullAccesses, hp, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hacc_lp]
      · simp only [List.length_cons, hlen_lp, loopBase]; omega
      · change calls e ([e.mkEvent imMovzOff e.state, e.mkEvent imMovk s1, e.mkEvent imLdrPtr s2,
            e.mkEvent imMovzCnt s3, e.mkEvent imMovk s4, e.mkEvent imLdrCnt s5,
            e.mkEvent iAddBase s6, e.mkEvent iLdrIndCnt s7, e.mkEvent iAddIndBase s8,
            e.mkEvent iMovZeroAcc s9] ++ evs_lp) = []
        rw [calls_append, hcalls_lp, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
      · change stackUse e ([e.mkEvent imMovzOff e.state, e.mkEvent imMovk s1, e.mkEvent imLdrPtr s2,
            e.mkEvent imMovzCnt s3, e.mkEvent imMovk s4, e.mkEvent imLdrCnt s5,
            e.mkEvent iAddBase s6, e.mkEvent iLdrIndCnt s7, e.mkEvent iAddIndBase s8,
            e.mkEvent iMovZeroAcc s9] ++ evs_lp) = 0
        rw [stackUse_append e _ evs_lp (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]))]
        exact hstack_lp
    · -- Minimal prologue (6 instructions)
      have hp0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hpc0]; simp
      -- 0: ldr x3, [x0, #0x1128]
      have hea0 : e.state.readReg64 (.gpr 0#5) + 0x1128#64 = addr (a.state + validatorsOffset .minimal) := by
        rw [hx0, show (0x1128#64 : BitVec 64) = BitVec.ofNat 64 (validatorsOffset .minimal) from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega)
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some inLdrPtr := by
        rw [hp0, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 0 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n0
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst inLdrPtr e.state := ⟨_, rfl⟩
      have hs1_st := step_ldr_off e.prog e.state 3#5 0#5 (by decide) 0x1128#64 _ hea0 (by rw [← hp]; exact hcan_ptr)
      rw [← hs1] at hs1_st
      obtain ⟨hs1_pc_raw, hs1_mem, hs1_run_raw, hs1_sp, _, hs1_x3_raw, hs1_reg⟩ := hs1_st
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc_raw, hpc0]
      have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
      have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hs1_x3_raw, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 1: ldr x4, [x0, #0x1130]
      have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := by rw [hs1_reg 0#5 (by decide), hx0]
      have hea1 : s1.readReg64 (.gpr 0#5) + 0x1130#64 = addr (a.state + validatorsCountOffset .minimal) := by
        rw [hs1_x0, show (0x1130#64 : BitVec 64) = BitVec.ofNat 64 (validatorsCountOffset .minimal) from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega)
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some inLdrCnt := by
        rw [hs1_mem, hs1_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 1 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n1
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst inLdrCnt s1 := ⟨_, rfl⟩
      have hs2_st := step_ldr_off e.prog s1 4#5 0#5 (by decide) 0x1130#64 _ hea1 (by rw [hs1_mem, ← hp]; exact hcan_cnt)
      rw [← hs2] at hs2_st
      obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, _, hs2_reg⟩ := hs2_st
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
      -- 2: add x3, x0, x3
      have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by rw [hs2_reg 0#5 (by decide), hs1_x0]
      have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hs2_reg 3#5 (by decide), hs1_x3]
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some iAddBase := by
        rw [hs2_mem, hs2_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 2 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n2
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iAddBase s2 := ⟨_, rfl⟩
      have hs3_st := step_add_shift e.prog s2 3#5 0#5 3#5 (by decide) 0
      rw [← hs3] at hs3_st
      obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x3_raw, hs3_reg⟩ := hs3_st
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
      have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr (a.state + validatorsPartOffset m a) := by
        rw [hs3_x3_raw, BitVec.shiftLeft_zero, hs2_x0, hs2_x3]
        unfold addr; rw [← BitVec.ofNat_add]
      have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.indices := by
        rw [hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide), hs1_reg 1#5 (by decide), hx1]
      -- 3: ldr x5, [x1, #0x10]
      have hea3 : s3.readReg64 (.gpr 1#5) + 0x10#64 = addr (a.indices + indexListCountOffset) := by
        rw [hs3_x1, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 indexListCountOffset from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_ic; omega)
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some iLdrIndCnt := by
        rw [hs3_mem, hs3_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 3 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n3
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iLdrIndCnt s3 := ⟨_, rfl⟩
      have hs4_st := step_ldr_off e.prog s3 5#5 1#5 (by decide) 0x10#64 _ hea3 (by rw [hs3_mem]; exact hcan_ic)
      rw [← hs4] at hs4_st
      obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x5_raw, hs4_reg⟩ := hs4_st
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
      have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (indicesCount m a) := by
        rw [hs4_x5_raw, hs3_mem]; exact read64_eq_u64At e.state.mem m hmem0 _
      have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.indices := by rw [hs4_reg 1#5 (by decide), hs3_x1]
      -- 4: add x6, x1, #0x18
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iAddIndBase := by
        rw [hs4_mem, hs4_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 4 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAddIndBase s4 := ⟨_, rfl⟩
      have hs5_st := step_add_imm e.prog s4 6#5 1#5 (by decide) 0x18#12
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x6_raw, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      have hs5_x6 : s5.readReg64 (.gpr 6#5) = addr (indexAddr a 0) := by
        rw [hs5_x6_raw, hs4_x1]
        unfold indexAddr indexListFixedOffset addr
        rw [Nat.mul_zero, Nat.add_zero, show (0x18#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add]
      -- 5: movz x7, #0
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some iMovZeroAcc := by
        rw [hs5_mem, hs5_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 5 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iMovZeroAcc s5 := ⟨_, rfl⟩
      have hs6_st := step_movz e.prog s5 7#5 (by decide) 0#16
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x7_raw, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs6_pc_raw, hs5_pc, hp]; exact pc_step e.base 5
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      have hs6_other : ∀ k : BitVec 5, k ≠ 3#5 → k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 → k ≠ 7#5 →
          s6.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
        intro k hk3 hk4 hk5 hk6 hk7
        rw [hs6_reg k hk7, hs5_reg k hk6, hs4_reg k hk5, hs3_reg k hk3, hs2_reg k hk4, hs1_reg k hk3]
      have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.out :=
        (hs6_other 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2
      have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr (a.state + validatorsPartOffset m a) := by
        rw [hs6_reg 3#5 (by decide), hs5_reg 3#5 (by decide), hs4_reg 3#5 (by decide), hs3_x3]
      have hs6_x5 : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (indicesCount m a) := by
        rw [hs6_reg 5#5 (by decide), hs5_reg 5#5 (by decide), hs4_x5]
      have hs6_x6 : s6.readReg64 (.gpr 6#5) = addr (indexAddr a 0) := by
        rw [hs6_reg 6#5 (by decide), hs5_x6]
      have hs6_x7 : s6.readReg64 (.gpr 7#5) = BitVec.ofNat 64 0 := by rw [hs6_x7_raw]; rfl
      have hs6_saved : ∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne : ∀ c ∈ ([3, 4, 5, 6, 7] : List Nat), BitVec.ofNat 5 k ≠ BitVec.ofNat 5 c := by
          intro c hc heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
            rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega)] at this
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
        exact hs6_other (BitVec.ofNat 5 k)
          (hne 3 (by simp)) (hne 4 (by simp)) (hne 5 (by simp))
          (hne 6 (by simp)) (hne 7 (by simp))
      have hs6_x18 : s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
        hs6_other 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hs6_x30 : s6.readReg64 (.gpr 30#5) = ret e :=
        hs6_other 30#5 (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨f, evs_lp, hwalk_lp, hacc_lp, hlen_lp, hcalls_lp, hstack_lp,
        hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
        loop_eval e m a himg hmk htb hmem0 hfit_part hfit_ind hbounds hnoOv hfit_out
          hcanR_part hcanR_ind hcanW_out hdataApart hlod
          (indicesCount m a) 0 0 s6 (Nat.zero_add _) (Nat.zero_add _)
          hs6_run hs6_pc hs6_mem hs6_sp hs6_x2 hs6_x3 hs6_x5 hs6_x6 hs6_x7
          hs6_saved hs6_x18 hs6_x30
      have hev0 : e.mkEvent inLdrPtr e.state = ⟨e.state.pc, e.state.sp, [⟨false, addr (a.state + validatorsOffset .minimal), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hea0]
      have hev1 : e.mkEvent inLdrCnt s1 = ⟨s1.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset .minimal), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs1_sp, hea1]
      have hev2 : e.mkEvent iAddBase s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
      have hev3 : e.mkEvent iLdrIndCnt s3 = ⟨s3.pc, e.state.sp, [⟨false, addr (a.indices + indexListCountOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs3_sp, hea3]
      have hev4 : e.mkEvent iAddIndBase s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev5 : e.mkEvent iMovZeroAcc s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f
          (e.mkEvent inLdrPtr e.state :: e.mkEvent inLdrCnt s1 :: e.mkEvent iAddBase s2 ::
           e.mkEvent iLdrIndCnt s3 :: e.mkEvent iAddIndBase s4 :: e.mkEvent iMovZeroAcc s5 :: evs_lp) := by
        apply dwalk_step_nc hrun0 hf0 rfl rfl; rw [← hs1]
        apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
        apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
        apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
        apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
        apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
        exact hwalk_lp
      refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
      · simp [fullAccesses, hp, hev0, hev1, hev2, hev3, hev4, hev5, hacc_lp]
      · simp only [List.length_cons, hlen_lp, loopBase]; omega
      · change calls e ([e.mkEvent inLdrPtr e.state, e.mkEvent inLdrCnt s1, e.mkEvent iAddBase s2,
            e.mkEvent iLdrIndCnt s3, e.mkEvent iAddIndBase s4, e.mkEvent iMovZeroAcc s5] ++ evs_lp) = []
        rw [calls_append, hcalls_lp, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5]
      · change stackUse e ([e.mkEvent inLdrPtr e.state, e.mkEvent inLdrCnt s1, e.mkEvent iAddBase s2,
            e.mkEvent iLdrIndCnt s3, e.mkEvent iAddIndBase s4, e.mkEvent iMovZeroAcc s5] ++ evs_lp) = 0
        rw [stackUse_append e _ evs_lp (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5]))]
        exact hstack_lp
  obtain ⟨f, evs, hwalk, hacc_full, hlen_full, hcalls, hstack,
    hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ := hpre
  -- Contract Guarantees
  have hst : (project e f evs).status = Status.OK := by
    simp only [project, hf_x0, Status.OK]; rfl
  have hexp_lt : expectedTotalBalance m a < 2 ^ 64 := expectedTotalBalance_lt m a hnoOv
  have hguar_result : spec.result m a (project e f evs).status (project e f evs).after := by
    refine ⟨hst, UInt64.ofNat (expectedTotalBalance m a),
      getTotalBalance_stateAt_eq m a hent_orig, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [UInt64.toNat_ofNat_of_lt' hexp_lt]; exact hexp_lt
    · change u64At (fun p => f.mem.read8 p) a.out = (UInt64.ofNat (expectedTotalBalance m a)).toNat
      have hmem_eq : (fun p => f.mem.read8 p) =
          (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedTotalBalance m a))).read8 :=
        funext (fun p => by rw [hf_mem])
      rw [hmem_eq, UInt64.toNat_ofNat_of_lt' hexp_lt]
      rw [readLE_write64 e.state.mem a.out (BitVec.ofNat 64 (expectedTotalBalance m a)) hfit_out,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hexp_lt]
  have hguar_writes : ∀ p ∈ (project e f evs).writes, spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [project, dataBytes, hacc_full, List.mem_filter, List.mem_flatMap,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with (((rfl | rfl | rfl) | hlp) | rfl)
    · simp at hacc_w
    · simp at hacc_w
    · simp at hacc_w
    · have hw := loopAccesses_writes_empty m a (indicesCount m a) 0 acc hlp
      rw [hw] at hacc_w; simp at hacc_w
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (within_of_add hfit_out hj)
  have hguar_reads : ∀ p ∈ (project e f evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [project, dataBytes, hacc_full, List.mem_filter, List.mem_flatMap,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with (((rfl | rfl | rfl) | hlp) | rfl)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hfit_ptr; omega)]
      exact Or.inl (Or.inl (within_state_field a hstate_fit _ (validators_offset_fits a.preset) j hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hfit_cnt; omega)]
      exact Or.inl (Or.inl (within_state_field a hstate_fit _ (validators_count_offset_fits a.preset) j hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hfit_ic; omega)]
      exact Or.inl (Or.inr (Or.inr (within_indices_field m a hfit_ind indexListCountOffset
        (by unfold indexListCountOffset indexListFixedOffset; omega) j hj)))
    · exact Or.inl (loopAccesses_reads_subset m a (indicesCount m a) 0 acc (by omega)
        hfit_part hfit_ind hbounds hlp p hp_acc)
    · simp at hacc_r
  have hguar_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
      (project e f evs).after p = m p := by
    intro p hnw _ _
    change f.mem.read8 p = m p
    rw [hf_mem, read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hmem0 p]
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    { result := hguar_result
      writes := hguar_writes
      reads := hguar_reads
      unchanged := hguar_unchanged
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by simp [project, hcalls]
      effects := by simp [project, spec, GetTotalBalance.spec]
      stack := by simp [project, hstack, spec, GetTotalBalance.spec]
      steps := by
        simp only [project, hlen_full, stepBound, loopSteps]
        cases a.preset <;> simp [loopBase] <;> omega }
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_saved, hf_x18⟩
  exact ⟨f, evs, hwalk, hacc_full, hlen_full, hcalls, hstack, hguar, hret⟩

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, evs, hwalk, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem dataBytes_eq_of_eq (e₁ e₂ : Env) (hpub : SamePublic e₁ e₂)
    (write : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses) :
    dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
  obtain ⟨hb, ht, _, hsb, _, hsp, _⟩ := hpub
  have hpred : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    simp only [stack, image, hb, ht, hsp, hsb]
  simp only [dataBytes, hacc, hpred]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨f₁', evs1, hwalk1, hacc1, hlen1, hcalls1, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', evs2, hwalk2, hacc2, hlen2, hcalls2, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hwalk1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2]
  obtain ⟨_, hfit_st, _, _, hfit_part, _, hfit_ind, hbounds, _⟩ := hent1
  have hpo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (validators_offset_fits a.preset) j hj)) id
  have hic_eq : indicesCount m₁ a = indicesCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_indices_field m₁ a hfit_ind indexListCountOffset
      (by unfold indexListCountOffset indexListFixedOffset; omega) j hj))) id
  have hidx_eq : ∀ k < indicesCount m₁ a, indexAt m₁ a k = indexAt m₂ a k := by
    intro k hk
    apply u64At_eq_of_agree
    intro j hj
    have hoff : indexListFixedOffset + 8 * k + 8 ≤ indexListFixedOffset + 8 * indicesCount m₁ a := by omega
    have hw := within_indices_field m₁ a hfit_ind (indexListFixedOffset + 8 * k) hoff j hj
    exact hmem_agree _ (Or.inr (Or.inr (by simpa [indexAddr, Nat.add_assoc] using hw))) id
  have hloop_eq : ∀ rem idx, idx + rem = indicesCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopAccesses]
    | succ rem ih =>
      intro idx hsum
      have hi : idx < indicesCount m₁ a := by omega
      have hva : validatorAddr m₁ a (indexAt m₁ a idx) = validatorAddr m₂ a (indexAt m₂ a idx) := by
        unfold validatorAddr validatorAddrAt
        rw [← hidx_eq idx hi]
        have hpo' : validatorsPartOffsetAt a.preset m₁ a.state =
            validatorsPartOffsetAt a.preset m₂ a.state := hpo_eq
        rw [hpo']
      dsimp only [loopAccesses]
      rw [hva, ih (idx + 1) (by omega)]
  have hfull_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    rw [← hic_eq, hloop_eq (indicesCount m₁ a) 0 (by omega)]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hfull_eq]
  have hreads : (project e₁ f₁' evs1).reads = (project e₂ f₂' evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (project e₁ f₁' evs1).writes = (project e₂ f₂' evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (project e₁ f₁' evs1).calls = (project e₂ f₂' evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁' evs1).steps = (project e₂ f₂' evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, hic_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
         (0x110000 ≤ p.toNat ∧ p.toNat < 0x110018) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem : Arm64.Memory :=
  nvBaseMem.write64 (addr (0x100000 + validatorsOffset .minimal)) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x110000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    (((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.indices)).write 2#5 (addr a.out)
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      pstate := PState.ofBits4 0#4
      mem := nvMem
      status := .Running }
  let e : Env :=
    { state := s
      prog := nvProg
      base := base
      textBytes := 80
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : nvProg.CodeLoaded nvCodeMem :=
    mkCodeMem_codeLoaded base (presetWords .minimal) (by decide) (by decide)
  have hBaseLoad : nvProg.CodeLoaded nvBaseMem := by
    unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : nvProg.code.length = 80 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi80 : i < 80 := by rwa [hlen] at hi
    have hbase_nat : base.toNat = 0x400000 := rfl
    have hlt_i : i < 2 ^ 64 := by omega
    have hlt_sum : 0x400000 + i < 2 ^ 64 := by omega
    have hlo : 0x400000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat := by
      change 0x400000 ≤ (base + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hhi : (nvProg.base + BitVec.ofNat 64 i).toNat < 0x400050 := by
      change (base + BitVec.ofNat 64 i).toNat < 0x400050
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hnot : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
        (0x110000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x110018) ∨
        (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200008)) := by omega
    have hcell : nvBaseMem.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvBaseMem]; simp only [hnot, ite_false]
    obtain ⟨hr, hp, hl⟩ := hbytes i hi
    refine ⟨?_, ?_, ?_⟩
    · simpa [Arm64.Memory.read8, hcell] using hr
    · simpa [Arm64.Memory.perm, hcell] using hp
    · simpa [Arm64.Memory.isLazyFree, hcell] using hl
  have hLoaded : nvProg.CodeLoaded nvMem := by
    have hlen_nv : nvProg.code.length = 80 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    refine codeLoaded_write64_outside hBaseLoad rfl hlen_nv
      (0x100000 + validatorsOffset .minimal) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
      (by unfold Fits; decide) ?_
    intro p hp hw
    change 0x101128 ≤ p.toNat ∧ p.toNat < 0x101130 at hp
    change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400050 at hw
    omega
  have hpart_val : validatorsPartOffset (fun p => nvMem.read8 p) a = beaconStateMinBytes .minimal := by
    have heq := readLE_write64 nvBaseMem (0x100000 + validatorsOffset .minimal)
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) (by unfold Fits; decide)
    unfold validatorsPartOffset validatorsPartOffsetAt
    change u64At (fun p => nvMem.read8 p) (0x100000 + validatorsOffset .minimal) = beaconStateMinBytes .minimal
    rw [show nvMem = nvBaseMem.write64 (addr (0x100000 + validatorsOffset .minimal)) (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) from rfl, heq, BitVec.toNat_ofNat]
    decide
  have hvcnt_val : validatorsCount (fun p => nvMem.read8 p) a = 0 := by
    have hbase0 : ∀ j < 8, nvBaseMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + j)) = 0#8 := by
      intro j hj
      have hin : 0x100000 ≤ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat ∧
          (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat < 0x101be8 := by
        change 0x100000 ≤ (BitVec.ofNat 64 (0x100000 + 0x1130 + j)).toNat ∧
          (BitVec.ofNat 64 (0x100000 + 0x1130 + j)).toNat < 0x101be8
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hcond : (0x100000 ≤ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat ∧ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat < 0x101be8) ∨ (0x110000 ≤ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat ∧ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat < 0x110018) ∨ (0x200000 ≤ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat ∧ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat < 0x200008) := Or.inl hin
      have hcell : nvBaseMem.cells (addr (0x100000 + validatorsCountOffset .minimal + j)) =
          some (some Perm.rw, 0#8) := by
        dsimp only [nvBaseMem]; simp only [hcond, ite_true]
      simp [Arm64.Memory.read8, hcell]
    have hout : ∀ j < 8, nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + j)) =
        nvBaseMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + j)) := by
      intro j hj
      apply read8_write64_outside nvBaseMem (0x100000 + validatorsOffset .minimal) (by unfold Fits; decide)
      change ¬(0x100000 + 0x1128 ≤ (BitVec.ofNat 64 (0x100000 + 0x1130 + j)).toNat ∧
        (BitVec.ofNat 64 (0x100000 + 0x1130 + j)).toNat < 0x100000 + 0x1128 + 8)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hb0 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal)) = 0#8 := by
      have h := (hout 0 (by omega)).trans (hbase0 0 (by omega)); simpa only [Nat.add_zero] using h
    have hb1 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 1)) = 0#8 := (hout 1 (by omega)).trans (hbase0 1 (by omega))
    have hb2 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 2)) = 0#8 := (hout 2 (by omega)).trans (hbase0 2 (by omega))
    have hb3 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 3)) = 0#8 := (hout 3 (by omega)).trans (hbase0 3 (by omega))
    have hb4 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 4)) = 0#8 := (hout 4 (by omega)).trans (hbase0 4 (by omega))
    have hb5 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 5)) = 0#8 := (hout 5 (by omega)).trans (hbase0 5 (by omega))
    have hb6 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 6)) = 0#8 := (hout 6 (by omega)).trans (hbase0 6 (by omega))
    have hb7 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 7)) = 0#8 := (hout 7 (by omega)).trans (hbase0 7 (by omega))
    change u64At (fun p => nvMem.read8 p) (0x100000 + validatorsCountOffset .minimal) = 0
    simp only [u64At, readLE, byteAt]
    rw [show 0x100000 + validatorsCountOffset .minimal + 1 + 1 = 0x100000 + validatorsCountOffset .minimal + 2 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 2 + 1 = 0x100000 + validatorsCountOffset .minimal + 3 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 3 + 1 = 0x100000 + validatorsCountOffset .minimal + 4 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 4 + 1 = 0x100000 + validatorsCountOffset .minimal + 5 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 5 + 1 = 0x100000 + validatorsCountOffset .minimal + 6 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 6 + 1 = 0x100000 + validatorsCountOffset .minimal + 7 from rfl,
      hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    decide
  have hicnt_val : indicesCount (fun p => nvMem.read8 p) a = 0 := by
    have hbase0 : ∀ j < 8, nvBaseMem.read8 (addr (0x110000 + indexListCountOffset + j)) = 0#8 := by
      intro j hj
      have hin : 0x110000 ≤ (addr (0x110000 + indexListCountOffset + j)).toNat ∧
          (addr (0x110000 + indexListCountOffset + j)).toNat < 0x110018 := by
        change 0x110000 ≤ (BitVec.ofNat 64 (0x110000 + 16 + j)).toNat ∧
          (BitVec.ofNat 64 (0x110000 + 16 + j)).toNat < 0x110018
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hcond : (0x100000 ≤ (addr (0x110000 + indexListCountOffset + j)).toNat ∧ (addr (0x110000 + indexListCountOffset + j)).toNat < 0x101be8) ∨ (0x110000 ≤ (addr (0x110000 + indexListCountOffset + j)).toNat ∧ (addr (0x110000 + indexListCountOffset + j)).toNat < 0x110018) ∨ (0x200000 ≤ (addr (0x110000 + indexListCountOffset + j)).toNat ∧ (addr (0x110000 + indexListCountOffset + j)).toNat < 0x200008) := Or.inr (Or.inl hin)
      have hcell : nvBaseMem.cells (addr (0x110000 + indexListCountOffset + j)) =
          some (some Perm.rw, 0#8) := by
        dsimp only [nvBaseMem]; simp only [hcond, ite_true]
      simp [Arm64.Memory.read8, hcell]
    have hout : ∀ j < 8, nvMem.read8 (addr (0x110000 + indexListCountOffset + j)) =
        nvBaseMem.read8 (addr (0x110000 + indexListCountOffset + j)) := by
      intro j hj
      apply read8_write64_outside nvBaseMem (0x100000 + validatorsOffset .minimal) (by unfold Fits; decide)
      change ¬(0x100000 + 0x1128 ≤ (BitVec.ofNat 64 (0x110000 + 16 + j)).toNat ∧
        (BitVec.ofNat 64 (0x110000 + 16 + j)).toNat < 0x100000 + 0x1128 + 8)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hb0 : nvMem.read8 (addr (0x110000 + indexListCountOffset)) = 0#8 := by
      have h := (hout 0 (by omega)).trans (hbase0 0 (by omega)); simpa only [Nat.add_zero] using h
    have hb1 : nvMem.read8 (addr (0x110000 + indexListCountOffset + 1)) = 0#8 := (hout 1 (by omega)).trans (hbase0 1 (by omega))
    have hb2 : nvMem.read8 (addr (0x110000 + indexListCountOffset + 2)) = 0#8 := (hout 2 (by omega)).trans (hbase0 2 (by omega))
    have hb3 : nvMem.read8 (addr (0x110000 + indexListCountOffset + 3)) = 0#8 := (hout 3 (by omega)).trans (hbase0 3 (by omega))
    have hb4 : nvMem.read8 (addr (0x110000 + indexListCountOffset + 4)) = 0#8 := (hout 4 (by omega)).trans (hbase0 4 (by omega))
    have hb5 : nvMem.read8 (addr (0x110000 + indexListCountOffset + 5)) = 0#8 := (hout 5 (by omega)).trans (hbase0 5 (by omega))
    have hb6 : nvMem.read8 (addr (0x110000 + indexListCountOffset + 6)) = 0#8 := (hout 6 (by omega)).trans (hbase0 6 (by omega))
    have hb7 : nvMem.read8 (addr (0x110000 + indexListCountOffset + 7)) = 0#8 := (hout 7 (by omega)).trans (hbase0 7 (by omega))
    change u64At (fun p => nvMem.read8 p) (0x110000 + indexListCountOffset) = 0
    simp only [u64At, readLE, byteAt]
    rw [show 0x110000 + indexListCountOffset + 1 + 1 = 0x110000 + indexListCountOffset + 2 from rfl,
      show 0x110000 + indexListCountOffset + 2 + 1 = 0x110000 + indexListCountOffset + 3 from rfl,
      show 0x110000 + indexListCountOffset + 3 + 1 = 0x110000 + indexListCountOffset + 4 from rfl,
      show 0x110000 + indexListCountOffset + 4 + 1 = 0x110000 + indexListCountOffset + 5 from rfl,
      show 0x110000 + indexListCountOffset + 5 + 1 = 0x110000 + indexListCountOffset + 6 from rfl,
      show 0x110000 + indexListCountOffset + 6 + 1 = 0x110000 + indexListCountOffset + 7 from rfl,
      hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    decide
  have hsum0 : sumBalances (fun p => nvMem.read8 p) a = 0 := by
    unfold sumBalances; rw [hicnt_val]; rfl
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ?_, ⟨_, hv, rfl, himg⟩⟩
  · refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, by unfold Fits; decide, ?_, ?_, ?_⟩
    · rw [hpart_val]; decide
    · rw [hpart_val]; exact Nat.le_refl _
    · rw [hpart_val, hvcnt_val]; unfold Fits; dsimp only [a]; decide
    · rw [hicnt_val]; unfold Fits; dsimp only [a]; decide
    · intro k hk; rw [hicnt_val] at hk; omega
    · intro k₁ k₂ hk₁; rw [hicnt_val] at hk₁; omega
    · rw [hsum0]; decide
    · dsimp only [a]; right; decide
    · rw [hpart_val, hvcnt_val]; dsimp only [a]; right; decide
    · rw [hicnt_val]; dsimp only [a]; right; decide
  · refine ⟨⟨_, hv, himg⟩, ?_⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 80 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, GetTotalBalance.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, GetTotalBalance.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400050 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x110000 ≤ p.toNat ∧ p.toNat < 0x110018) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by
            rcases hp with h1 | (h2 | h3)
            · left; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x1be8 at h1; omega
            · left; unfold Within at h2; rw [hpart_val, hvcnt_val] at h2; omega
            · right; left; unfold Within at h3; rw [hicnt_val] at h3; unfold indexListFixedOffset at h3; omega
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, e, s, nvMem]
          rw [perm_write64, isLazyFree_write64_false]
          · simp [Arm64.Memory.perm, hcell]; decide
          · simp [Arm64.Memory.isLazyFree, hcell]; rfl
        writePerm := fun p hp => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hp
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [nvBaseMem]; simp [hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, e, s, nvMem]
          rw [perm_write64, isLazyFree_write64_false]
          · simp [Arm64.Memory.perm, hcell]; decide
          · simp [Arm64.Memory.isLazyFree, hcell]; rfl }

end Lantern.Proofs.ARM64.lantern_get_total_balance

namespace Lantern.ARM64.lantern_get_total_balance

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetTotalBalance.Args :=
  Lantern.Proofs.ARM64.lantern_get_total_balance.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetTotalBalance.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_total_balance.stepBound

theorem equal : Lantern.Reference.GetTotalBalance.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_total_balance.equal

theorem publicTrace : Lantern.Reference.GetTotalBalance.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_total_balance.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetTotalBalance.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_total_balance.nonVacuity

end Lantern.ARM64.lantern_get_total_balance
