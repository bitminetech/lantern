import LanternReference.GetValidatorChurnLimit
import LanternModels.ARM64.lantern_get_validator_churn_limitImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_validator_churn_limit` (`phase0..deneb` × `mainnet`/`minimal`, 0-call leaf).
-/
namespace Lantern.Proofs.ARM64.lantern_get_validator_churn_limit

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_validator_churn_limit
open Lantern.Reference
open Lantern.Reference.GetValidatorChurnLimit
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetValidatorChurnLimit.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetValidatorChurnLimit.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  19 + 9 * validatorsCount m a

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
    (presetWords p).size = match p with | .mainnet => 27 | .minimal => 23 := by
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
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; rfl

/-! ### Decoded Machine Instructions -/

-- Shared prologue instructions
@[reducible] private def iLdrSlot    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x30#64)
@[reducible] private def iAddBase    : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 4#5) .LSL 0
@[reducible] private def iMovZeroAcc : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 6#5) 0#16 0

-- Mainnet-only prologue (`words0` indices 1..7)
@[reducible] private def imLsrSlot : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 3#5) 5 63
@[reducible] private def imMovzOff : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x128#16 0
@[reducible] private def imMovk    : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def imLdrPtr  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
@[reducible] private def imLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal-only prologue (`words1` indices 1..3)
@[reducible] private def inLsrSlot : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 3#5) 3 63
@[reducible] private def inLdrPtr  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x1128#64)
@[reducible] private def inLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x1130#64)

-- Shared loop + tail (from `loopBase p`: 10 for mainnet, 6 for minimal)
@[reducible] private def iCbzExit  : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x24#64
@[reducible] private def iLdrAct   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 4#5) 0x68#64)
@[reducible] private def iLdrExit  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 4#5) 0x70#64)
@[reducible] private def iCmpAct   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 3#5) .LSL 0
@[reducible] private def iCcmpExit : Arm64.Instr := .condCompareReg .W64 true (.gpr 3#5) (.gpr 10#5) 0x2#4 .LS
@[reducible] private def iCincAcc  : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 6#5) (.gpr 6#5) (.gpr 6#5) .CS
@[reducible] private def iAddCur   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x80#12 false
@[reducible] private def iSubRem   : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 5#5) (.gpr 5#5) 1#12 false
@[reducible] private def iLoopB    : Arm64.Instr := .b 0xffffffffffffffe0#64
@[reducible] private def iLdrQuot  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0xa0#64)
@[reducible] private def iUdiv     : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 6#5) (.gpr 6#5) (.gpr 9#5)
@[reducible] private def iLdrMin   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0x98#64)
@[reducible] private def iCmpMin   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 9#5) .LSL 0
@[reducible] private def iCsel     : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 6#5) (.gpr 6#5) (.gpr 9#5) .HI
@[reducible] private def iStrOut   : Arm64.Instr := .str .X64 (.gpr 6#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def iRetMov0  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet      : Arm64.Instr := .ret (.gpr 30#5)

private def loopBase : Preset → Nat
  | .mainnet => 10
  | .minimal => 6

-- Mainnet decodes
private theorem dec_m0 : Arm64.decode words0[0] = some iLdrSlot    := by decide
private theorem dec_m1 : Arm64.decode words0[1] = some imLsrSlot   := by decide
private theorem dec_m2 : Arm64.decode words0[2] = some imMovzOff   := by decide
private theorem dec_m3 : Arm64.decode words0[3] = some imMovk      := by decide
private theorem dec_m4 : Arm64.decode words0[4] = some imLdrPtr    := by decide
private theorem dec_m5 : Arm64.decode words0[5] = some imMovzCnt   := by decide
private theorem dec_m6 : Arm64.decode words0[6] = some imMovk      := by decide
private theorem dec_m7 : Arm64.decode words0[7] = some imLdrCnt    := by decide
private theorem dec_m8 : Arm64.decode words0[8] = some iAddBase    := by decide
private theorem dec_m9 : Arm64.decode words0[9] = some iMovZeroAcc := by decide

-- Minimal decodes
private theorem dec_n0 : Arm64.decode words1[0] = some iLdrSlot    := by decide
private theorem dec_n1 : Arm64.decode words1[1] = some inLsrSlot   := by decide
private theorem dec_n2 : Arm64.decode words1[2] = some inLdrPtr    := by decide
private theorem dec_n3 : Arm64.decode words1[3] = some inLdrCnt    := by decide
private theorem dec_n4 : Arm64.decode words1[4] = some iAddBase    := by decide
private theorem dec_n5 : Arm64.decode words1[5] = some iMovZeroAcc := by decide

-- Shared loop/tail decodes parameterized by preset
private theorem dec_lt0  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 0]'(by cases p <;> decide))  = some iCbzExit  := by cases p <;> decide
private theorem dec_lt1  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 1]'(by cases p <;> decide))  = some iLdrAct   := by cases p <;> decide
private theorem dec_lt2  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 2]'(by cases p <;> decide))  = some iLdrExit  := by cases p <;> decide
private theorem dec_lt3  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 3]'(by cases p <;> decide))  = some iCmpAct   := by cases p <;> decide
private theorem dec_lt4  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 4]'(by cases p <;> decide))  = some iCcmpExit := by cases p <;> decide
private theorem dec_lt5  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 5]'(by cases p <;> decide))  = some iCincAcc  := by cases p <;> decide
private theorem dec_lt6  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 6]'(by cases p <;> decide))  = some iAddCur   := by cases p <;> decide
private theorem dec_lt7  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 7]'(by cases p <;> decide))  = some iSubRem   := by cases p <;> decide
private theorem dec_lt8  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 8]'(by cases p <;> decide))  = some iLoopB    := by cases p <;> decide
private theorem dec_lt9  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 9]'(by cases p <;> decide))  = some iLdrQuot  := by cases p <;> decide
private theorem dec_lt10 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 10]'(by cases p <;> decide)) = some iUdiv     := by cases p <;> decide
private theorem dec_lt11 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 11]'(by cases p <;> decide)) = some iLdrMin   := by cases p <;> decide
private theorem dec_lt12 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 12]'(by cases p <;> decide)) = some iCmpMin   := by cases p <;> decide
private theorem dec_lt13 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 13]'(by cases p <;> decide)) = some iCsel     := by cases p <;> decide
private theorem dec_lt14 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 14]'(by cases p <;> decide)) = some iStrOut   := by cases p <;> decide
private theorem dec_lt15 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 15]'(by cases p <;> decide)) = some iRetMov0  := by cases p <;> decide
private theorem dec_lt16 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 16]'(by cases p <;> decide)) = some iRet      := by cases p <;> decide

/-! ### Bitvector & Memory Helpers -/

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem pc_step (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]
  apply congrArg (base + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem pc_jump (base : BitVec 64) (lb j : Nat) :
    base + BitVec.ofNat 64 (4 * lb) + BitVec.ofNat 64 (4 * j) =
      base + BitVec.ofNat 64 (4 * (lb + j)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem pc_loop_back (base : BitVec 64) (lb : Nat) (_hlb : lb ≤ 10) :
    base + BitVec.ofNat 64 (4 * (lb + 8)) + 0xffffffffffffffe0#64 =
      base + BitVec.ofNat 64 (4 * lb) := by
  have h1 : BitVec.ofNat 64 (4 * (lb + 8)) = BitVec.ofNat 64 (4 * lb) + 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h2 : (32#64 : BitVec 64) + 0xffffffffffffffe0#64 = 0#64 := by decide
  rw [BitVec.add_assoc, h1, BitVec.add_assoc, h2, BitVec.add_zero]

private theorem fetch_at (e : Env) (p : Preset) (mem : Arm64.Memory)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords p).toList)
    (hlod : e.prog.CodeLoaded mem) (i : Nat) (hi : i < (presetWords p).size) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * i)) =
      Arm64.decode ((presetWords p)[i]'hi) := by
  rw [hprog]
  exact fetch_word_at e.base (presetWords p) mem (by rwa [← hprog]) ⟨i, hi⟩

private theorem dwalk_step_nc {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s : Arm64.State} {i : Arm64.Instr} {f : Arm64.State} {evs : List Event}
    (hrun : s.status = .Running)
    (hf : prog.fetchMem s.mem s.pc = some i)
    (nr : isReturn i = false) (nc : isCall i = false)
    (hrest : DWalk prog mkEv 0 (prog.evalInst i s) f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, nc, nr]
  exact .step hrun hf (fun h => by simp [nr] at h) (by rw [hd]; exact hrest)

private theorem calls_append (e : Contract.Env) (l1 l2 : List Event) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  simp [calls, List.filterMap_append]

private theorem stackUse_append (e : Contract.Env) (l1 l2 : List Event)
    (h1 : stackUse e l1 = 0) : stackUse e (l1 ++ l2) = stackUse e l2 := by
  simp only [stackUse, List.map_append, List.foldl_append]
  change (List.map (fun ev => (e.state.sp - ev.low).toNat) l2).foldl max (stackUse e l1) = _
  rw [h1]

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a := by
  have hb : ∀ j < 8, byteAt m₁ (a + j) = byteAt m₂ (a + j) := fun j hj => by
    simp only [byteAt, h j hj]
  simp only [u64At, readLE]
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]

private theorem codeLoaded_write64_outside {prog : Arm64.Program} {mem : Arm64.Memory}
    {base : BitVec 64} {len : Nat}
    (hcl : prog.CodeLoaded mem) (hbase : prog.base = base) (hlen : prog.code.length = len)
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

private theorem subs64_c_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  simp only [BitVec.msb_eq_toNat, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_not, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
  have hlt1 : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have hlt2 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  simp only [Nat.mod_eq_of_lt hlt1]
  change decide ((1 + (2 ^ 64 - 1 - y.toNat + x.toNat)) % 2 ^ 65 ≥ 2 ^ 64) = _
  simp only [Nat.mod_eq_of_lt hlt2]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

private theorem subs64_z_eq (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).1 == 0#64) = decide (x.toNat = y.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  have hval : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
    have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
    rw [h1]
    omega
  change ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = _
  rw [hval]
  by_cases heq : x = y
  · subst heq; simp
  · have hne : x - y ≠ 0#64 := fun h => heq (by
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at ht
      omega)
    have hnat : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
    simp [hne, hnat]

private theorem cmp_hi_flag (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).2.c && !((AddWithCarry64 x (~~~y) true).1 == 0#64)) =
      decide (y.toNat < x.toNat) := by
  rw [subs64_c_eq, subs64_z_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem cmp_ls_flag (x y : BitVec 64) :
    (!(AddWithCarry64 x (~~~y) true).2.c || ((AddWithCarry64 x (~~~y) true).1 == 0#64)) =
      decide (x.toNat ≤ y.toNat) := by
  rw [subs64_c_eq, subs64_z_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem slot_offset_fits (p : Preset) :
    beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem config_quot_offset_fits :
    churnLimitQuotientOffset + 8 ≤ configSize := by
  decide

private theorem config_min_offset_fits :
    minPerEpochChurnLimitOffset + 8 ≤ configSize := by
  decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  unfold Fits at hfit
  have hlt : a.state + off + j < 2 ^ 64 := by omega
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_config_field (a : Args) (hfit : Fits a.config configSize)
    (off : Nat) (hoff : off + 8 ≤ configSize) (j : Nat) (hj : j < 8) :
    Within a.config configSize (addr (a.config + off + j)) := by
  unfold Fits at hfit
  have hlt : a.config + off + j < 2 ^ 64 := by omega
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {i : Nat} (hi : i < validatorsCount m a)
    (off : Nat) (hoff : off + 8 ≤ validatorMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a i + off + j)) := by
  unfold Fits at hfit
  have hmul : validatorMemBytes * i + validatorMemBytes ≤
      validatorMemBytes * validatorsCount m a := by
    calc validatorMemBytes * i + validatorMemBytes
        = validatorMemBytes * i + validatorMemBytes * 1 := by rw [Nat.mul_one]
      _ = validatorMemBytes * (i + 1) := by rw [← Nat.mul_add]
      _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hi
  have h128 : validatorMemBytes = 128 := rfl
  have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
  rw [h128] at hfit hmul hoff
  have hlt : validatorAddr m a i + off + j < 2 ^ 64 := by
    unfold validatorAddr validatorAddrAt
    rw [← hvpo, h128]; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold validatorAddr validatorAddrAt
  rw [← hvpo, h128]; omega

/-! ### Per-Instruction Step Lemmas -/

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (sh : Nat) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 sh) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = imm16.zeroExtend 64 <<< sh ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 sh) s =
      (s.writeReg64 (.gpr rd) (imm16.zeroExtend 64 <<< sh)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (sh : Nat) (v : BitVec 64)
    (hcur : s.readReg64 (.gpr rd) = v) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 sh) s
    let mask := ~~~((BitVec.ofNat 64 0xFFFF) <<< sh)
    let nv := (v &&& mask) ||| (imm16.zeroExtend 64 <<< sh)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = nv ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 sh) s =
      (s.writeReg64 (.gpr rd)
        ((v &&& ~~~((BitVec.ofNat 64 0xFFFF) <<< sh)) ||| (imm16.zeroExtend 64 <<< sh))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.readReg, Arm64.State.writeReg, hcur]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt rn rm : BitVec 5) (hrt : rt ≠ 31#5) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [BitVec.shiftLeft_zero, hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ubfm_lsr (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (immr : Nat) :
    let s' := prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) >>> (immr % 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hbit : evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr rd)) (s.readReg .W64 (.gpr rn)) immr 63 =
      s.readReg64 (.gpr rn) >>> (immr % 64) := by
    simp only [evalBitfield]
    have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
    rw [h1]; simp [Arm64.State.readReg]
  have heq : prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) >>> (immr % 64))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execBitfield, hbit, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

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
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm12.zeroExtend 64 ∧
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
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsub : (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm12.zeroExtend 64)) true).1 =
      s.readReg64 (.gpr rn) - imm12.zeroExtend 64 := by
    unfold AddWithCarry64
    dsimp only
    apply BitVec.eq_of_toNat_eq
    have hx := (s.readReg64 (.gpr rn)).isLt
    have hy := (imm12.zeroExtend 64).isLt
    have hnot : (~~~(imm12.zeroExtend 64)).toNat = 2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat := BitVec.toNat_not
    have hy65 : ((~~~(imm12.zeroExtend 64)).setWidth 65).toNat =
        2 ^ 64 - 1 - (imm12.zeroExtend 64).toNat := by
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

private theorem step_cmp (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (s'.pstate.c && !s'.pstate.z) = decide ((s.readReg64 (.gpr rm)).toNat < (s.readReg64 (.gpr rn)).toNat) ∧
    ConditionHolds .LS s'.pstate = decide ((s.readReg64 (.gpr rn)).toNat ≤ (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · change ((AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2.c &&
      !((AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2.z)) = _
    exact cmp_hi_flag (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm))
  · simp only [ConditionHolds, Arm64.State.advancePC, Arm64.State.setPState]
    change (!((AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2.c &&
      !((AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1 == 0#64))) = _
    rw [cmp_hi_flag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

private theorem step_ccmp_ls_reg (prog : Arm64.Program) (s : Arm64.State)
    (rn rm : BitVec 5)
    (hls : ConditionHolds .LS s.pstate =
      decide ((s.readReg64 (.gpr 9#5)).toNat ≤ (s.readReg64 (.gpr rn)).toNat)) :
    let s' := prog.evalInst (.condCompareReg .W64 true (.gpr rn) (.gpr rm) 0x2#4 .LS) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    ConditionHolds .CS s'.pstate =
      !(decide ((s.readReg64 (.gpr 9#5)).toNat ≤ (s.readReg64 (.gpr rn)).toNat) &&
        decide ((s.readReg64 (.gpr rn)).toNat < (s.readReg64 (.gpr rm)).toNat)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondCompare, hls]
  refine ⟨by split <;> rfl, by split <;> rfl, by split <;> rfl, by split <;> rfl,
    fun _ => by split <;> rfl, ?_⟩
  simp only [ConditionHolds]
  by_cases hact : (s.readReg64 (.gpr 9#5)).toNat ≤ (s.readReg64 (.gpr rn)).toNat
  · simp only [hact, decide_true, ↓reduceIte, Bool.true_and, Arm64.State.advancePC,
      Arm64.State.setPState, evalAddSub, Arm64.State.readReg]
    change (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2.c = _
    rw [subs64_c_eq]
    by_cases hlt : (s.readReg64 (.gpr rn)).toNat < (s.readReg64 (.gpr rm)).toNat
    · simp [hlt]
    · have hle : (s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat := by omega
      simp [hle, hlt]
  · simp only [hact, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
      Arm64.State.advancePC, Arm64.State.setPState]
    decide

private theorem step_cinc_lo_same (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSINC (.gpr rd) (.gpr rd) (.gpr rd) .CS) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) =
      (if !(ConditionHolds .CS s.pstate) then s.readReg64 (.gpr rd) + 1#64 else s.readReg64 (.gpr rd)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.condSelect .W64 .CSINC (.gpr rd) (.gpr rd) (.gpr rd) .CS) s =
      (s.writeReg64 (.gpr rd)
        (if !(ConditionHolds .CS s.pstate) then s.readReg64 (.gpr rd) + 1#64 else s.readReg64 (.gpr rd))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg, Arm64.State.readReg]
    by_cases hc : s.pstate.c <;> simp [hc]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_udiv (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) (hrm : s.readReg64 (.gpr rm) ≠ 0#64) :
    let s' := prog.evalInst (.dataProc2 .W64 .UDIV (.gpr rd) (.gpr rn) (.gpr rm)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) / s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hne : (s.readReg64 (.gpr rm) == 0#64) = false := beq_eq_false_iff_ne.mpr hrm
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, hne, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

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
    ⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩ ::
    ⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩ ::
    loopAccesses m a (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
   ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
   ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] ++
    loopAccesses m a 0 (validatorsCount m a) ++
    [⟨false, addr (a.config + churnLimitQuotientOffset), 8⟩,
     ⟨false, addr (a.config + minPerEpochChurnLimitOffset), 8⟩,
     ⟨true, addr a.out, 8⟩]

private def loopSteps (rem : Nat) : Nat :=
  9 + 9 * rem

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
      idx + rem ≤ validatorsCount m a →
      Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) →
      acc ∈ loopAccesses m a idx rem →
      ∀ p ∈ DataAccess.addresses acc, spec.readable m a p := by
  intro rem
  induction rem with
  | zero => intro idx acc _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro idx acc hsum hfit_part ha p hp
    simp only [loopAccesses, List.mem_cons] at ha
    have hidx : idx < validatorsCount m a := by omega
    rcases ha with rfl | rfl | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hfit_v : Fits (validatorAddr m a idx + validatorActivationEpochOffset) 8 := by
        unfold Fits at hfit_part ⊢
        have hmul : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
          calc validatorMemBytes * idx + validatorMemBytes
              = validatorMemBytes * idx + validatorMemBytes * 1 := by rw [Nat.mul_one]
            _ = validatorMemBytes * (idx + 1) := by rw [← Nat.mul_add]
            _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hidx
        unfold validatorAddr validatorAddrAt validatorMemBytes validatorActivationEpochOffset at *
        have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
        rw [hvpo] at hfit_part; omega
      rw [addr_add_nat _ j (by unfold Fits at hfit_v; omega)]
      exact Or.inr (Or.inl (within_validator_field m a hfit_part hidx validatorActivationEpochOffset (by decide) j hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hfit_v : Fits (validatorAddr m a idx + validatorExitEpochOffset) 8 := by
        unfold Fits at hfit_part ⊢
        have hmul : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
          calc validatorMemBytes * idx + validatorMemBytes
              = validatorMemBytes * idx + validatorMemBytes * 1 := by rw [Nat.mul_one]
            _ = validatorMemBytes * (idx + 1) := by rw [← Nat.mul_add]
            _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hidx
        unfold validatorAddr validatorAddrAt validatorMemBytes validatorExitEpochOffset at *
        have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
        rw [hvpo] at hfit_part; omega
      rw [addr_add_nat _ j (by unfold Fits at hfit_v; omega)]
      exact Or.inr (Or.inl (within_validator_field m a hfit_part hidx validatorExitEpochOffset (by decide) j hj))
    · exact ih (idx + 1) acc (by omega) hfit_part hrest p hp

/-! ### Tail & Loop Execution -/

private theorem tail_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hfit_cfg : Fits a.config configSize)
    (hfit_out : Fits a.out 8)
    (hq_pos : 0 < churnLimitQuotient m a)
    (hcanR_cfg : ∀ p, Within a.config configSize p → e.state.mem.canRead p 1 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 9)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.config)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (activeCount m a))
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 8 ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (a.config + churnLimitQuotientOffset), 8⟩,
         ⟨false, addr (a.config + minPerEpochChurnLimitOffset), 8⟩,
         ⟨true, addr a.out, 8⟩] ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a)) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  have hact_lt : activeCount m a < 2 ^ 64 := activeCount_lt m a
  have hq_lt : churnLimitQuotient m a < 2 ^ 64 := u64At_lt m _
  have hmin_lt : minPerEpochChurnLimit m a < 2 ^ 64 := u64At_lt m _
  -- +9: ldr x9, [x1, #0xa0] (churnLimitQuotient)
  have hf9 : e.prog.fetchMem s.mem s.pc = some iLdrQuot := by
    rw [hpc, fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset + 9)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt9 a.preset
  have hea9 : s.readReg64 (.gpr 1#5) + 0xa0#64 = addr (a.config + churnLimitQuotientOffset) := by
    rw [hx1]
    have hsum : a.config + churnLimitQuotientOffset < 2 ^ 64 := by
      unfold Fits at hfit_cfg; unfold churnLimitQuotientOffset configSize at *; omega
    exact addr_add_nat a.config churnLimitQuotientOffset hsum
  have hcan9 : s.mem.canRead (addr (a.config + churnLimitQuotientOffset)) 8 = true := by
    rw [hmem]
    exact canRead8_of_canRead1 _ _ (fun j hj => by
      have hk : a.config + churnLimitQuotientOffset + j < 2 ^ 64 := by
        unfold Fits at hfit_cfg; unfold churnLimitQuotientOffset configSize at *; omega
      rw [addr_add_nat _ j hk]
      exact hcanR_cfg _ (within_config_field a hfit_cfg churnLimitQuotientOffset config_quot_offset_fits j hj))
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrQuot s := ⟨_, rfl⟩
  have hs1_st := step_ldr_off e.prog s 9#5 1#5 (by decide) 0xa0#64 (addr (a.config + churnLimitQuotientOffset)) hea9 hcan9
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x9_0, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 10)) := by
    rw [hs1_pc0, hpc]; exact pc_step e.base (loopBase a.preset + 9)
  have hs1_mem : s1.mem = e.state.mem := hs1_mem0.trans hmem
  have hs1_run : s1.status = .Running := hs1_run0.trans hrun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp0.trans hsp
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_reg 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_reg 2#5 (by decide), hx2]
  have hs1_x6 : s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (activeCount m a) := by
    rw [hs1_reg 6#5 (by decide), hx6]
  have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (churnLimitQuotient m a) := by
    rw [hs1_x9_0, hmem]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]
    rfl
  have hs1_x9_nz : s1.readReg64 (.gpr 9#5) ≠ 0#64 := by
    rw [hs1_x9]
    intro hz
    have h0 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, BitVec.toNat_zero] at h0
    omega
  -- +10: udiv x6, x6, x9
  have hf10 : e.prog.fetchMem s1.mem s1.pc = some iUdiv := by
    rw [hs1_pc, fetch_at e a.preset s1.mem himg (hs1_mem ▸ hlod) (loopBase a.preset + 10)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt10 a.preset
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iUdiv s1 := ⟨_, rfl⟩
  have hs2_st := step_udiv e.prog s1 6#5 6#5 9#5 (by decide) hs1_x9_nz
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x6_0, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 11)) := by
    rw [hs2_pc0, hs1_pc]; exact pc_step e.base (loopBase a.preset + 10)
  have hs2_mem : s2.mem = e.state.mem := hs2_mem0.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.config := by rw [hs2_reg 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_reg 2#5 (by decide), hs1_x2]
  have hdiv_lt : activeCount m a / churnLimitQuotient m a < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hact_lt
  have hs2_x6 : s2.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (activeCount m a / churnLimitQuotient m a) := by
    rw [hs2_x6_0, hs1_x6, hs1_x9]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hact_lt, Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt hdiv_lt]
  -- +11: ldr x9, [x1, #0x98] (minPerEpochChurnLimit)
  have hf11 : e.prog.fetchMem s2.mem s2.pc = some iLdrMin := by
    rw [hs2_pc, fetch_at e a.preset s2.mem himg (hs2_mem ▸ hlod) (loopBase a.preset + 11)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt11 a.preset
  have hea11 : s2.readReg64 (.gpr 1#5) + 0x98#64 = addr (a.config + minPerEpochChurnLimitOffset) := by
    rw [hs2_x1]
    have hsum : a.config + minPerEpochChurnLimitOffset < 2 ^ 64 := by
      unfold Fits at hfit_cfg; unfold minPerEpochChurnLimitOffset configSize at *; omega
    exact addr_add_nat a.config minPerEpochChurnLimitOffset hsum
  have hcan11 : s2.mem.canRead (addr (a.config + minPerEpochChurnLimitOffset)) 8 = true := by
    rw [hs2_mem]
    exact canRead8_of_canRead1 _ _ (fun j hj => by
      have hk : a.config + minPerEpochChurnLimitOffset + j < 2 ^ 64 := by
        unfold Fits at hfit_cfg; unfold minPerEpochChurnLimitOffset configSize at *; omega
      rw [addr_add_nat _ j hk]
      exact hcanR_cfg _ (within_config_field a hfit_cfg minPerEpochChurnLimitOffset config_min_offset_fits j hj))
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iLdrMin s2 := ⟨_, rfl⟩
  have hs3_st := step_ldr_off e.prog s2 9#5 1#5 (by decide) 0x98#64 (addr (a.config + minPerEpochChurnLimitOffset)) hea11 hcan11
  rw [← hs3] at hs3_st
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x9_0, hs3_reg⟩ := hs3_st
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 12)) := by
    rw [hs3_pc0, hs2_pc]; exact pc_step e.base (loopBase a.preset + 11)
  have hs3_mem : s3.mem = e.state.mem := hs3_mem0.trans hs2_mem
  have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
  have hs3_sp : s3.sp = e.state.sp := hs3_sp0.trans hs2_sp
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := by rw [hs3_reg 2#5 (by decide), hs2_x2]
  have hs3_x6 : s3.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (activeCount m a / churnLimitQuotient m a) := by
    rw [hs3_reg 6#5 (by decide), hs2_x6]
  have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (minPerEpochChurnLimit m a) := by
    rw [hs3_x9_0, hs2_mem]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt]
    rfl
  -- +12: cmp x6, x9
  have hf12 : e.prog.fetchMem s3.mem s3.pc = some iCmpMin := by
    rw [hs3_pc, fetch_at e a.preset s3.mem himg (hs3_mem ▸ hlod) (loopBase a.preset + 12)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt12 a.preset
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iCmpMin s3 := ⟨_, rfl⟩
  have hs4_st := step_cmp e.prog s3 6#5 9#5
  rw [← hs4] at hs4_st
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_hi0, _, hs4_reg⟩ := hs4_st
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 13)) := by
    rw [hs4_pc0, hs3_pc]; exact pc_step e.base (loopBase a.preset + 12)
  have hs4_mem : s4.mem = e.state.mem := hs4_mem0.trans hs3_mem
  have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
  have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := by rw [hs4_reg 2#5, hs3_x2]
  have hs4_x6 : s4.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (activeCount m a / churnLimitQuotient m a) := by
    rw [hs4_reg 6#5, hs3_x6]
  have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (minPerEpochChurnLimit m a) := by
    rw [hs4_reg 9#5, hs3_x9]
  have hs4_hi : (s4.pstate.c && !s4.pstate.z) =
      decide (minPerEpochChurnLimit m a < activeCount m a / churnLimitQuotient m a) := by
    rw [hs4_hi0, hs3_x6, hs3_x9, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hmin_lt, Nat.mod_eq_of_lt hdiv_lt]
  -- +13: csel x6, x6, x9, hi
  have hf13 : e.prog.fetchMem s4.mem s4.pc = some iCsel := by
    rw [hs4_pc, fetch_at e a.preset s4.mem himg (hs4_mem ▸ hlod) (loopBase a.preset + 13)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt13 a.preset
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iCsel s4 := ⟨_, rfl⟩
  have hs5_st := step_csel_hi e.prog s4 6#5 6#5 9#5 (by decide)
  rw [← hs5] at hs5_st
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x6_0, hs5_reg⟩ := hs5_st
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 14)) := by
    rw [hs5_pc0, hs4_pc]; exact pc_step e.base (loopBase a.preset + 13)
  have hs5_mem : s5.mem = e.state.mem := hs5_mem0.trans hs4_mem
  have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
  have hs5_sp : s5.sp = e.state.sp := hs5_sp0.trans hs4_sp
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by rw [hs5_reg 2#5 (by decide), hs4_x2]
  have hs5_x6 : s5.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    rw [hs5_x6_0, hs4_hi, hs4_x6, hs4_x9]
    unfold expectedChurnLimit
    by_cases hgt : minPerEpochChurnLimit m a < activeCount m a / churnLimitQuotient m a
    · simp only [hgt, decide_true, ite_true]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · simp only [hgt, decide_false, Bool.false_eq_true, ite_false]
      exact congrArg (BitVec.ofNat 64) (by omega)
  -- +14: str x6, [x2]
  have hf14 : e.prog.fetchMem s5.mem s5.pc = some iStrOut := by
    rw [hs5_pc, fetch_at e a.preset s5.mem himg (hs5_mem ▸ hlod) (loopBase a.preset + 14)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt14 a.preset
  have hea14 : s5.readReg64 (.gpr 2#5) + 0#64 = addr a.out := by rw [hs5_x2, BitVec.add_zero]
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iStrOut s5 := ⟨_, rfl⟩
  have hs6_st := step_str_off e.prog s5 6#5 2#5 0#64 (addr a.out)
    (BitVec.ofNat 64 (expectedChurnLimit m a)) hea14 hs5_x6 (hs5_mem ▸ hcanW_out)
  rw [← hs6] at hs6_st
  obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_reg⟩ := hs6_st
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 15)) := by
    rw [hs6_pc0, hs5_pc]; exact pc_step e.base (loopBase a.preset + 14)
  have hs6_mem : s6.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a)) := by
    rw [hs6_mem0, hs5_mem]
  have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
  have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
  have hlod6 : e.prog.CodeLoaded s6.mem := by
    rw [hs6_mem]
    have hbase_eq : e.prog.base = e.base := by rw [himg]; rfl
    have hlen_eq : e.prog.code.length = e.textBytes := by
      rw [himg, htb]
      exact (ofWords_code_length e.base (presetWords a.preset).toList).trans (by
        cases a.preset <;> simp [presetWords])
    refine codeLoaded_write64_outside hlod hbase_eq hlen_eq a.out _ hfit_out ?_
    intro p hp him
    exact hdataApart p hp him
  -- +15: mov x0, #0
  have hf15 : e.prog.fetchMem s6.mem s6.pc = some iRetMov0 := by
    rw [hs6_pc, fetch_at e a.preset s6.mem himg hlod6 (loopBase a.preset + 15)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt15 a.preset
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iRetMov0 s6 := ⟨_, rfl⟩
  have hs7_st := step_movz e.prog s6 0#5 (by decide) 0#16 0
  rw [← hs7] at hs7_st
  obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, hs7_x0, hs7_reg⟩ := hs7_st
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 16)) := by
    rw [hs7_pc0, hs6_pc]; exact pc_step e.base (loopBase a.preset + 15)
  have hs7_mem : s7.mem = s6.mem := hs7_mem0
  have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
  have hs7_sp : s7.sp = e.state.sp := hs7_sp0.trans hs6_sp
  have hlod7 : e.prog.CodeLoaded s7.mem := hs7_mem ▸ hlod6
  -- +16: ret
  have hf16 : e.prog.fetchMem s7.mem s7.pc = some iRet := by
    rw [hs7_pc, fetch_at e a.preset s7.mem himg hlod7 (loopBase a.preset + 16)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt16 a.preset
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iRet s7 := ⟨_, rfl⟩
  have hs8_st := step_ret e.prog s7
  rw [← hs8] at hs8_st
  obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_reg⟩ := hs8_st
  -- Assemble DWalk
  have hw8 : DWalk e.prog e.mkEvent 0 s7 s8 [e.mkEvent iRet s7] := by
    rw [hs8]
    exact DWalk.last hs7_run hf16 rfl (by rw [← hs8, hs8_run0]; exact hs7_run)
  have hw7 : DWalk e.prog e.mkEvent 0 s6 s8 [e.mkEvent iRetMov0 s6, e.mkEvent iRet s7] :=
    dwalk_step_nc hs6_run hf15 rfl rfl (hs7 ▸ hw8)
  have hw6 : DWalk e.prog e.mkEvent 0 s5 s8
      [e.mkEvent iStrOut s5, e.mkEvent iRetMov0 s6, e.mkEvent iRet s7] :=
    dwalk_step_nc hs5_run hf14 rfl rfl (hs6 ▸ hw7)
  have hw5 : DWalk e.prog e.mkEvent 0 s4 s8
      [e.mkEvent iCsel s4, e.mkEvent iStrOut s5, e.mkEvent iRetMov0 s6, e.mkEvent iRet s7] :=
    dwalk_step_nc hs4_run hf13 rfl rfl (hs5 ▸ hw6)
  have hw4 : DWalk e.prog e.mkEvent 0 s3 s8
      [e.mkEvent iCmpMin s3, e.mkEvent iCsel s4, e.mkEvent iStrOut s5, e.mkEvent iRetMov0 s6, e.mkEvent iRet s7] :=
    dwalk_step_nc hs3_run hf12 rfl rfl (hs4 ▸ hw5)
  have hw3 : DWalk e.prog e.mkEvent 0 s2 s8
      [e.mkEvent iLdrMin s2, e.mkEvent iCmpMin s3, e.mkEvent iCsel s4, e.mkEvent iStrOut s5,
       e.mkEvent iRetMov0 s6, e.mkEvent iRet s7] :=
    dwalk_step_nc hs2_run hf11 rfl rfl (hs3 ▸ hw4)
  have hw2 : DWalk e.prog e.mkEvent 0 s1 s8
      [e.mkEvent iUdiv s1, e.mkEvent iLdrMin s2, e.mkEvent iCmpMin s3, e.mkEvent iCsel s4,
       e.mkEvent iStrOut s5, e.mkEvent iRetMov0 s6, e.mkEvent iRet s7] :=
    dwalk_step_nc hs1_run hf10 rfl rfl (hs2 ▸ hw3)
  have hw1 : DWalk e.prog e.mkEvent 0 s s8
      [e.mkEvent iLdrQuot s, e.mkEvent iUdiv s1, e.mkEvent iLdrMin s2, e.mkEvent iCmpMin s3,
       e.mkEvent iCsel s4, e.mkEvent iStrOut s5, e.mkEvent iRetMov0 s6, e.mkEvent iRet s7] :=
    dwalk_step_nc hrun hf9 rfl rfl (hs1 ▸ hw2)
  have hev9 : e.mkEvent iLdrQuot s = ⟨s.pc, e.state.sp, [⟨false, addr (a.config + churnLimitQuotientOffset), 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea9, hsp]
  have hev10 : e.mkEvent iUdiv s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
  have hev11 : e.mkEvent iLdrMin s2 = ⟨s2.pc, e.state.sp, [⟨false, addr (a.config + minPerEpochChurnLimitOffset), 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea11, hs2_sp]
  have hev12 : e.mkEvent iCmpMin s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
  have hev13 : e.mkEvent iCsel s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
  have hev14 : e.mkEvent iStrOut s5 = ⟨s5.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea14, hs5_sp]
  have hev15 : e.mkEvent iRetMov0 s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
  have hev16 : e.mkEvent iRet s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
  have hsaved' : ∀ k, 19 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : (BitVec.ofNat 5 k) ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have hne6 : (BitVec.ofNat 5 k) ≠ 6#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have hne9 : (BitVec.ofNat 5 k) ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    simpa [argReg] using
      (hs8_reg (BitVec.ofNat 5 k)).trans
        ((hs7_reg (BitVec.ofNat 5 k) hne0).trans
          ((hs6_reg (BitVec.ofNat 5 k)).trans
            ((hs5_reg (BitVec.ofNat 5 k) hne6).trans
              ((hs4_reg (BitVec.ofNat 5 k)).trans
                ((hs3_reg (BitVec.ofNat 5 k) hne9).trans
                  ((hs2_reg (BitVec.ofNat 5 k) hne6).trans
                    ((hs1_reg (BitVec.ofNat 5 k) hne9).trans (hsaved k hk1 hk2))))))))
  have hx18' : s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    simpa [argReg] using
      (hs8_reg 18#5).trans
        ((hs7_reg 18#5 (by decide)).trans
          ((hs6_reg 18#5).trans
            ((hs5_reg 18#5 (by decide)).trans
              ((hs4_reg 18#5).trans
                ((hs3_reg 18#5 (by decide)).trans
                  ((hs2_reg 18#5 (by decide)).trans
                    ((hs1_reg 18#5 (by decide)).trans hx18)))))))
  have hx30' : s7.readReg64 (.gpr 30#5) = ret e := by
    rw [hs7_reg 30#5 (by decide), hs6_reg 30#5, hs5_reg 30#5 (by decide),
      hs4_reg 30#5, hs3_reg 30#5 (by decide), hs2_reg 30#5 (by decide),
      hs1_reg 30#5 (by decide), hx30]
  refine ⟨s8, _, hw1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsaved', hx18', ?_⟩
  · simp only [hev9, hev10, hev11, hev12, hev13, hev14, hev15, hev16,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
  · simp [calls, hev9, hev10, hev11, hev12, hev13, hev14, hev15, hev16]
  · simp only [hev9, hev10, hev11, hev12, hev13, hev14, hev15, hev16]
    exact stackUse_eq_zero_of_sp e _ (by simp)
  · rw [hs8_mem0, hs7_mem, hs6_mem]
  · rw [hs8_run0, hs7_run]
  · rw [hs8_pc0, hx30']
  · rw [hs8_sp0, hs7_sp]
  · change s8.readReg64 (.gpr 0#5) = 0#64
    rw [hs8_reg 0#5, hs7_x0]; rfl

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hfit_cfg : Fits a.config configSize)
    (hfit_out : Fits a.out 8)
    (hq_pos : 0 < churnLimitQuotient m a)
    (hcanR_part : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      e.state.mem.canRead p 1 = true)
    (hcanR_cfg : ∀ p, Within a.config configSize p → e.state.mem.canRead p 1 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem) :
    ∀ (rem idx acc : Nat) (s : Arm64.State),
      idx + rem = validatorsCount m a →
      activeCountRem a.preset m a.state idx rem acc = activeCount m a →
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) →
      s.mem = e.state.mem →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 1#5) = addr a.config →
      s.readReg64 (.gpr 2#5) = addr a.out →
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) →
      s.readReg64 (.gpr 4#5) = addr (validatorAddr m a idx) →
      s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (.gpr 30#5) = ret e →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        evs.flatMap Event.accesses = loopAccesses m a idx rem ++
          [⟨false, addr (a.config + churnLimitQuotientOffset), 8⟩,
           ⟨false, addr (a.config + minPerEpochChurnLimitOffset), 8⟩,
           ⟨true, addr a.out, 8⟩] ∧
        evs.length = loopSteps rem ∧
        calls e evs = [] ∧
        stackUse e evs = 0 ∧
        f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (expectedChurnLimit m a)) ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        f.readReg64 (argReg 0) = 0#64 := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s _ hacc hrun hpc hmem hsp hx1 hx2 _ _ hx5 hx6 hsaved hx18 hx30
    have hacc_eq : acc = activeCount m a := by simpa [activeCountRem] using hacc
    -- +0: cbz x5, +0x24 -> loopBase + 9
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzExit := by
      rw [hpc, show loopBase a.preset = loopBase a.preset + 0 from rfl,
        fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset + 0)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt0 a.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzExit s := ⟨_, rfl⟩
    have hs1_st := step_cbz e.prog s 5#5 0x24#64
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_reg⟩ := hs1_st
    have hzero : (s.readReg64 (.gpr 5#5) == 0#64) = true := by rw [hx5]; decide
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 9)) := by
      simp only [hs1_pc_raw, hzero, ite_true, hpc]
      exact pc_jump e.base (loopBase a.preset) 9
    have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
    have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_reg 1#5, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_reg 2#5, hx2]
    have hs1_x6 : s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (activeCount m a) := by
      rw [hs1_reg 6#5, hx6, hacc_eq]
    have hs1_saved : ∀ k, 19 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; simpa [argReg] using (hs1_reg (BitVec.ofNat 5 k)).trans (hsaved k hk1 hk2)
    have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      simpa [argReg] using (hs1_reg 18#5).trans hx18
    have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e := (hs1_reg 30#5).trans hx30
    obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl,
      hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
      tail_eval e m a himg hmk htb hmem0 hfit_cfg hfit_out hq_pos hcanR_cfg hcanW_out hdataApart hlod
        s1 hs1_run hs1_pc hs1_mem hs1_sp hs1_x1 hs1_x2 hs1_x6 hs1_saved hs1_x18 hs1_x30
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
    intro idx acc s hidx_rem hacc hrun hpc hmem hsp hx1 hx2 hx3 hx4 hx5 hx6 hsaved hx18 hx30
    have hidx_v : idx < validatorsCount m a := by omega
    have hrem_nz : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
    have hrem_lt : rem + 1 < 2 ^ 64 := by
      have hv_lt : validatorsCount m a < 2 ^ 64 := u64At_lt m _
      omega
    have hcur_lt : currentEpoch m a < 2 ^ 64 := by
      unfold currentEpoch currentEpochAt
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u64At_lt m _)
    have hact_lt : validatorActivationEpoch m a idx < 2 ^ 64 := by
      unfold validatorActivationEpoch validatorActivationEpochAt; exact u64At_lt m _
    have hex_lt : validatorExitEpoch m a idx < 2 ^ 64 := by
      unfold validatorExitEpoch validatorExitEpochAt; exact u64At_lt m _
    -- +0: cbz x5, +0x24 (not taken since rem + 1 ≠ 0)
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzExit := by
      rw [hpc, show loopBase a.preset = loopBase a.preset + 0 from rfl,
        fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset + 0)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt0 a.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzExit s := ⟨_, rfl⟩
    have hs1_st := step_cbz e.prog s 5#5 0x24#64
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_reg⟩ := hs1_st
    have hnz : (s.readReg64 (.gpr 5#5) == 0#64) = false := by
      rw [hx5]
      apply beq_eq_false_iff_ne.mpr
      intro h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt, BitVec.toNat_zero] at ht
      omega
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 1)) := by
      simp only [hs1_pc_raw, hnz, Bool.false_eq_true, ite_false, hpc]
      exact pc_step e.base (loopBase a.preset)
    have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
    have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_reg 1#5, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_reg 2#5, hx2]
    have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs1_reg 3#5, hx3]
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = addr (validatorAddr m a idx) := by rw [hs1_reg 4#5, hx4]
    have hs1_x5 : s1.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs1_reg 5#5, hx5]
    have hs1_x6 : s1.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc := by rw [hs1_reg 6#5, hx6]
    have hmul_idx : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
      calc validatorMemBytes * idx + validatorMemBytes
          = validatorMemBytes * idx + validatorMemBytes * 1 := by rw [Nat.mul_one]
        _ = validatorMemBytes * (idx + 1) := by rw [← Nat.mul_add]
        _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hidx_v
    have hfit_v_sum : validatorAddr m a idx + validatorMemBytes ≤ 2 ^ 64 := by
      unfold Fits at hfit_part
      unfold validatorAddr validatorAddrAt validatorMemBytes at *
      have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
      rw [hvpo] at hfit_part; omega
    -- +1: ldr x9, [x4, #0x68] (activation_epoch)
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iLdrAct := by
      rw [hs1_pc, fetch_at e a.preset s1.mem himg (hs1_mem ▸ hlod) (loopBase a.preset + 1)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt1 a.preset
    have hea1 : s1.readReg64 (.gpr 4#5) + 0x68#64 = addr (validatorAddr m a idx + validatorActivationEpochOffset) := by
      rw [hs1_x4]
      exact addr_add_nat (validatorAddr m a idx) validatorActivationEpochOffset (by
        unfold validatorActivationEpochOffset validatorMemBytes at *; omega)
    have hcan1 : s1.mem.canRead (addr (validatorAddr m a idx + validatorActivationEpochOffset)) 8 = true := by
      rw [hs1_mem]
      exact canRead8_of_canRead1 _ _ (fun j hj => by
        have hk : validatorAddr m a idx + validatorActivationEpochOffset + j < 2 ^ 64 := by
          unfold validatorActivationEpochOffset validatorMemBytes at *; omega
        rw [addr_add_nat _ j hk]
        exact hcanR_part _ (within_validator_field m a hfit_part hidx_v validatorActivationEpochOffset (by decide) j hj))
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrAct s1 := ⟨_, rfl⟩
    have hs2_st := step_ldr_off e.prog s1 9#5 4#5 (by decide) 0x68#64
      (addr (validatorAddr m a idx + validatorActivationEpochOffset)) hea1 hcan1
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x9_0, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 2)) := by
      rw [hs2_pc0, hs1_pc]; exact pc_step e.base (loopBase a.preset + 1)
    have hs2_mem : s2.mem = e.state.mem := hs2_mem0.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
    have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs2_reg 3#5 (by decide), hs1_x3]
    have hs2_x4 : s2.readReg64 (.gpr 4#5) = addr (validatorAddr m a idx) := by
      rw [hs2_reg 4#5 (by decide), hs1_x4]
    have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs2_x9_0, hs1_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hact_lt]
      rfl
    -- +2: ldr x10, [x4, #0x70] (exit_epoch)
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iLdrExit := by
      rw [hs2_pc, fetch_at e a.preset s2.mem himg (hs2_mem ▸ hlod) (loopBase a.preset + 2)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt2 a.preset
    have hea2 : s2.readReg64 (.gpr 4#5) + 0x70#64 = addr (validatorAddr m a idx + validatorExitEpochOffset) := by
      rw [hs2_x4]
      exact addr_add_nat (validatorAddr m a idx) validatorExitEpochOffset (by
        unfold validatorExitEpochOffset validatorMemBytes at *; omega)
    have hcan2 : s2.mem.canRead (addr (validatorAddr m a idx + validatorExitEpochOffset)) 8 = true := by
      rw [hs2_mem]
      exact canRead8_of_canRead1 _ _ (fun j hj => by
        have hk : validatorAddr m a idx + validatorExitEpochOffset + j < 2 ^ 64 := by
          unfold validatorExitEpochOffset validatorMemBytes at *; omega
        rw [addr_add_nat _ j hk]
        exact hcanR_part _ (within_validator_field m a hfit_part hidx_v validatorExitEpochOffset (by decide) j hj))
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iLdrExit s2 := ⟨_, rfl⟩
    have hs3_st := step_ldr_off e.prog s2 10#5 4#5 (by decide) 0x70#64
      (addr (validatorAddr m a idx + validatorExitEpochOffset)) hea2 hcan2
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x10_0, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 3)) := by
      rw [hs3_pc0, hs2_pc]; exact pc_step e.base (loopBase a.preset + 2)
    have hs3_mem : s3.mem = e.state.mem := hs3_mem0.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp := hs3_sp0.trans hs2_sp
    have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs3_reg 3#5 (by decide), hs2_x3]
    have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs3_reg 9#5 (by decide), hs2_x9]
    have hs3_x10 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
      rw [hs3_x10_0, hs2_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex_lt]
      rfl
    -- +3: cmp x9, x3
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some iCmpAct := by
      rw [hs3_pc, fetch_at e a.preset s3.mem himg (hs3_mem ▸ hlod) (loopBase a.preset + 3)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt3 a.preset
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iCmpAct s3 := ⟨_, rfl⟩
    have hs4_st := step_cmp e.prog s3 9#5 3#5
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_ls0, hs4_reg⟩ := hs4_st
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 4)) := by
      rw [hs4_pc0, hs3_pc]; exact pc_step e.base (loopBase a.preset + 3)
    have hs4_mem : s4.mem = e.state.mem := hs4_mem0.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
    have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) := by rw [hs4_reg 3#5, hs3_x3]
    have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs4_reg 9#5, hs3_x9]
    have hs4_x10 : s4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
      rw [hs4_reg 10#5, hs3_x10]
    have hs4_ls : ConditionHolds .LS s4.pstate =
        decide ((s4.readReg64 (.gpr 9#5)).toNat ≤ (s4.readReg64 (.gpr 3#5)).toNat) := by
      rw [hs4_ls0, hs4_reg 9#5, hs4_reg 3#5]
    -- +4: ccmp x3, x10, #0x2, ls
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some iCcmpExit := by
      rw [hs4_pc, fetch_at e a.preset s4.mem himg (hs4_mem ▸ hlod) (loopBase a.preset + 4)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt4 a.preset
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iCcmpExit s4 := ⟨_, rfl⟩
    have hs5_st := step_ccmp_ls_reg e.prog s4 3#5 10#5 hs4_ls
    rw [← hs5] at hs5_st
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_reg, hs5_cs0⟩ := hs5_st
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 5)) := by
      rw [hs5_pc0, hs4_pc]; exact pc_step e.base (loopBase a.preset + 4)
    have hs5_mem : s5.mem = e.state.mem := hs5_mem0.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp := hs5_sp0.trans hs4_sp
    have hs5_cs : (!(ConditionHolds .CS s5.pstate)) = isActiveAt a.preset m a.state idx := by
      rw [hs5_cs0, Bool.not_not, hs4_x9, hs4_x3, hs4_x10,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hact_lt, Nat.mod_eq_of_lt hcur_lt, Nat.mod_eq_of_lt hex_lt]
      apply Bool.eq_iff_iff.mpr
      simp only [isActiveAt, Bool.and_eq_true, decide_eq_true_eq,
        validatorActivationEpoch, validatorExitEpoch, currentEpoch]
      exact ⟨fun ⟨h1, h2⟩ => ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩,
        fun ⟨h1, h2⟩ => ⟨decide_eq_true h1, decide_eq_true h2⟩⟩
    -- +5: cinc x6, x6, lo (csinc x6, x6, x6, cs)
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some iCincAcc := by
      rw [hs5_pc, fetch_at e a.preset s5.mem himg (hs5_mem ▸ hlod) (loopBase a.preset + 5)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt5 a.preset
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iCincAcc s5 := ⟨_, rfl⟩
    have hs6_st := step_cinc_lo_same e.prog s5 6#5 (by decide)
    rw [← hs6] at hs6_st
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x6_0, hs6_reg⟩ := hs6_st
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 6)) := by
      rw [hs6_pc0, hs5_pc]; exact pc_step e.base (loopBase a.preset + 5)
    have hs6_mem : s6.mem = e.state.mem := hs6_mem0.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
    let acc' := if isActiveAt a.preset m a.state idx then acc + 1 else acc
    have hs5_x6 : s5.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc := by
      rw [hs5_reg 6#5, hs4_reg 6#5, hs3_reg 6#5 (by decide), hs2_reg 6#5 (by decide), hs1_x6]
    have hs6_x6 : s6.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc' := by
      rw [hs6_x6_0, hs5_cs, hs5_x6]
      dsimp only [acc']
      split
      · rw [BitVec.ofNat_add]
      · rfl
    -- +6: add x4, x4, #0x80
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some iAddCur := by
      rw [hs6_pc, fetch_at e a.preset s6.mem himg (hs6_mem ▸ hlod) (loopBase a.preset + 6)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt6 a.preset
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iAddCur s6 := ⟨_, rfl⟩
    have hs7_st := step_add_imm e.prog s6 4#5 4#5 (by decide) 0x80#12
    rw [← hs7] at hs7_st
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, hs7_x4_0, hs7_reg⟩ := hs7_st
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)) := by
      rw [hs7_pc0, hs6_pc]; exact pc_step e.base (loopBase a.preset + 6)
    have hs7_mem : s7.mem = e.state.mem := hs7_mem0.trans hs6_mem
    have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
    have hs7_sp : s7.sp = e.state.sp := hs7_sp0.trans hs6_sp
    have hs6_x4 : s6.readReg64 (.gpr 4#5) = addr (validatorAddr m a idx) := by
      rw [hs6_reg 4#5 (by decide), hs5_reg 4#5, hs4_reg 4#5, hs3_reg 4#5 (by decide), hs2_x4]
    have hs7_x4 : s7.readReg64 (.gpr 4#5) = addr (validatorAddr m a (idx + 1)) := by
      rw [hs7_x4_0, hs6_x4]
      apply BitVec.eq_of_toNat_eq
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        show ((0x80#12 : BitVec 12).zeroExtend 64).toNat = 128 from rfl]
      unfold validatorAddr validatorAddrAt validatorMemBytes
      rw [Nat.mod_add_mod]
      exact congrArg (· % 2 ^ 64) (by omega)
    -- +7: sub x5, x5, #1
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some iSubRem := by
      rw [hs7_pc, fetch_at e a.preset s7.mem himg (hs7_mem ▸ hlod) (loopBase a.preset + 7)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt7 a.preset
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iSubRem s7 := ⟨_, rfl⟩
    have hs8_st := step_sub_imm e.prog s7 5#5 5#5 (by decide) 1#12
    rw [← hs8] at hs8_st
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, _, hs8_x5_0, hs8_reg⟩ := hs8_st
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 8)) := by
      rw [hs8_pc0, hs7_pc]; exact pc_step e.base (loopBase a.preset + 7)
    have hs8_mem : s8.mem = e.state.mem := hs8_mem0.trans hs7_mem
    have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
    have hs8_sp : s8.sp = e.state.sp := hs8_sp0.trans hs7_sp
    have hs7_x5 : s7.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (rem + 1) := by
      rw [hs7_reg 5#5 (by decide), hs6_reg 5#5 (by decide), hs5_reg 5#5, hs4_reg 5#5,
        hs3_reg 5#5 (by decide), hs2_reg 5#5 (by decide), hs1_x5]
    have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
      rw [hs8_x5_0, hs7_x5]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [show ((1#12 : BitVec 12).zeroExtend 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      omega
    -- +8: b -0x20 -> loopBase
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some iLoopB := by
      rw [hs8_pc, fetch_at e a.preset s8.mem himg (hs8_mem ▸ hlod) (loopBase a.preset + 8)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt8 a.preset
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iLoopB s8 := ⟨_, rfl⟩
    have hs9_st := step_b e.prog s8 0xffffffffffffffe0#64
    rw [← hs9] at hs9_st
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, _, hs9_reg⟩ := hs9_st
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
      rw [hs9_pc0, hs8_pc]; exact pc_loop_back e.base (loopBase a.preset) (by cases a.preset <;> decide)
    have hs9_mem : s9.mem = e.state.mem := hs9_mem0.trans hs8_mem
    have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
    have hs9_sp : s9.sp = e.state.sp := hs9_sp0.trans hs8_sp
    have hs9_x1 : s9.readReg64 (.gpr 1#5) = addr a.config := by
      rw [hs9_reg 1#5, hs8_reg 1#5 (by decide), hs7_reg 1#5 (by decide), hs6_reg 1#5 (by decide),
        hs5_reg 1#5, hs4_reg 1#5, hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide), hs1_x1]
    have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs9_reg 2#5, hs8_reg 2#5 (by decide), hs7_reg 2#5 (by decide), hs6_reg 2#5 (by decide),
        hs5_reg 2#5, hs4_reg 2#5, hs3_reg 2#5 (by decide), hs2_reg 2#5 (by decide), hs1_x2]
    have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs9_reg 3#5, hs8_reg 3#5 (by decide), hs7_reg 3#5 (by decide), hs6_reg 3#5 (by decide),
        hs5_reg 3#5, hs4_x3]
    have hs9_x4 : s9.readReg64 (.gpr 4#5) = addr (validatorAddr m a (idx + 1)) := by
      rw [hs9_reg 4#5, hs8_reg 4#5 (by decide), hs7_x4]
    have hs9_x5 : s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem := by
      rw [hs9_reg 5#5, hs8_x5]
    have hs9_x6 : s9.readReg64 (.gpr 6#5) = BitVec.ofNat 64 acc' := by
      rw [hs9_reg 6#5, hs8_reg 6#5 (by decide), hs7_reg 6#5 (by decide), hs6_x6]
    have hs9_saved : ∀ k, 19 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have h4 : (BitVec.ofNat 5 k) ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      have h5 : (BitVec.ofNat 5 k) ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      have h6 : (BitVec.ofNat 5 k) ≠ 6#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      have h9 : (BitVec.ofNat 5 k) ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      have h10 : (BitVec.ofNat 5 k) ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
      simpa [argReg] using
        (hs9_reg (BitVec.ofNat 5 k)).trans
          ((hs8_reg (BitVec.ofNat 5 k) h5).trans
            ((hs7_reg (BitVec.ofNat 5 k) h4).trans
              ((hs6_reg (BitVec.ofNat 5 k) h6).trans
                ((hs5_reg (BitVec.ofNat 5 k)).trans
                  ((hs4_reg (BitVec.ofNat 5 k)).trans
                    ((hs3_reg (BitVec.ofNat 5 k) h10).trans
                      ((hs2_reg (BitVec.ofNat 5 k) h9).trans
                        ((hs1_reg (BitVec.ofNat 5 k)).trans (hsaved k hk1 hk2)))))))))
    have hs9_x18 : s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      simpa [argReg] using
        (hs9_reg 18#5).trans
          ((hs8_reg 18#5 (by decide)).trans
            ((hs7_reg 18#5 (by decide)).trans
              ((hs6_reg 18#5 (by decide)).trans
                ((hs5_reg 18#5).trans
                  ((hs4_reg 18#5).trans
                    ((hs3_reg 18#5 (by decide)).trans
                      ((hs2_reg 18#5 (by decide)).trans
                        ((hs1_reg 18#5).trans hx18))))))))
    have hs9_x30 : s9.readReg64 (.gpr 30#5) = ret e := by
      rw [hs9_reg 30#5, hs8_reg 30#5 (by decide), hs7_reg 30#5 (by decide),
        hs6_reg 30#5 (by decide), hs5_reg 30#5, hs4_reg 30#5,
        hs3_reg 30#5 (by decide), hs2_reg 30#5 (by decide), hs1_reg 30#5, hx30]
    have hacc' : activeCountRem a.preset m a.state (idx + 1) rem acc' = activeCount m a := by
      simpa [activeCountRem, acc'] using hacc
    obtain ⟨f, evs_tl, hwalk_tl, hacc_tl, hlen_tl, hcalls_tl, hstack_tl,
      hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
      ih (idx + 1) acc' s9 (by omega) hacc' hs9_run hs9_pc hs9_mem hs9_sp
        hs9_x1 hs9_x2 hs9_x3 hs9_x4 hs9_x5 hs9_x6 hs9_saved hs9_x18 hs9_x30
    -- Assemble 9-step loop iteration
    have hwalk : DWalk e.prog e.mkEvent 0 s f
        ([e.mkEvent iCbzExit s, e.mkEvent iLdrAct s1, e.mkEvent iLdrExit s2,
          e.mkEvent iCmpAct s3, e.mkEvent iCcmpExit s4, e.mkEvent iCincAcc s5,
          e.mkEvent iAddCur s6, e.mkEvent iSubRem s7, e.mkEvent iLoopB s8] ++ evs_tl) := by
      refine dwalk_step_nc hrun hf0 rfl rfl (hs1 ▸
        dwalk_step_nc hs1_run hf1 rfl rfl (hs2 ▸
        dwalk_step_nc hs2_run hf2 rfl rfl (hs3 ▸
        dwalk_step_nc hs3_run hf3 rfl rfl (hs4 ▸
        dwalk_step_nc hs4_run hf4 rfl rfl (hs5 ▸
        dwalk_step_nc hs5_run hf5 rfl rfl (hs6 ▸
        dwalk_step_nc hs6_run hf6 rfl rfl (hs7 ▸
        dwalk_step_nc hs7_run hf7 rfl rfl (hs8 ▸
        dwalk_step_nc hs8_run hf8 rfl rfl (hs9 ▸ hwalk_tl)))))))))
    have hev0 : e.mkEvent iCbzExit s = ⟨s.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hev1 : e.mkEvent iLdrAct s1 =
        ⟨s1.pc, e.state.sp, [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea1, hs1_sp]
    have hev2 : e.mkEvent iLdrExit s2 =
        ⟨s2.pc, e.state.sp, [⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea2, hs2_sp]
    have hev3 : e.mkEvent iCmpAct s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
    have hev4 : e.mkEvent iCcmpExit s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
    have hev5 : e.mkEvent iCincAcc s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
    have hev6 : e.mkEvent iAddCur s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
    have hev7 : e.mkEvent iSubRem s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
    have hev8 : e.mkEvent iLoopB s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
    refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
    · simp only [List.flatMap_cons,
        hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hacc_tl, loopAccesses,
        List.cons_append, List.nil_append]
    · simp only [List.length_append, List.length_cons, List.length_nil, hlen_tl, loopSteps]
      omega
    · rw [calls_append, hcalls_tl, List.append_nil]
      simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
    · rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by
        simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]))]
      exact hstack_tl

/-! ### Full Function Evaluation (Mainnet & Minimal Prologues) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = loopBase a.preset + loopSteps (validatorsCount m a) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  rcases hadm with ⟨⟨_hfix, hadm_base⟩, ⟨v, hv, hvp, himg⟩⟩
  have hlod := hadm_base.loaded
  have hplaced := hadm_base.placed
  have hrun0 := hadm_base.running
  have hpc0 := hadm_base.pc
  have hmem0 := hadm_base.memory
  have hregs0 := hadm_base.argRegs
  have hdataApart := hadm_base.dataApart
  have hreadPerm := hadm_base.readPerm
  have hwritePerm := hadm_base.writePerm
  rcases hent with ⟨_hsa_al, hstate_fit, _hvpo_al, hvpo_min, hfit_part, _hcfg_al, hfit_cfg,
    hq_pos, _hout_al, hfit_out, _hap1, _hap2, _hap3⟩
  rcases himg with ⟨hprog0, htb0, hmk, hentry0⟩
  have hvw : variantWords v = presetWords a.preset := variantWords_eq_presetWords hv hvp
  have himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList := by
    rw [hprog0, hvw]
  have htb : e.textBytes = 4 * (presetWords a.preset).size := by rw [htb0, hvw]
  have hpc_start : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hpc0, hentry0]
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hregs0 0 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argReg, argsList, GetValidatorChurnLimit.argsList, addr] using h
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.config := by
    have h := hregs0 1 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argReg, argsList, GetValidatorChurnLimit.argsList, addr] using h
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    have h := hregs0 2 (by simp [argsList, GetValidatorChurnLimit.argsList])
    simpa [argReg, argsList, GetValidatorChurnLimit.argsList, addr] using h
  have hcanR_state : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → e.state.mem.canRead p 1 = true :=
    fun p hp => hreadPerm p (Or.inl hp)
  have hcanR_part : ∀ p, Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) p →
      e.state.mem.canRead p 1 = true :=
    fun p hp => hreadPerm p (Or.inr (Or.inl hp))
  have hcanR_cfg : ∀ p, Within a.config configSize p → e.state.mem.canRead p 1 = true :=
    fun p hp => hreadPerm p (Or.inr (Or.inr hp))
  have hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 _ _ (fun j hj => (hwritePerm _ (within_of_add hfit_out hj)).2)
  have hslot_lt : stateSlotAt m a.state < 2 ^ 64 := u64At_lt m _
  have hcur_lt : currentEpoch m a < 2 ^ 64 := by
    unfold currentEpoch currentEpochAt
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslot_lt
  have hvpo_lt : validatorsPartOffset m a < 2 ^ 64 := u64At_lt m _
  have hvcnt_lt : validatorsCount m a < 2 ^ 64 := u64At_lt m _
  have hea_slot : e.state.readReg64 (.gpr 0#5) + 0x30#64 = addr (a.state + beaconStateSlotOffset) := by
    rw [hx0]
    have hsum : a.state + beaconStateSlotOffset < 2 ^ 64 := by
      unfold Fits at hstate_fit; have := slot_offset_fits a.preset; omega
    exact addr_add_nat a.state beaconStateSlotOffset hsum
  have hcan_slot : e.state.mem.canRead (addr (a.state + beaconStateSlotOffset)) 8 = true :=
    canRead8_of_canRead1 _ _ (fun j hj => by
      have hk : a.state + beaconStateSlotOffset + j < 2 ^ 64 := by
        unfold Fits at hstate_fit; have := slot_offset_fits a.preset; omega
      rw [addr_add_nat _ j hk]
      exact hcanR_state _ (within_state_field a hstate_fit beaconStateSlotOffset (slot_offset_fits a.preset) j hj))
  have hcan_ptr : e.state.mem.canRead (addr (a.state + validatorsOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 _ _ (fun j hj => by
      have hk : a.state + validatorsOffset a.preset + j < 2 ^ 64 := by
        unfold Fits at hstate_fit; have := validators_offset_fits a.preset; omega
      rw [addr_add_nat _ j hk]
      exact hcanR_state _ (within_state_field a hstate_fit (validatorsOffset a.preset) (validators_offset_fits a.preset) j hj))
  have hcan_cnt : e.state.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 _ _ (fun j hj => by
      have hk : a.state + validatorsCountOffset a.preset + j < 2 ^ 64 := by
        unfold Fits at hstate_fit; have := validators_count_offset_fits a.preset; omega
      rw [addr_add_nat _ j hk]
      exact hcanR_state _ (within_state_field a hstate_fit (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset) j hj))
  have hpre : ∃ (s_lp : Arm64.State) (evs_pre : List Event),
      (∀ f evs_tl, DWalk e.prog e.mkEvent 0 s_lp f evs_tl →
        DWalk e.prog e.mkEvent 0 e.state f (evs_pre ++ evs_tl)) ∧
      evs_pre.flatMap Event.accesses =
        [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
         ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
         ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] ∧
      evs_pre.length = loopBase a.preset ∧
      calls e evs_pre = [] ∧
      stackUse e evs_pre = 0 ∧
      s_lp.status = .Running ∧
      s_lp.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) ∧
      s_lp.mem = e.state.mem ∧
      s_lp.sp = e.state.sp ∧
      s_lp.readReg64 (.gpr 1#5) = addr a.config ∧
      s_lp.readReg64 (.gpr 2#5) = addr a.out ∧
      s_lp.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) ∧
      s_lp.readReg64 (.gpr 4#5) = addr (validatorAddr m a 0) ∧
      s_lp.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (validatorsCount m a) ∧
      s_lp.readReg64 (.gpr 6#5) = BitVec.ofNat 64 0 ∧
      (∀ k, 19 ≤ k → k ≤ 29 → s_lp.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s_lp.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s_lp.readReg64 (.gpr 30#5) = ret e := by
    cases hpr : a.preset
    · -- Mainnet prologue (10 instructions: indices 0..9)
      -- 0: ldr x3, [x0, #0x30]
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrSlot := by
        rw [hpc_start, fetch_at e .mainnet e.state.mem (hpr ▸ himg) hlod 0 (by decide)]; exact dec_m0
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrSlot e.state := ⟨_, rfl⟩
      have hs1_st := step_ldr_off e.prog e.state 3#5 0#5 (by decide) 0x30#64
        (addr (a.state + beaconStateSlotOffset)) hea_slot hcan_slot
      rw [← hs1] at hs1_st
      obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, _, hs1_x3_0, hs1_reg⟩ := hs1_st
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
        rw [hs1_pc0, hpc_start]; exact pc_step e.base 0
      have hs1_run : s1.status = .Running := hs1_run0.trans hrun0
      have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (stateSlotAt m a.state) := by
        rw [hs1_x3_0]; apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]; rfl
      -- 1: lsr x3, x3, #5
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some imLsrSlot := by
        rw [hs1_pc, fetch_at e .mainnet s1.mem (hpr ▸ himg) (hs1_mem ▸ hlod) 1 (by decide)]; exact dec_m1
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst imLsrSlot s1 := ⟨_, rfl⟩
      have hs2_st := step_ubfm_lsr e.prog s1 3#5 3#5 (by decide) 5
      rw [← hs2] at hs2_st
      obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x3_0, hs2_reg⟩ := hs2_st
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2_pc0, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := hs2_mem0.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
      have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs2_x3_0, hs1_x3]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt hcur_lt,
          show 5 % 64 = 5 from rfl, Nat.shiftRight_eq_div_pow]
        simp [currentEpoch, currentEpochAt, slotsPerEpoch, hpr]
      -- 2: mov x16, #0x128
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some imMovzOff := by
        rw [hs2_pc, fetch_at e .mainnet s2.mem (hpr ▸ himg) (hs2_mem ▸ hlod) 2 (by decide)]; exact dec_m2
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imMovzOff s2 := ⟨_, rfl⟩
      have hs3_st := step_movz e.prog s2 16#5 (by decide) 0x128#16 0
      rw [← hs3] at hs3_st
      obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x16_0, hs3_reg⟩ := hs3_st
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs3_pc0, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := hs3_mem0.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp0.trans hs2_sp
      -- 3: movk x16, #0x8, lsl #16
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some imMovk := by
        rw [hs3_pc, fetch_at e .mainnet s3.mem (hpr ▸ himg) (hs3_mem ▸ hlod) 3 (by decide)]; exact dec_m3
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imMovk s3 := ⟨_, rfl⟩
      have hs4_st := step_movk e.prog s3 16#5 (by decide) 0x8#16 16 _ hs3_x16_0
      rw [← hs4] at hs4_st
      obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_x16_0, hs4_reg⟩ := hs4_st
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
        rw [hs4_pc0, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := hs4_mem0.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
      have hs4_x16 : s4.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
        rw [hs4_x16_0]; decide
      have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs4_reg 0#5 (by decide), hs3_reg 0#5 (by decide), hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
      -- 4: ldr x4, [x0, x16]
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some imLdrPtr := by
        rw [hs4_pc, fetch_at e .mainnet s4.mem (hpr ▸ himg) (hs4_mem ▸ hlod) 4 (by decide)]; exact dec_m4
      have hea4 : s4.readReg64 (.gpr 0#5) + s4.readReg64 (.gpr 16#5) =
          addr (a.state + validatorsOffset a.preset) := by
        rw [hs4_x0, hs4_x16, hpr]
        have hsum : a.state + validatorsOffset .mainnet < 2 ^ 64 := by
          unfold Fits at hstate_fit; rw [hpr] at hstate_fit; have := validators_offset_fits .mainnet; omega
        exact addr_add_nat a.state (validatorsOffset .mainnet) hsum
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imLdrPtr s4 := ⟨_, rfl⟩
      have hs5_st := step_ldr_reg e.prog s4 4#5 0#5 16#5 (by decide)
        (addr (a.state + validatorsOffset a.preset)) hea4 (hs4_mem ▸ hcan_ptr)
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x4_0, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs5_pc0, hs4_pc]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := hs5_mem0.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp0.trans hs4_sp
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hs5_x4_0, hs4_mem]; apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvpo_lt]; rfl
      -- 5: mov x16, #0x130
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some imMovzCnt := by
        rw [hs5_pc, fetch_at e .mainnet s5.mem (hpr ▸ himg) (hs5_mem ▸ hlod) 5 (by decide)]; exact dec_m5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imMovzCnt s5 := ⟨_, rfl⟩
      have hs6_st := step_movz e.prog s5 16#5 (by decide) 0x130#16 0
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_x16_0, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
        rw [hs6_pc0, hs5_pc]; exact pc_step e.base 5
      have hs6_mem : s6.mem = e.state.mem := hs6_mem0.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
      -- 6: movk x16, #0x8, lsl #16
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some imMovk := by
        rw [hs6_pc, fetch_at e .mainnet s6.mem (hpr ▸ himg) (hs6_mem ▸ hlod) 6 (by decide)]; exact dec_m6
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst imMovk s6 := ⟨_, rfl⟩
      have hs7_st := step_movk e.prog s6 16#5 (by decide) 0x8#16 16 _ hs6_x16_0
      rw [← hs7] at hs7_st
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, hs7_x16_0, hs7_reg⟩ := hs7_st
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
        rw [hs7_pc0, hs6_pc]; exact pc_step e.base 6
      have hs7_mem : s7.mem = e.state.mem := hs7_mem0.trans hs6_mem
      have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
      have hs7_sp : s7.sp = e.state.sp := hs7_sp0.trans hs6_sp
      have hs7_x16 : s7.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
        rw [hs7_x16_0]; decide
      have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs7_reg 0#5 (by decide), hs6_reg 0#5 (by decide), hs5_reg 0#5 (by decide), hs4_x0]
      -- 7: ldr x5, [x0, x16]
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some imLdrCnt := by
        rw [hs7_pc, fetch_at e .mainnet s7.mem (hpr ▸ himg) (hs7_mem ▸ hlod) 7 (by decide)]; exact dec_m7
      have hea7 : s7.readReg64 (.gpr 0#5) + s7.readReg64 (.gpr 16#5) =
          addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs7_x0, hs7_x16, hpr]
        have hsum : a.state + validatorsCountOffset .mainnet < 2 ^ 64 := by
          unfold Fits at hstate_fit; rw [hpr] at hstate_fit; have := validators_count_offset_fits .mainnet; omega
        exact addr_add_nat a.state (validatorsCountOffset .mainnet) hsum
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst imLdrCnt s7 := ⟨_, rfl⟩
      have hs8_st := step_ldr_reg e.prog s7 5#5 0#5 16#5 (by decide)
        (addr (a.state + validatorsCountOffset a.preset)) hea7 (hs7_mem ▸ hcan_cnt)
      rw [← hs8] at hs8_st
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, _, hs8_x5_0, hs8_reg⟩ := hs8_st
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs8_pc0, hs7_pc]; exact pc_step e.base 7
      have hs8_mem : s8.mem = e.state.mem := hs8_mem0.trans hs7_mem
      have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
      have hs8_sp : s8.sp = e.state.sp := hs8_sp0.trans hs7_sp
      have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [hs8_x5_0, hs7_mem]; apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvcnt_lt]; rfl
      have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by rw [hs8_reg 0#5 (by decide), hs7_x0]
      have hs8_x4 : s8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hs8_reg 4#5 (by decide), hs7_reg 4#5 (by decide), hs6_reg 4#5 (by decide), hs5_x4]
      -- 8: add x4, x0, x4
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some iAddBase := by
        rw [hs8_pc, fetch_at e .mainnet s8.mem (hpr ▸ himg) (hs8_mem ▸ hlod) 8 (by decide)]; exact dec_m8
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iAddBase s8 := ⟨_, rfl⟩
      have hs9_st := step_add_shift e.prog s8 4#5 0#5 4#5 (by decide) 0
      rw [← hs9] at hs9_st
      obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, _, hs9_x4_0, hs9_reg⟩ := hs9_st
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        rw [hs9_pc0, hs8_pc]; exact pc_step e.base 8
      have hs9_mem : s9.mem = e.state.mem := hs9_mem0.trans hs8_mem
      have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
      have hs9_sp : s9.sp = e.state.sp := hs9_sp0.trans hs8_sp
      have hs9_x4 : s9.readReg64 (.gpr 4#5) = addr (validatorAddr m a 0) := by
        rw [hs9_x4_0, hs8_x0, hs8_x4]
        simp only [Nat.zero_mod, BitVec.shiftLeft_zero]
        apply BitVec.eq_of_toNat_eq
        simp [addr, validatorAddr, validatorAddrAt, validatorsPartOffset, BitVec.toNat_add]
      -- 9: mov x6, #0
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some iMovZeroAcc := by
        rw [hs9_pc, fetch_at e .mainnet s9.mem (hpr ▸ himg) (hs9_mem ▸ hlod) 9 (by decide)]; exact dec_m9
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iMovZeroAcc s9 := ⟨_, rfl⟩
      have hs10_st := step_movz e.prog s9 6#5 (by decide) 0#16 0
      rw [← hs10] at hs10_st
      obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, _, hs10_x6_0, hs10_reg⟩ := hs10_st
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * loopBase .mainnet) := by
        rw [hs10_pc0, hs9_pc]; exact pc_step e.base 9
      have hs10_mem : s10.mem = e.state.mem := hs10_mem0.trans hs9_mem
      have hs10_run : s10.status = .Running := hs10_run0.trans hs9_run
      have hs10_sp : s10.sp = e.state.sp := hs10_sp0.trans hs9_sp
      have hw : ∀ f evs_tl, DWalk e.prog e.mkEvent 0 s10 f evs_tl →
          DWalk e.prog e.mkEvent 0 e.state f
            ([e.mkEvent iLdrSlot e.state, e.mkEvent imLsrSlot s1, e.mkEvent imMovzOff s2,
              e.mkEvent imMovk s3, e.mkEvent imLdrPtr s4, e.mkEvent imMovzCnt s5,
              e.mkEvent imMovk s6, e.mkEvent imLdrCnt s7, e.mkEvent iAddBase s8,
              e.mkEvent iMovZeroAcc s9] ++ evs_tl) := fun f evs_tl htl =>
        dwalk_step_nc hrun0 hf0 rfl rfl (hs1 ▸
          dwalk_step_nc hs1_run hf1 rfl rfl (hs2 ▸
          dwalk_step_nc hs2_run hf2 rfl rfl (hs3 ▸
          dwalk_step_nc hs3_run hf3 rfl rfl (hs4 ▸
          dwalk_step_nc hs4_run hf4 rfl rfl (hs5 ▸
          dwalk_step_nc hs5_run hf5 rfl rfl (hs6 ▸
          dwalk_step_nc hs6_run hf6 rfl rfl (hs7 ▸
          dwalk_step_nc hs7_run hf7 rfl rfl (hs8 ▸
          dwalk_step_nc hs8_run hf8 rfl rfl (hs9 ▸
          dwalk_step_nc hs9_run hf9 rfl rfl (hs10 ▸ htl))))))))))
      have hev0 : e.mkEvent iLdrSlot e.state =
          ⟨e.state.pc, e.state.sp, [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea_slot]
      have hev1 : e.mkEvent imLsrSlot s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
      have hev2 : e.mkEvent imMovzOff s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
      have hev3 : e.mkEvent imMovk s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
      have hev4 : e.mkEvent imLdrPtr s4 =
          ⟨s4.pc, e.state.sp, [⟨false, addr (a.state + validatorsOffset a.preset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, extendVal, callTarget]
        rw [BitVec.shiftLeft_zero, hea4, hs4_sp]
      have hev5 : e.mkEvent imMovzCnt s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev6 : e.mkEvent imMovk s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      have hev7 : e.mkEvent imLdrCnt s7 =
          ⟨s7.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, extendVal, callTarget]
        rw [BitVec.shiftLeft_zero, hea7, hs7_sp]
      have hev8 : e.mkEvent iAddBase s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
      have hev9 : e.mkEvent iMovZeroAcc s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs9_sp]
      refine ⟨s10, _, hw, ?_, by simp [loopBase], ?_, ?_, hs10_run, hs10_pc, hs10_mem, hs10_sp,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hpr,
          List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
      · simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
      · exact stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9])
      · rw [hs10_reg 1#5 (by decide), hs9_reg 1#5 (by decide), hs8_reg 1#5 (by decide),
          hs7_reg 1#5 (by decide), hs6_reg 1#5 (by decide), hs5_reg 1#5 (by decide),
          hs4_reg 1#5 (by decide), hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide),
          hs1_reg 1#5 (by decide), hx1]
      · rw [hs10_reg 2#5 (by decide), hs9_reg 2#5 (by decide), hs8_reg 2#5 (by decide),
          hs7_reg 2#5 (by decide), hs6_reg 2#5 (by decide), hs5_reg 2#5 (by decide),
          hs4_reg 2#5 (by decide), hs3_reg 2#5 (by decide), hs2_reg 2#5 (by decide),
          hs1_reg 2#5 (by decide), hx2]
      · rw [hs10_reg 3#5 (by decide), hs9_reg 3#5 (by decide), hs8_reg 3#5 (by decide),
          hs7_reg 3#5 (by decide), hs6_reg 3#5 (by decide), hs5_reg 3#5 (by decide),
          hs4_reg 3#5 (by decide), hs3_reg 3#5 (by decide), hs2_x3]
      · rw [hs10_reg 4#5 (by decide), hs9_x4]
      · rw [hs10_reg 5#5 (by decide), hs9_reg 5#5 (by decide), hs8_x5]
      · rw [hs10_x6_0]; decide
      · intro k hk1 hk2
        have h3 : (BitVec.ofNat 5 k) ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        have h4 : (BitVec.ofNat 5 k) ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        have h5 : (BitVec.ofNat 5 k) ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        have h6 : (BitVec.ofNat 5 k) ≠ 6#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        have h16 : (BitVec.ofNat 5 k) ≠ 16#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        simpa [argReg] using
          (hs10_reg (BitVec.ofNat 5 k) h6).trans
            ((hs9_reg (BitVec.ofNat 5 k) h4).trans
              ((hs8_reg (BitVec.ofNat 5 k) h5).trans
                ((hs7_reg (BitVec.ofNat 5 k) h16).trans
                  ((hs6_reg (BitVec.ofNat 5 k) h16).trans
                    ((hs5_reg (BitVec.ofNat 5 k) h4).trans
                      ((hs4_reg (BitVec.ofNat 5 k) h16).trans
                        ((hs3_reg (BitVec.ofNat 5 k) h16).trans
                          ((hs2_reg (BitVec.ofNat 5 k) h3).trans
                            (hs1_reg (BitVec.ofNat 5 k) h3)))))))))
      · simpa [argReg] using
          (hs10_reg 18#5 (by decide)).trans
            ((hs9_reg 18#5 (by decide)).trans
              ((hs8_reg 18#5 (by decide)).trans
                ((hs7_reg 18#5 (by decide)).trans
                  ((hs6_reg 18#5 (by decide)).trans
                    ((hs5_reg 18#5 (by decide)).trans
                      ((hs4_reg 18#5 (by decide)).trans
                        ((hs3_reg 18#5 (by decide)).trans
                          ((hs2_reg 18#5 (by decide)).trans
                            (hs1_reg 18#5 (by decide))))))))))
      · rw [hs10_reg 30#5 (by decide), hs9_reg 30#5 (by decide), hs8_reg 30#5 (by decide),
          hs7_reg 30#5 (by decide), hs6_reg 30#5 (by decide), hs5_reg 30#5 (by decide),
          hs4_reg 30#5 (by decide), hs3_reg 30#5 (by decide), hs2_reg 30#5 (by decide),
          hs1_reg 30#5 (by decide)]
        rfl
    · -- Minimal prologue (6 instructions: indices 0..5)
      -- 0: ldr x3, [x0, #0x30]
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrSlot := by
        rw [hpc_start, fetch_at e .minimal e.state.mem (hpr ▸ himg) hlod 0 (by decide)]; exact dec_n0
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrSlot e.state := ⟨_, rfl⟩
      have hs1_st := step_ldr_off e.prog e.state 3#5 0#5 (by decide) 0x30#64
        (addr (a.state + beaconStateSlotOffset)) hea_slot hcan_slot
      rw [← hs1] at hs1_st
      obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, _, hs1_x3_0, hs1_reg⟩ := hs1_st
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
        rw [hs1_pc0, hpc_start]; exact pc_step e.base 0
      have hs1_run : s1.status = .Running := hs1_run0.trans hrun0
      have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (stateSlotAt m a.state) := by
        rw [hs1_x3_0]; apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]; rfl
      -- 1: lsr x3, x3, #3
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some inLsrSlot := by
        rw [hs1_pc, fetch_at e .minimal s1.mem (hpr ▸ himg) (hs1_mem ▸ hlod) 1 (by decide)]; exact dec_n1
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst inLsrSlot s1 := ⟨_, rfl⟩
      have hs2_st := step_ubfm_lsr e.prog s1 3#5 3#5 (by decide) 3
      rw [← hs2] at hs2_st
      obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x3_0, hs2_reg⟩ := hs2_st
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2_pc0, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := hs2_mem0.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
      have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs2_x3_0, hs1_x3]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt hcur_lt,
          show 3 % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow]
        simp [currentEpoch, currentEpochAt, slotsPerEpoch, hpr]
      have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
      -- 2: ldr x4, [x0, #0x1128]
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some inLdrPtr := by
        rw [hs2_pc, fetch_at e .minimal s2.mem (hpr ▸ himg) (hs2_mem ▸ hlod) 2 (by decide)]; exact dec_n2
      have hea2 : s2.readReg64 (.gpr 0#5) + 0x1128#64 = addr (a.state + validatorsOffset a.preset) := by
        rw [hs2_x0, hpr]
        have hsum : a.state + validatorsOffset .minimal < 2 ^ 64 := by
          unfold Fits at hstate_fit; rw [hpr] at hstate_fit; have := validators_offset_fits .minimal; omega
        exact addr_add_nat a.state (validatorsOffset .minimal) hsum
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst inLdrPtr s2 := ⟨_, rfl⟩
      have hs3_st := step_ldr_off e.prog s2 4#5 0#5 (by decide) 0x1128#64
        (addr (a.state + validatorsOffset a.preset)) hea2 (hs2_mem ▸ hcan_ptr)
      rw [← hs3] at hs3_st
      obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x4_0, hs3_reg⟩ := hs3_st
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs3_pc0, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := hs3_mem0.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp0.trans hs2_sp
      have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hs3_x4_0, hs2_mem]; apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvpo_lt]; rfl
      have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by rw [hs3_reg 0#5 (by decide), hs2_x0]
      -- 3: ldr x5, [x0, #0x1130]
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some inLdrCnt := by
        rw [hs3_pc, fetch_at e .minimal s3.mem (hpr ▸ himg) (hs3_mem ▸ hlod) 3 (by decide)]; exact dec_n3
      have hea3 : s3.readReg64 (.gpr 0#5) + 0x1130#64 = addr (a.state + validatorsCountOffset a.preset) := by
        rw [hs3_x0, hpr]
        have hsum : a.state + validatorsCountOffset .minimal < 2 ^ 64 := by
          unfold Fits at hstate_fit; rw [hpr] at hstate_fit; have := validators_count_offset_fits .minimal; omega
        exact addr_add_nat a.state (validatorsCountOffset .minimal) hsum
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst inLdrCnt s3 := ⟨_, rfl⟩
      have hs4_st := step_ldr_off e.prog s3 5#5 0#5 (by decide) 0x1130#64
        (addr (a.state + validatorsCountOffset a.preset)) hea3 (hs3_mem ▸ hcan_cnt)
      rw [← hs4] at hs4_st
      obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_x5_0, hs4_reg⟩ := hs4_st
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
        rw [hs4_pc0, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := hs4_mem0.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
      have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (validatorsCount m a) := by
        rw [hs4_x5_0, hs3_mem]; apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hmem0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvcnt_lt]; rfl
      have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by rw [hs4_reg 0#5 (by decide), hs3_x0]
      have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
        rw [hs4_reg 4#5 (by decide), hs3_x4]
      -- 4: add x4, x0, x4
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iAddBase := by
        rw [hs4_pc, fetch_at e .minimal s4.mem (hpr ▸ himg) (hs4_mem ▸ hlod) 4 (by decide)]; exact dec_n4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAddBase s4 := ⟨_, rfl⟩
      have hs5_st := step_add_shift e.prog s4 4#5 0#5 4#5 (by decide) 0
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x4_0, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs5_pc0, hs4_pc]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := hs5_mem0.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp0.trans hs4_sp
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (validatorAddr m a 0) := by
        rw [hs5_x4_0, hs4_x0, hs4_x4]
        simp only [Nat.zero_mod, BitVec.shiftLeft_zero]
        apply BitVec.eq_of_toNat_eq
        simp [addr, validatorAddr, validatorAddrAt, validatorsPartOffset, BitVec.toNat_add]
      -- 5: mov x6, #0
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some iMovZeroAcc := by
        rw [hs5_pc, fetch_at e .minimal s5.mem (hpr ▸ himg) (hs5_mem ▸ hlod) 5 (by decide)]; exact dec_n5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iMovZeroAcc s5 := ⟨_, rfl⟩
      have hs6_st := step_movz e.prog s5 6#5 (by decide) 0#16 0
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_x6_0, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * loopBase .minimal) := by
        rw [hs6_pc0, hs5_pc]; exact pc_step e.base 5
      have hs6_mem : s6.mem = e.state.mem := hs6_mem0.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
      have hw : ∀ f evs_tl, DWalk e.prog e.mkEvent 0 s6 f evs_tl →
          DWalk e.prog e.mkEvent 0 e.state f
            ([e.mkEvent iLdrSlot e.state, e.mkEvent inLsrSlot s1, e.mkEvent inLdrPtr s2,
              e.mkEvent inLdrCnt s3, e.mkEvent iAddBase s4, e.mkEvent iMovZeroAcc s5] ++ evs_tl) :=
        fun f evs_tl htl =>
          dwalk_step_nc hrun0 hf0 rfl rfl (hs1 ▸
            dwalk_step_nc hs1_run hf1 rfl rfl (hs2 ▸
            dwalk_step_nc hs2_run hf2 rfl rfl (hs3 ▸
            dwalk_step_nc hs3_run hf3 rfl rfl (hs4 ▸
            dwalk_step_nc hs4_run hf4 rfl rfl (hs5 ▸
            dwalk_step_nc hs5_run hf5 rfl rfl (hs6 ▸ htl))))))
      have hev0 : e.mkEvent iLdrSlot e.state =
          ⟨e.state.pc, e.state.sp, [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea_slot]
      have hev1 : e.mkEvent inLsrSlot s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
      have hev2 : e.mkEvent inLdrPtr s2 =
          ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + validatorsOffset a.preset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea2, hs2_sp]
      have hev3 : e.mkEvent inLdrCnt s3 =
          ⟨s3.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, evalAddrMode, callTarget]; rw [hea3, hs3_sp]
      have hev4 : e.mkEvent iAddBase s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev5 : e.mkEvent iMovZeroAcc s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      refine ⟨s6, _, hw, ?_, by simp [loopBase], ?_, ?_, hs6_run, hs6_pc, hs6_mem, hs6_sp,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hev0, hev1, hev2, hev3, hev4, hev5, hpr,
          List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
      · simp [calls, hev0, hev1, hev2, hev3, hev4, hev5]
      · exact stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5])
      · rw [hs6_reg 1#5 (by decide), hs5_reg 1#5 (by decide), hs4_reg 1#5 (by decide),
          hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide), hs1_reg 1#5 (by decide), hx1]
      · rw [hs6_reg 2#5 (by decide), hs5_reg 2#5 (by decide), hs4_reg 2#5 (by decide),
          hs3_reg 2#5 (by decide), hs2_reg 2#5 (by decide), hs1_reg 2#5 (by decide), hx2]
      · rw [hs6_reg 3#5 (by decide), hs5_reg 3#5 (by decide), hs4_reg 3#5 (by decide),
          hs3_reg 3#5 (by decide), hs2_x3]
      · rw [hs6_reg 4#5 (by decide), hs5_x4]
      · rw [hs6_reg 5#5 (by decide), hs5_reg 5#5 (by decide), hs4_x5]
      · rw [hs6_x6_0]; decide
      · intro k hk1 hk2
        have h3 : (BitVec.ofNat 5 k) ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        have h4 : (BitVec.ofNat 5 k) ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        have h5 : (BitVec.ofNat 5 k) ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        have h6 : (BitVec.ofNat 5 k) ≠ 6#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
        simpa [argReg] using
          (hs6_reg (BitVec.ofNat 5 k) h6).trans
            ((hs5_reg (BitVec.ofNat 5 k) h4).trans
              ((hs4_reg (BitVec.ofNat 5 k) h5).trans
                ((hs3_reg (BitVec.ofNat 5 k) h4).trans
                  ((hs2_reg (BitVec.ofNat 5 k) h3).trans
                    (hs1_reg (BitVec.ofNat 5 k) h3)))))
      · simpa [argReg] using
          (hs6_reg 18#5 (by decide)).trans
            ((hs5_reg 18#5 (by decide)).trans
              ((hs4_reg 18#5 (by decide)).trans
                ((hs3_reg 18#5 (by decide)).trans
                  ((hs2_reg 18#5 (by decide)).trans
                    (hs1_reg 18#5 (by decide))))))
      · rw [hs6_reg 30#5 (by decide), hs5_reg 30#5 (by decide), hs4_reg 30#5 (by decide),
          hs3_reg 30#5 (by decide), hs2_reg 30#5 (by decide), hs1_reg 30#5 (by decide)]
        rfl
  obtain ⟨s_lp, evs_pre, hwalk_pre, hacc_pre, hlen_pre, hcalls_pre, hstack_pre,
    hlp_run, hlp_pc, hlp_mem, hlp_sp, hlp_x1, hlp_x2, hlp_x3, hlp_x4, hlp_x5, hlp_x6,
    hlp_saved, hlp_x18, hlp_x30⟩ := hpre
  obtain ⟨f, evs_lp, hwalk_lp, hacc_lp, hlen_lp, hcalls_lp, hstack_lp,
    hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
    loop_eval e m a himg hmk htb hmem0 hfit_part hfit_cfg hfit_out hq_pos
      hcanR_part hcanR_cfg hcanW_out hdataApart hlod
      (validatorsCount m a) 0 0 s_lp (Nat.zero_add _) rfl hlp_run hlp_pc hlp_mem hlp_sp
      hlp_x1 hlp_x2 hlp_x3 hlp_x4 hlp_x5 hlp_x6 hlp_saved hlp_x18 hlp_x30
  let evs := evs_pre ++ evs_lp
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := hwalk_pre f evs_lp hwalk_lp
  have hacc_full : evs.flatMap Event.accesses = fullAccesses m a := by
    simp only [evs, List.flatMap_append, hacc_pre, hacc_lp, fullAccesses, List.append_assoc]
  have hlen_full : evs.length = loopBase a.preset + loopSteps (validatorsCount m a) := by
    simp only [evs, List.length_append, hlen_pre, hlen_lp]
  have hcalls : calls e evs = [] := by
    simp only [evs]; rw [calls_append, hcalls_pre, hcalls_lp]; rfl
  have hstack : stackUse e evs = 0 := by
    simp only [evs]; rw [stackUse_append e _ _ hstack_pre, hstack_lp]
  have hst : (project e f evs).status = 0 := by
    change (f.readReg64 (argReg 0)).toNat = 0; rw [hf_x0]; rfl
  have hguar_result : spec.result m a (project e f evs).status (project e f evs).after := by
    have hent' : spec.entry m a :=
      ⟨_hsa_al, hstate_fit, _hvpo_al, hvpo_min, hfit_part, _hcfg_al, hfit_cfg,
       hq_pos, _hout_al, hfit_out, _hap1, _hap2, _hap3⟩
    dsimp only [spec, GetValidatorChurnLimit.spec]
    rw [GetValidatorChurnLimit.result_iff hent']
    refine ⟨hst, expectedChurnLimit_lt m a, ?_⟩
    change u64At (fun p => f.mem.read8 p) a.out = expectedChurnLimit m a
    rw [hf_mem, readLE_write64 e.state.mem a.out _ hfit_out, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (expectedChurnLimit_lt m a)]
  have hguar_writes : ∀ p ∈ (project e f evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [project, dataBytes, hacc_full, List.mem_filter, List.mem_flatMap,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
    rcases hacc_in with (((rfl | rfl | rfl) | hlp) | (rfl | rfl | rfl))
    · simp at hacc_w
    · simp at hacc_w
    · simp at hacc_w
    · have hw := loopAccesses_writes_empty m a (validatorsCount m a) 0 acc hlp
      rw [hw] at hacc_w; simp at hacc_w
    · simp at hacc_w
    · simp at hacc_w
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
    rcases hacc_in with (((rfl | rfl | rfl) | hlp) | (rfl | rfl | rfl))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hstate_fit; have := slot_offset_fits a.preset; omega)]
      exact Or.inl (Or.inl (within_state_field a hstate_fit beaconStateSlotOffset (slot_offset_fits a.preset) j hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hstate_fit; have := validators_offset_fits a.preset; omega)]
      exact Or.inl (Or.inl (within_state_field a hstate_fit (validatorsOffset a.preset) (validators_offset_fits a.preset) j hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hstate_fit; have := validators_count_offset_fits a.preset; omega)]
      exact Or.inl (Or.inl (within_state_field a hstate_fit (validatorsCountOffset a.preset) (validators_count_offset_fits a.preset) j hj))
    · exact Or.inl (loopAccesses_reads_subset m a (validatorsCount m a) 0 acc (by omega) hfit_part hlp p hp_acc)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hfit_cfg; unfold churnLimitQuotientOffset configSize at *; omega)]
      exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg churnLimitQuotientOffset config_quot_offset_fits j hj)))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hfit_cfg; unfold minPerEpochChurnLimitOffset configSize at *; omega)]
      exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg minPerEpochChurnLimitOffset config_min_offset_fits j hj)))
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
      effects := by simp [project, spec, GetValidatorChurnLimit.spec]
      stack := by simp [project, hstack, spec, GetValidatorChurnLimit.spec]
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
  obtain ⟨_, hfit_st, _, _, _, _, _, _, _⟩ := hent1
  have hpo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (validators_offset_fits a.preset) j hj)) id
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (validators_count_offset_fits a.preset) j hj)) id
  have hloop_eq : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopAccesses]
    | succ rem ih =>
      intro idx hsum
      have hva : validatorAddr m₁ a idx = validatorAddr m₂ a idx := by
        unfold validatorAddr validatorAddrAt
        have hpo' : validatorsPartOffsetAt a.preset m₁ a.state =
            validatorsPartOffsetAt a.preset m₂ a.state := hpo_eq
        rw [hpo']
      dsimp only [loopAccesses]
      rw [hva, ih (idx + 1) (by omega)]
  have hfull_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    rw [← hvc_eq, hloop_eq (validatorsCount m₁ a) 0 (by omega)]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hfull_eq]
  have hreads : (project e₁ f₁' evs1).reads = (project e₂ f₂' evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (project e₁ f₁' evs1).writes = (project e₂ f₂' evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (project e₁ f₁' evs1).calls = (project e₂ f₂' evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁' evs1).steps = (project e₂ f₂' evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, hvc_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200788) ∨
         (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem1 : Arm64.Memory :=
  nvBaseMem.write64 (addr (0x100000 + validatorsOffset .minimal)) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))

private def nvMem : Arm64.Memory :=
  nvMem1.write64 (addr (0x200000 + churnLimitQuotientOffset)) 1#64

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    (((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.config)).write 2#5 (addr a.out)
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
      textBytes := 92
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
    have hlen : nvProg.code.length = 92 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi92 : i < 92 := by rwa [hlen] at hi
    have hbase_nat : base.toNat = 0x400000 := rfl
    have hlt_i : i < 2 ^ 64 := by omega
    have hlt_sum : 0x400000 + i < 2 ^ 64 := by omega
    have hlo : 0x400000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat := by
      change 0x400000 ≤ (base + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hhi : (nvProg.base + BitVec.ofNat 64 i).toNat < 0x40005c := by
      change (base + BitVec.ofNat 64 i).toNat < 0x40005c
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hnot : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
        (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200788) ∨
        (0x300000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x300008)) := by omega
    have hcell : nvBaseMem.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvBaseMem]; simp only [hnot, ite_false]
    obtain ⟨hr, hp, hl⟩ := hbytes i hi
    refine ⟨?_, ?_, ?_⟩
    · simpa [Arm64.Memory.read8, hcell] using hr
    · simpa [Arm64.Memory.perm, hcell] using hp
    · simpa [Arm64.Memory.isLazyFree, hcell] using hl
  have hLoaded1 : nvProg.CodeLoaded nvMem1 := by
    have hlen_nv : nvProg.code.length = 92 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    refine codeLoaded_write64_outside hBaseLoad rfl hlen_nv
      (0x100000 + validatorsOffset .minimal) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
      (by unfold Fits; decide) ?_
    intro p hp hw
    change 0x101128 ≤ p.toNat ∧ p.toNat < 0x101130 at hp
    change 0x400000 ≤ p.toNat ∧ p.toNat < 0x40005c at hw
    omega
  have hLoaded : nvProg.CodeLoaded nvMem := by
    have hlen_nv : nvProg.code.length = 92 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    refine codeLoaded_write64_outside hLoaded1 rfl hlen_nv
      (0x200000 + churnLimitQuotientOffset) 1#64
      (by unfold Fits; decide) ?_
    intro p hp hw
    change 0x2000a0 ≤ p.toNat ∧ p.toNat < 0x2000a8 at hp
    change 0x400000 ≤ p.toNat ∧ p.toNat < 0x40005c at hw
    omega
  have hpart_val : validatorsPartOffset (fun p => nvMem.read8 p) a = beaconStateMinBytes .minimal := by
    unfold validatorsPartOffset validatorsPartOffsetAt
    have hagree : ∀ j < 8, nvMem.read8 (addr (0x100000 + validatorsOffset .minimal + j)) =
        nvMem1.read8 (addr (0x100000 + validatorsOffset .minimal + j)) := by
      intro j hj
      exact read8_write64_outside nvMem1 (0x200000 + churnLimitQuotientOffset)
        (by unfold Fits; decide) 1#64 _ (by
          dsimp only [addr, validatorsOffset, churnLimitQuotientOffset]
          change ¬(0x2000a0 ≤ (BitVec.ofNat 64 (0x100000 + 4392 + j)).toNat ∧
            (BitVec.ofNat 64 (0x100000 + 4392 + j)).toNat < 0x2000a8)
          bv_omega)
    have hu_eq : u64At (fun p => nvMem.read8 p) (0x100000 + validatorsOffset .minimal) =
        u64At (fun p => nvMem1.read8 p) (0x100000 + validatorsOffset .minimal) :=
      u64At_eq_of_agree hagree
    change u64At (fun p => nvMem.read8 p) (0x100000 + validatorsOffset .minimal) = _
    rw [hu_eq]
    unfold nvMem1
    rw [readLE_write64 nvBaseMem (0x100000 + validatorsOffset .minimal) _ (by unfold Fits; decide),
      BitVec.toNat_ofNat]
    decide
  have hvcnt_val : validatorsCount (fun p => nvMem.read8 p) a = 0 := by
    unfold validatorsCount validatorsCountAt
    have h0 : ∀ j < 8, nvMem.read8 (addr (a.state + validatorsCountOffset .minimal + j)) = 0#8 := by
      intro j hj
      dsimp only [a, validatorsCountOffset, validatorsOffset, churnLimitQuotientOffset]
      change (nvMem1.write64 (addr (0x200000 + 160)) 1#64).read8
        (addr (0x100000 + 4400 + j)) = 0#8
      rw [read8_write64_outside nvMem1 (0x200000 + 160)
        (by unfold Fits; decide) 1#64 _ (by
          change ¬(0x2000a0 ≤ (addr (0x100000 + 4400 + j)).toNat ∧
            (addr (0x100000 + 4400 + j)).toNat < 0x2000a8)
          bv_omega)]
      change (nvBaseMem.write64 (addr (0x100000 + 4392)) _).read8
        (addr (0x100000 + 4400 + j)) = 0#8
      rw [read8_write64_outside nvBaseMem (0x100000 + 4392)
        (by unfold Fits; decide) _ _ (by
          change ¬(0x101128 ≤ (addr (0x100000 + 4400 + j)).toNat ∧
            (addr (0x100000 + 4400 + j)).toNat < 0x101130)
          bv_omega)]
      have hmod : (1052976 + j) % 2 ^ 64 = 1052976 + j := Nat.mod_eq_of_lt (by omega)
      have h1 : 1048576 ≤ (1052976 + j) % 2 ^ 64 ∧ (1052976 + j) % 2 ^ 64 < 1055720 := by
        rw [hmod]; omega
      simp [Arm64.Memory.read8, nvBaseMem, h1]
    have hagree : u64At (fun p => nvMem.read8 p) (a.state + validatorsCountOffset .minimal) =
        u64At (fun _ => 0#8) (a.state + validatorsCountOffset .minimal) :=
      u64At_eq_of_agree h0
    have hz : u64At (fun _ => 0#8) (a.state + validatorsCountOffset .minimal) = 0 := by
      simp [u64At, readLE, byteAt]
    change u64At (fun p => nvMem.read8 p) (a.state + validatorsCountOffset .minimal) = 0
    rw [hagree, hz]
  have hquot_val : churnLimitQuotient (fun p => nvMem.read8 p) a = 1 := by
    unfold churnLimitQuotient nvMem
    change u64At (fun p => (nvMem1.write64 (addr (0x200000 + churnLimitQuotientOffset)) 1#64).read8 p)
      (0x200000 + churnLimitQuotientOffset) = 1
    rw [readLE_write64 nvMem1 (0x200000 + churnLimitQuotientOffset) 1#64 (by unfold Fits; decide)]
    decide
  have hv : ⟨none, .minimal, some .phase0, 1⟩ ∈ variants := by simp [variants]
  have himg : HasImage e ⟨none, .minimal, some .phase0, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide,
      ?_, ?_, ?_, by decide, by unfold Fits a configSize; decide,
      ?_, by decide, by unfold Fits a; decide,
      ?_, ?_, ?_⟩
    · rw [hpart_val]; unfold beaconStateMinBytes; decide
    · rw [hpart_val]; exact Nat.le_refl _
    · rw [hpart_val, hvcnt_val]; unfold Fits; dsimp only [a]; decide
    · rw [hquot_val]; decide
    · dsimp only [a]; right; decide
    · rw [hpart_val, hvcnt_val]; dsimp only [a]; right; decide
    · dsimp only [a]; right; decide
  · refine ⟨⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, himg⟩⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 92 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, GetValidatorChurnLimit.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, GetValidatorChurnLimit.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x40005c at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200788) ∨
              (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by
            rcases hp with h1 | (h2 | h3)
            · left; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x1be8 at h1; omega
            · left; unfold Within at h2; rw [hpart_val, hvcnt_val] at h2; omega
            · right; left; change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + 1928 at h3; omega
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, e, s, nvMem, nvMem1]
          rw [perm_write64, perm_write64, isLazyFree_write64_false]
          · simp [Arm64.Memory.perm, hcell]; decide
          · exact isLazyFree_write64_false _ _ _ _ (by simp [Arm64.Memory.isLazyFree, hcell]; rfl)
        writePerm := fun p hp => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hp
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [nvBaseMem]; simp [hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, e, s, nvMem, nvMem1]
          rw [perm_write64, perm_write64, isLazyFree_write64_false]
          · simp [Arm64.Memory.perm, hcell]; decide
          · exact isLazyFree_write64_false _ _ _ _ (by simp [Arm64.Memory.isLazyFree, hcell]; rfl) }

end Lantern.Proofs.ARM64.lantern_get_validator_churn_limit

namespace Lantern.ARM64.lantern_get_validator_churn_limit

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetValidatorChurnLimit.Args :=
  Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetValidatorChurnLimit.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.stepBound

theorem equal : Lantern.Reference.GetValidatorChurnLimit.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.equal

theorem publicTrace : Lantern.Reference.GetValidatorChurnLimit.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetValidatorChurnLimit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_validator_churn_limit.nonVacuity

end Lantern.ARM64.lantern_get_validator_churn_limit
