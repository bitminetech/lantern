import LanternReference.GetIndexForNewBuilder
import LanternModels.ARM64.lantern_get_index_for_new_builderImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_index_for_new_builder` (`gloas` × `mainnet`/`minimal`, 0-call leaf).
-/
namespace Lantern.Proofs.ARM64.lantern_get_index_for_new_builder

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_index_for_new_builder
open Lantern.Reference
open Lantern.Reference.GetIndexForNewBuilder
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetIndexForNewBuilder.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetIndexForNewBuilder.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  15 + 10 * buildersCount m a

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .gloas, _⟩ => words0
  | ⟨none, .minimal, some .gloas, _⟩ => words1
  | _ => words0

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 23 | .minimal => 19 := by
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
  rcases hv with rfl | rfl <;> · subst hp; rfl

/-! ### Decoded Machine Instructions -/

@[reducible] private def iLdrSlot    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x30#64)
@[reducible] private def iAddBase    : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 0#5) (.gpr 2#5) .LSL 0
@[reducible] private def iMovZeroIdx : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0

-- Mainnet-only prologue (`words0` indices 1..7)
@[reducible] private def imLsr       : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 5 63
@[reducible] private def imMovzPtr   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc4f8#16 0
@[reducible] private def imMovk      : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def imLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc500#16 0
@[reducible] private def imLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal-only prologue (`words1` indices 1..3)
@[reducible] private def inLsr       : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 3 63
@[reducible] private def inLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0x2978#64)
@[reducible] private def inLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x2980#64)

-- Shared loop + tail (from `loopBase p`: 10 for mainnet, 6 for minimal)
@[reducible] private def iCmpIdx     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0
@[reducible] private def iBhsExit    : Arm64.Instr := .bCond .CS 0x24#64
@[reducible] private def iLdrWe      : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 2#5) 0x58#64)
@[reducible] private def iCmpWe      : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 9#5) .LSL 0
@[reducible] private def iBhiNext    : Arm64.Instr := .bCond .HI 0xc#64
@[reducible] private def iLdrBal     : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 2#5) 0x48#64)
@[reducible] private def iCbzExit    : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x10#64
@[reducible] private def iAddPtr     : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 0x060#12 false
@[reducible] private def iAddIdx     : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 1#12 false
@[reducible] private def iLoopB      : Arm64.Instr := .b 0xffffffffffffffdc#64
@[reducible] private def iStrOut     : Arm64.Instr := .str .X64 (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def iRetMov0    : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet        : Arm64.Instr := .ret (.gpr 30#5)

private def loopBase : Preset → Nat
  | .mainnet => 10
  | .minimal => 6

-- Mainnet decodes
private theorem dec_m0  : Arm64.decode words0[0]  = some iLdrSlot    := by decide
private theorem dec_m1  : Arm64.decode words0[1]  = some imLsr       := by decide
private theorem dec_m2  : Arm64.decode words0[2]  = some imMovzPtr   := by decide
private theorem dec_m3  : Arm64.decode words0[3]  = some imMovk      := by decide
private theorem dec_m4  : Arm64.decode words0[4]  = some imLdrPtr    := by decide
private theorem dec_m5  : Arm64.decode words0[5]  = some imMovzCnt   := by decide
private theorem dec_m6  : Arm64.decode words0[6]  = some imMovk      := by decide
private theorem dec_m7  : Arm64.decode words0[7]  = some imLdrCnt    := by decide
private theorem dec_m8  : Arm64.decode words0[8]  = some iAddBase    := by decide
private theorem dec_m9  : Arm64.decode words0[9]  = some iMovZeroIdx := by decide

-- Minimal decodes
private theorem dec_n0  : Arm64.decode words1[0]  = some iLdrSlot    := by decide
private theorem dec_n1  : Arm64.decode words1[1]  = some inLsr       := by decide
private theorem dec_n2  : Arm64.decode words1[2]  = some inLdrPtr    := by decide
private theorem dec_n3  : Arm64.decode words1[3]  = some inLdrCnt    := by decide
private theorem dec_n4  : Arm64.decode words1[4]  = some iAddBase    := by decide
private theorem dec_n5  : Arm64.decode words1[5]  = some iMovZeroIdx := by decide

-- Shared loop/tail decodes parameterized by preset
private theorem dec_lt0  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 0]'(by cases p <;> decide))  = some iCmpIdx  := by cases p <;> decide
private theorem dec_lt1  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 1]'(by cases p <;> decide))  = some iBhsExit := by cases p <;> decide
private theorem dec_lt2  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 2]'(by cases p <;> decide))  = some iLdrWe   := by cases p <;> decide
private theorem dec_lt3  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 3]'(by cases p <;> decide))  = some iCmpWe   := by cases p <;> decide
private theorem dec_lt4  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 4]'(by cases p <;> decide))  = some iBhiNext := by cases p <;> decide
private theorem dec_lt5  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 5]'(by cases p <;> decide))  = some iLdrBal  := by cases p <;> decide
private theorem dec_lt6  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 6]'(by cases p <;> decide))  = some iCbzExit := by cases p <;> decide
private theorem dec_lt7  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 7]'(by cases p <;> decide))  = some iAddPtr  := by cases p <;> decide
private theorem dec_lt8  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 8]'(by cases p <;> decide))  = some iAddIdx  := by cases p <;> decide
private theorem dec_lt9  (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 9]'(by cases p <;> decide))  = some iLoopB   := by cases p <;> decide
private theorem dec_lt10 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 10]'(by cases p <;> decide)) = some iStrOut  := by cases p <;> decide
private theorem dec_lt11 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 11]'(by cases p <;> decide)) = some iRetMov0 := by cases p <;> decide
private theorem dec_lt12 (p : Preset) : Arm64.decode ((presetWords p)[loopBase p + 12]'(by cases p <;> decide)) = some iRet     := by cases p <;> decide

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

private theorem readReg64_gpr_ne {s : Arm64.State} {i j : BitVec 5} (hi : i ≠ 31#5) (hj : j ≠ 31#5)
    (hne : i ≠ j) (v : BitVec 64) :
    (s.writeReg64 (.gpr j) v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, hi, hj, regFile_read_write_ne _ _ hne]

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1

private theorem pc_jump (base : BitVec 64) (k off : Nat) :
    base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * off) =
      base + BitVec.ofNat 64 (4 * (k + off)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem pc_back_jump (base : BitVec 64) (lb : Nat) :
    base + BitVec.ofNat 64 (4 * (lb + 9)) + 0xffffffffffffffdc#64 =
      base + BitVec.ofNat 64 (4 * lb) := by
  have hneg : (0xffffffffffffffdc#64 : BitVec 64) = -(36#64) := by decide
  have hsum : BitVec.ofNat 64 (4 * (lb + 9)) = BitVec.ofNat 64 (4 * lb) + 36#64 := by
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hzero : (36#64 : BitVec 64) + -(36#64) = 0#64 := by decide
  rw [BitVec.add_assoc, hneg, hsum, BitVec.add_assoc (BitVec.ofNat 64 (4 * lb)) 36#64 (-(36#64)),
    hzero, BitVec.add_zero]

private theorem read64_eq_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (GetIndexForNewBuilder.u64At_lt m a)]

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

private theorem slot_offset_fits (p : Preset) : beaconStateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_offset_fits (p : Preset) : buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) : buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  unfold Fits at hfit
  have hlt : a.state + off + j < 2 ^ 64 := by omega
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_builder_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    {idx : Nat} (hidx : idx < buildersCount m a)
    (off : Nat) (hoff : off + 8 ≤ builderMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a idx + off + j)) := by
  unfold Fits at hfit
  unfold builderAddr builderMemBytes at *
  have hmul : 96 * (idx + 1) ≤ 96 * buildersCount m a := Nat.mul_le_mul_left 96 hidx
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hlt : a.state + buildersPartOffset m a + 96 * idx + off + j < 2 ^ 64 := by omega
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem fits_of_sub {base len off sub : Nat} (hfit : Fits base len) (hle : off + sub ≤ len) :
    Fits (base + off) sub := by
  unfold Fits at hfit ⊢; omega

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

/-! ### DWalk & Trace Helpers -/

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
    (hload : e.prog.CodeLoaded mem) (k : Nat) (hk : k < (presetWords p).size) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode ((presetWords p)[k]'hk) := by
  rw [himg]
  exact fetch_word_at e.base (presetWords p) mem (himg ▸ hload) ⟨k, hk⟩

/-! ### Opaque Per-Instruction Step Lemmas -/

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

private theorem step_ubfm_lsr (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (hrd : rd ≠ 31#5) (immr : Nat) :
    let s' := prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) >>> (immr % 64) ∧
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

private theorem step_add_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
      addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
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

private theorem step_bcond_cs (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst (.bCond .CS off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have heq : prog.evalInst (.bCond .CS off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hcf]
    rw [heq]; simp only [hcf, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bcond_hi (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .HI off) s
    s'.pc = (if (s.pstate.c && !s.pstate.z) then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hh : (s.pstate.c && !s.pstate.z) = true
  · have heq : prog.evalInst (.bCond .HI off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hh]
    rw [heq]; simp only [hh, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hhf : (s.pstate.c && !s.pstate.z) = false := Bool.eq_false_iff.mpr hh
    have heq : prog.evalInst (.bCond .HI off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hhf]
    rw [heq]; simp only [hhf, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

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

/-! ### Expected Trace Accesses & Step Counts -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    let accWe : DataAccess := ⟨false, addr (builderAddr m a idx + builderWithdrawableEpochOffset), 8⟩
    if builderWithdrawableEpoch m a idx ≤ currentEpoch m a then
      let accBal : DataAccess := ⟨false, addr (builderAddr m a idx + builderBalanceOffset), 8⟩
      if builderBalance m a idx = 0 then
        [accWe, accBal]
      else
        [accWe, accBal] ++ loopAccesses m a (idx + 1) rem
    else
      [accWe] ++ loopAccesses m a (idx + 1) rem

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩,
   ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
   ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] ++
    loopAccesses m a 0 (buildersCount m a) ++
    [⟨true, addr a.out, 8⟩]

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 2
  | idx, rem + 1 =>
    if builderWithdrawableEpoch m a idx ≤ currentEpoch m a then
      if builderBalance m a idx = 0 then 7 else 10 + loopSteps m a (idx + 1) rem
    else
      8 + loopSteps m a (idx + 1) rem

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, loopSteps m a idx rem ≤ 2 + 10 * rem
  | 0, _ => by simp [loopSteps]
  | rem + 1, idx => by
    simp only [loopSteps]
    have ih := loopSteps_le m a rem (idx + 1)
    by_cases hwe : builderWithdrawableEpoch m a idx ≤ currentEpoch m a
    · by_cases hbal : builderBalance m a idx = 0
      · simp [hwe, hbal]; omega
      · simp [hwe, hbal]; omega
    · simp [hwe]; omega

private theorem loopAccesses_writes_empty (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false
  | 0, _, _, ha => by simp [loopAccesses] at ha
  | rem + 1, idx, acc, ha => by
    simp only [loopAccesses] at ha
    by_cases hwe : builderWithdrawableEpoch m a idx ≤ currentEpoch m a
    · by_cases hbal : builderBalance m a idx = 0
      · simp only [hwe, hbal, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
      · simp only [hwe, hbal, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons] at ha
        rcases ha with rfl | rfl | hrest
        · rfl
        · rfl
        · exact loopAccesses_writes_empty m a rem (idx + 1) acc hrest
    · simp only [hwe, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons] at ha
      rcases ha with rfl | hrest
      · rfl
      · exact loopAccesses_writes_empty m a rem (idx + 1) acc hrest

private theorem loopAccesses_reads_subset (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, idx + rem ≤ buildersCount m a →
      Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) →
      acc ∈ loopAccesses m a idx rem →
      ∀ p ∈ DataAccess.addresses acc,
        Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p
  | 0, _, _, _, _, ha, _, _ => by simp [loopAccesses] at ha
  | rem + 1, idx, acc, hsum, hfit, ha, p, hp => by
    simp only [loopAccesses] at ha
    have hidx : idx < buildersCount m a := by omega
    have hfit_we : Fits (builderAddr m a idx + builderWithdrawableEpochOffset) 8 := by
      unfold Fits at hfit ⊢; unfold builderAddr builderWithdrawableEpochOffset builderMemBytes at *
      have hmul : 96 * (idx + 1) ≤ 96 * buildersCount m a := Nat.mul_le_mul_left 96 hidx
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    have hfit_bal : Fits (builderAddr m a idx + builderBalanceOffset) 8 := by
      unfold Fits at hfit ⊢; unfold builderAddr builderBalanceOffset builderMemBytes at *
      have hmul : 96 * (idx + 1) ≤ 96 * buildersCount m a := Nat.mul_le_mul_left 96 hidx
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    by_cases hwe : builderWithdrawableEpoch m a idx ≤ currentEpoch m a
    · by_cases hbal : builderBalance m a idx = 0
      · simp only [hwe, hbal, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          rw [addr_add_nat _ j (by unfold Fits at hfit_we; omega)]
          exact within_builder_field m a hfit hidx builderWithdrawableEpochOffset (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          rw [addr_add_nat _ j (by unfold Fits at hfit_bal; omega)]
          exact within_builder_field m a hfit hidx builderBalanceOffset (by decide) j hj
      · simp only [hwe, hbal, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons] at ha
        rcases ha with rfl | rfl | hrest
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          rw [addr_add_nat _ j (by unfold Fits at hfit_we; omega)]
          exact within_builder_field m a hfit hidx builderWithdrawableEpochOffset (by decide) j hj
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          rw [addr_add_nat _ j (by unfold Fits at hfit_bal; omega)]
          exact within_builder_field m a hfit hidx builderBalanceOffset (by decide) j hj
        · exact loopAccesses_reads_subset m a rem (idx + 1) acc (by omega) hfit hrest p hp
    · simp only [hwe, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons] at ha
      rcases ha with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [addr_add_nat _ j (by unfold Fits at hfit_we; omega)]
        exact within_builder_field m a hfit hidx builderWithdrawableEpochOffset (by decide) j hj
      · exact loopAccesses_reads_subset m a rem (idx + 1) acc (by omega) hfit hrest p hp

/-! ### Tail & Loop Execution -/

private theorem tail_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (resVal : Nat)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 10)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.out)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 resVal)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 3 ∧
      evs.flatMap Event.accesses = [⟨true, addr a.out, 8⟩] ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 resVal) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  have hlen_code : e.prog.code.length = 4 * (presetWords a.preset).size := by
    rw [himg]; simpa [Array.length_toList] using ofWords_code_length e.base (presetWords a.preset).toList
  -- +10: str x4, [x1]
  have hf10 : e.prog.fetchMem s.mem s.pc = some iStrOut := by
    rw [hpc, fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset + 10)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt10 a.preset
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iStrOut s := ⟨_, rfl⟩
  have hs1_st := step_str_off e.prog s 4#5 1#5 0#64 (addr a.out) (BitVec.ofNat 64 resVal)
    (by rw [hx1, BitVec.add_zero]) hx4 (by rw [hmem]; exact hcanW_out)
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 11)) := by
    rw [hs1_pc_raw, hpc]; exact pc_step e.base (loopBase a.preset + 10)
  have hs1_mem : s1.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 resVal) := by
    rw [hs1_mem_raw, hmem]
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
  have hs1_lod : e.prog.CodeLoaded s1.mem := by
    rw [hs1_mem]
    exact codeLoaded_write64_outside hlod (congrArg Arm64.Program.base himg) hlen_code a.out
      (BitVec.ofNat 64 resVal) hfit_out
      (fun p hp => by have := hdataApart p hp; unfold image at this; rwa [htb] at this)
  -- +11: mov x0, #0
  have hf11 : e.prog.fetchMem s1.mem s1.pc = some iRetMov0 := by
    rw [hs1_pc, fetch_at e a.preset s1.mem himg hs1_lod (loopBase a.preset + 11)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt11 a.preset
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iRetMov0 s1 := ⟨_, rfl⟩
  have hs2_st := step_movz e.prog s1 0#5 (by decide) 0#16
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x0, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 12)) := by
    rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base (loopBase a.preset + 11)
  have hs2_mem : s2.mem = s1.mem := hs2_mem_raw
  have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
  -- +12: ret x30
  have hf12 : e.prog.fetchMem s2.mem s2.pc = some iRet := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset s1.mem himg hs1_lod (loopBase a.preset + 12)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lt12 a.preset
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet s2 := ⟨_, rfl⟩
  have hf_st := step_ret e.prog s2
  rw [← hf] at hf_st
  obtain ⟨hf_pc_raw, hf_mem_raw, hf_run_raw, hf_sp_raw, hf_reg⟩ := hf_st
  have hf_run : f.status = .Running := hf_run_raw.trans hs2_run
  have hf_pc : f.pc = ret e := by
    rw [hf_pc_raw, hs2_reg 30#5 (by decide), hs1_reg 30#5, hx30]
  have hwalk : DWalk e.prog e.mkEvent 0 s f [e.mkEvent iStrOut s, e.mkEvent iRetMov0 s1, e.mkEvent iRet s2] := by
    apply dwalk_step_nc hrun hf10 rfl rfl
    rw [← hs1]
    apply dwalk_step_nc hs1_run hf11 rfl rfl
    rw [← hs2, hf]
    exact .last hs2_run hf12 rfl (by rw [← hf]; exact hf_run)
  have hev0 : e.mkEvent iStrOut s = ⟨s.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hsp, hx1, BitVec.add_zero]
  have hev1 : e.mkEvent iRetMov0 s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
  have hev2 : e.mkEvent iRet s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
  refine ⟨f, _, hwalk, rfl, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp_raw.trans hs2_sp, ?_, ?_, ?_⟩
  · simp [hev0, hev1, hev2]
  · simp [calls, hev0, hev1, hev2]
  · exact stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2])
  · rw [hf_mem_raw, hs2_mem, hs1_mem]
  · intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    dsimp only [argReg] at hsaved ⊢
    rw [hf_reg (BitVec.ofNat 5 k), hs2_reg (BitVec.ofNat 5 k) hne0, hs1_reg (BitVec.ofNat 5 k)]
    exact hsaved k hk1 hk2
  · dsimp only [argReg] at hx18 ⊢
    rw [hf_reg (BitVec.ofNat 5 18), hs2_reg (BitVec.ofNat 5 18) (by decide), hs1_reg (BitVec.ofNat 5 18)]
    exact hx18
  · dsimp only [argReg]; rw [hf_reg 0#5, hs2_x0]; rfl

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    (hcan_part : ∀ p, Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p →
      e.state.mem.canRead p 1 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true) :
    ∀ rem idx, idx + rem = buildersCount m a →
      ∀ s : Arm64.State,
        s.status = .Running →
        s.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) →
        s.mem = e.state.mem →
        s.sp = e.state.sp →
        s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (currentEpoch m a) →
        s.readReg64 (.gpr 1#5) = addr a.out →
        s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (buildersCount m a) →
        s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 idx →
        s.readReg64 (.gpr 2#5) = addr (builderAddr m a idx) →
        (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
        s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
        s.readReg64 (.gpr 30#5) = ret e →
        ∃ f evs,
          DWalk e.prog e.mkEvent 0 s f evs ∧
          evs.length = loopSteps m a idx rem + 3 ∧
          evs.flatMap Event.accesses = loopAccesses m a idx rem ++ [⟨true, addr a.out, 8⟩] ∧
          calls e evs = [] ∧
          stackUse e evs = 0 ∧
          f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (findRem m a idx rem)) ∧
          f.status = .Running ∧
          f.pc = ret e ∧
          f.sp = e.state.sp ∧
          (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
          f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          f.readReg64 (argReg 0) = 0#64 := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum s hrun hpc hmem hsp hx9 hx1 hx3 hx4 hx2 hsaved hx18 hx30
    have hidx_eq : idx = buildersCount m a := by omega
    have hcnt_lt : buildersCount m a < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m (a.state + buildersCountOffset a.preset)
    have hidx_lt : idx < 2 ^ 64 := hidx_eq ▸ hcnt_lt
    -- +0: cmp x4, x3
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCmpIdx := by
      rw [hpc, fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      simpa [Nat.add_zero] using dec_lt0 a.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCmpIdx s := ⟨_, rfl⟩
    have hs1_st := step_cmp_subs e.prog s 4#5 3#5
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, hs1_ps_raw, hs1_reg⟩ := hs1_st
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 1)) := by
      rw [hs1_pc_raw, hpc]; exact pc_step e.base (loopBase a.preset)
    have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
    have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
    have hs1_c : s1.pstate.c = true := by
      rw [hs1_ps_raw, cmp_cs_flag, hx4, hx3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hcnt_lt, decide_eq_true (by omega)]
    -- +1: b.hs -> +10
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iBhsExit := by
      rw [hs1_mem, hs1_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 1)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt1 a.preset
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iBhsExit s1 := ⟨_, rfl⟩
    have hs2_st := step_bcond_cs e.prog s1 0x24#64
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 10)) := by
      rw [hs2_pc_raw, hs1_c]; simp only [reduceIte]
      rw [hs1_pc, show (0x24#64 : BitVec 64) = BitVec.ofNat 64 (4 * 9) from rfl,
        pc_jump e.base (loopBase a.preset + 1) 9, show loopBase a.preset + 1 + 9 = loopBase a.preset + 10 by omega]
    have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by rw [hs2_reg 1#5, hs1_reg 1#5, hx1]
    have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (findRem m a idx 0) := by
      rw [hs2_reg 4#5, hs1_reg 4#5, hx4]; rfl
    have hs2_saved : ∀ k, 19 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2; dsimp only [argReg] at hsaved ⊢; rw [hs2_reg _, hs1_reg _, hsaved k hk1 hk2]
    have hs2_x18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      dsimp only [argReg] at hx18 ⊢; rw [hs2_reg _, hs1_reg _, hx18]
    have hs2_x30 : s2.readReg64 (.gpr 30#5) = ret e := by rw [hs2_reg 30#5, hs1_reg 30#5, hx30]
    obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl, hf_mem, hf_run, hf_pc, hf_sp,
        hf_saved, hf_x18, hf_x0⟩ :=
      tail_eval e m a himg hmk htb hfit_out hdataApart hlod (findRem m a idx 0)
        s2 hs2_run hs2_pc hs2_mem hs2_sp hs2_x1 hs2_x4 hcanW_out hs2_saved hs2_x18 hs2_x30
    have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent iCmpIdx s :: e.mkEvent iBhsExit s1 :: evs_tl) := by
      apply dwalk_step_nc hrun hf0 rfl rfl
      rw [← hs1]
      apply dwalk_step_nc hs1_run hf1 rfl rfl
      rw [← hs2]
      exact hwalk_tl
    have hev0 : e.mkEvent iCmpIdx s = ⟨s.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hev1 : e.mkEvent iBhsExit s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
    refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
    · simp [loopSteps, hlen_tl]
    · simp [loopAccesses, hev0, hev1, hacc_tl]
    · change calls e ([e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1] ++ evs_tl) = []
      rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0, hev1]
    · change stackUse e ([e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1] ++ evs_tl) = 0
      rw [stackUse_append e [e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1] evs_tl
        (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1]))]
      exact hstack_tl
  | succ rem ih =>
    intro idx hsum s hrun hpc hmem hsp hx9 hx1 hx3 hx4 hx2 hsaved hx18 hx30
    have hcnt_lt : buildersCount m a < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m (a.state + buildersCountOffset a.preset)
    have hidx_lt_cnt : idx < buildersCount m a := by omega
    have hidx_lt : idx < 2 ^ 64 := Nat.lt_trans hidx_lt_cnt hcnt_lt
    have hepoch_lt : currentEpoch m a < 2 ^ 64 := by
      have := GetIndexForNewBuilder.u64At_lt m (a.state + beaconStateSlotOffset)
      unfold currentEpoch stateSlot
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
    -- +0: cmp x4, x3
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCmpIdx := by
      rw [hpc, fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      simpa [Nat.add_zero] using dec_lt0 a.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCmpIdx s := ⟨_, rfl⟩
    have hs1_st := step_cmp_subs e.prog s 4#5 3#5
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, hs1_ps_raw, hs1_reg⟩ := hs1_st
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 1)) := by
      rw [hs1_pc_raw, hpc]; exact pc_step e.base (loopBase a.preset)
    have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
    have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
    have hs1_c : s1.pstate.c = false := by
      rw [hs1_ps_raw, cmp_cs_flag, hx4, hx3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hcnt_lt, decide_eq_false (by omega)]
    -- +1: b.hs not taken -> +2
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some iBhsExit := by
      rw [hs1_mem, hs1_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 1)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt1 a.preset
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iBhsExit s1 := ⟨_, rfl⟩
    have hs2_st := step_bcond_cs e.prog s1 0x24#64
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 2)) := by
      rw [hs2_pc_raw, hs1_c]; simp only [Bool.false_eq_true, reduceIte]
      rw [hs1_pc]; exact pc_step e.base (loopBase a.preset + 1)
    have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr (builderAddr m a idx) := by
      rw [hs2_reg 2#5, hs1_reg 2#5, hx2]
    -- +2: ldr x5, [x2, #0x58]
    have hfit_we : Fits (builderAddr m a idx + builderWithdrawableEpochOffset) 8 := by
      unfold Fits at hfit_part ⊢; unfold builderAddr builderWithdrawableEpochOffset builderMemBytes at *
      have hmul : 96 * (idx + 1) ≤ 96 * buildersCount m a := Nat.mul_le_mul_left 96 hidx_lt_cnt
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    have hea_we : s2.readReg64 (.gpr 2#5) + 0x58#64 = addr (builderAddr m a idx + builderWithdrawableEpochOffset) := by
      rw [hs2_x2, show (0x58#64 : BitVec 64) = BitVec.ofNat 64 builderWithdrawableEpochOffset from rfl]
      exact addr_add_nat _ _ (by unfold Fits at hfit_we; omega)
    have hcan_we : s2.mem.canRead (addr (builderAddr m a idx + builderWithdrawableEpochOffset)) 8 = true := by
      rw [hs2_mem]
      exact canRead8_of_within e.state.mem _ _ hcan_part _ hfit_we
        (fun j hj => @within_builder_field m a hfit_part idx hidx_lt_cnt builderWithdrawableEpochOffset (by decide) j hj)
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some iLdrWe := by
      rw [hs2_mem, hs2_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 2)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt2 a.preset
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iLdrWe s2 := ⟨_, rfl⟩
    have hs3_st := step_ldr_off e.prog s2 5#5 2#5 (by decide) 0x58#64 _ hea_we hcan_we
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x5_raw, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 3)) := by
      rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base (loopBase a.preset + 2)
    have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
    have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (builderWithdrawableEpoch m a idx) := by
      rw [hs3_x5_raw, hs2_mem]; exact read64_eq_u64At e.state.mem m hmem0 _
    have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs3_reg 9#5 (by decide), hs2_reg 9#5, hs1_reg 9#5, hx9]
    -- +3: cmp x5, x9
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some iCmpWe := by
      rw [hs3_mem, hs3_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 3)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt3 a.preset
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iCmpWe s3 := ⟨_, rfl⟩
    have hs4_st := step_cmp_subs e.prog s3 5#5 9#5
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, hs4_ps_raw, hs4_reg⟩ := hs4_st
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 4)) := by
      rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base (loopBase a.preset + 3)
    have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
    have hwe_lt : builderWithdrawableEpoch m a idx < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
    have hs4_hi : (s4.pstate.c && !s4.pstate.z) =
        decide (currentEpoch m a < builderWithdrawableEpoch m a idx) := by
      rw [hs4_ps_raw, cmp_hi_flag, hs3_x5, hs3_x9, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hwe_lt, Nat.mod_eq_of_lt hepoch_lt]
    -- +4: b.hi +0xc -> +7
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some iBhiNext := by
      rw [hs4_mem, hs4_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 4)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lt4 a.preset
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iBhiNext s4 := ⟨_, rfl⟩
    have hs5_st := step_bcond_hi e.prog s4 0xc#64
    rw [← hs5] at hs5_st
    obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_reg⟩ := hs5_st
    have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
    have hev0 : e.mkEvent iCmpIdx s = ⟨s.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
    have hev1 : e.mkEvent iBhsExit s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
    have hev2 : e.mkEvent iLdrWe s2 = ⟨s2.pc, e.state.sp,
        [⟨false, addr (builderAddr m a idx + builderWithdrawableEpochOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs2_sp, hea_we]
    have hev3 : e.mkEvent iCmpWe s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
    have hev4 : e.mkEvent iBhiNext s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
    by_cases hwe : builderWithdrawableEpoch m a idx ≤ currentEpoch m a
    · have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 5)) := by
        rw [hs5_pc_raw, hs4_hi, decide_eq_false (by omega)]; simp only [Bool.false_eq_true, reduceIte]
        rw [hs4_pc]; exact pc_step e.base (loopBase a.preset + 4)
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr (builderAddr m a idx) := by
        rw [hs5_reg 2#5, hs4_reg 2#5, hs3_reg 2#5 (by decide), hs2_x2]
      -- +5: ldr x5, [x2, #0x48]
      have hfit_bal : Fits (builderAddr m a idx + builderBalanceOffset) 8 := by
        unfold Fits at hfit_part ⊢; unfold builderAddr builderBalanceOffset builderMemBytes at *
        have hmul : 96 * (idx + 1) ≤ 96 * buildersCount m a := Nat.mul_le_mul_left 96 hidx_lt_cnt
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      have hea_bal : s5.readReg64 (.gpr 2#5) + 0x48#64 = addr (builderAddr m a idx + builderBalanceOffset) := by
        rw [hs5_x2, show (0x48#64 : BitVec 64) = BitVec.ofNat 64 builderBalanceOffset from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_bal; omega)
      have hcan_bal : s5.mem.canRead (addr (builderAddr m a idx + builderBalanceOffset)) 8 = true := by
        rw [hs5_mem]
        exact canRead8_of_within e.state.mem _ _ hcan_part _ hfit_bal
          (fun j hj => @within_builder_field m a hfit_part idx hidx_lt_cnt builderBalanceOffset (by decide) j hj)
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some iLdrBal := by
        rw [hs5_mem, hs5_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 5)
          (by cases a.preset <;> simp [loopBase, presetWords_size])]
        exact dec_lt5 a.preset
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iLdrBal s5 := ⟨_, rfl⟩
      have hs6_st := step_ldr_off e.prog s5 5#5 2#5 (by decide) 0x48#64 _ hea_bal hcan_bal
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x5_raw, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 6)) := by
        rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base (loopBase a.preset + 5)
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      have hbal_lt : builderBalance m a idx < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
      have hs6_x5 : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (builderBalance m a idx) := by
        rw [hs6_x5_raw, hs5_mem]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- +6: cbz x5, +0x10 -> +10
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some iCbzExit := by
        rw [hs6_mem, hs6_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 6)
          (by cases a.preset <;> simp [loopBase, presetWords_size])]
        exact dec_lt6 a.preset
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iCbzExit s6 := ⟨_, rfl⟩
      have hs7_st := step_cbz e.prog s6 5#5 0x10#64
      rw [← hs7] at hs7_st
      obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_reg⟩ := hs7_st
      have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
      have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
      have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
      have hev5 : e.mkEvent iLdrBal s5 = ⟨s5.pc, e.state.sp,
          [⟨false, addr (builderAddr m a idx + builderBalanceOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs5_sp, hea_bal]
      have hev6 : e.mkEvent iCbzExit s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      have hbeq : (s6.readReg64 (.gpr 5#5) == 0#64) = decide (builderBalance m a idx = 0) := by
        rw [hs6_x5]
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro h; have : (BitVec.ofNat 64 (builderBalance m a idx)).toNat = 0 := by rw [h]; rfl
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_lt] at this
        · intro h; simp [h]
      by_cases hbal : builderBalance m a idx = 0
      · have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 10)) := by
          rw [hs7_pc_raw, hbeq, decide_eq_true hbal]; simp only [reduceIte]
          rw [hs6_pc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) from rfl,
            pc_jump e.base (loopBase a.preset + 6) 4, show loopBase a.preset + 6 + 4 = loopBase a.preset + 10 by omega]
        have hs7_other : ∀ j : BitVec 5, j ≠ 5#5 → s7.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
          intro j hj5
          rw [hs7_reg j, hs6_reg j hj5, hs5_reg j, hs4_reg j, hs3_reg j hj5, hs2_reg j, hs1_reg j]
        have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.out := by rw [hs7_other 1#5 (by decide), hx1]
        have hs7_x4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (findRem m a idx (rem + 1)) := by
          rw [hs7_other 4#5 (by decide), hx4]; simp [findRem, hwe, hbal]
        have hs7_saved : ∀ k, 19 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          dsimp only [argReg] at hsaved ⊢; rw [hs7_other _ hne5, hsaved k hk1 hk2]
        have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
          dsimp only [argReg] at hx18 ⊢; rw [hs7_other _ (by decide), hx18]
        have hs7_x30 : s7.readReg64 (.gpr 30#5) = ret e := by rw [hs7_other 30#5 (by decide), hx30]
        obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl, hf_mem, hf_run, hf_pc, hf_sp,
            hf_saved, hf_x18, hf_x0⟩ :=
          tail_eval e m a himg hmk htb hfit_out hdataApart hlod (findRem m a idx (rem + 1))
            s7 hs7_run hs7_pc hs7_mem hs7_sp hs7_x1 hs7_x4 hcanW_out hs7_saved hs7_x18 hs7_x30
        have hwalk : DWalk e.prog e.mkEvent 0 s f
            (e.mkEvent iCmpIdx s :: e.mkEvent iBhsExit s1 :: e.mkEvent iLdrWe s2 ::
             e.mkEvent iCmpWe s3 :: e.mkEvent iBhiNext s4 :: e.mkEvent iLdrBal s5 ::
             e.mkEvent iCbzExit s6 :: evs_tl) := by
          apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
          apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
          apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
          apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
          apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
          apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
          apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]
          exact hwalk_tl
        refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
        · simp [loopSteps, hwe, hbal, hlen_tl]
        · simp [loopAccesses, hwe, hbal, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hacc_tl]
        · change calls e ([e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1, e.mkEvent iLdrWe s2, e.mkEvent iCmpWe s3, e.mkEvent iBhiNext s4, e.mkEvent iLdrBal s5, e.mkEvent iCbzExit s6] ++ evs_tl) = []
          rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6]
        · change stackUse e ([e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1, e.mkEvent iLdrWe s2,
              e.mkEvent iCmpWe s3, e.mkEvent iBhiNext s4, e.mkEvent iLdrBal s5,
              e.mkEvent iCbzExit s6] ++ evs_tl) = 0
          rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6]))]
          exact hstack_tl
      · have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)) := by
          rw [hs7_pc_raw, hbeq, decide_eq_false hbal]; simp only [Bool.false_eq_true, reduceIte]
          rw [hs6_pc]; exact pc_step e.base (loopBase a.preset + 6)
        have hs7_other : ∀ j : BitVec 5, j ≠ 5#5 → s7.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
          intro j hj5
          rw [hs7_reg j, hs6_reg j hj5, hs5_reg j, hs4_reg j, hs3_reg j hj5, hs2_reg j, hs1_reg j]
        -- +7: add x2, x2, #0x60
        have hf7 : e.prog.fetchMem s7.mem s7.pc = some iAddPtr := by
          rw [hs7_mem, hs7_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 7)
            (by cases a.preset <;> simp [loopBase, presetWords_size])]
          exact dec_lt7 a.preset
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iAddPtr s7 := ⟨_, rfl⟩
        have hs8_st := step_add_imm e.prog s7 2#5 2#5 (by decide) 0x060#12
        rw [← hs8] at hs8_st
        obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x2_raw, hs8_reg⟩ := hs8_st
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 8)) := by
          rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base (loopBase a.preset + 7)
        have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
        have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
        have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
        -- +8: add x4, x4, #1
        have hf8 : e.prog.fetchMem s8.mem s8.pc = some iAddIdx := by
          rw [hs8_mem, hs8_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 8)
            (by cases a.preset <;> simp [loopBase, presetWords_size])]
          exact dec_lt8 a.preset
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iAddIdx s8 := ⟨_, rfl⟩
        have hs9_st := step_add_imm e.prog s8 4#5 4#5 (by decide) 1#12
        rw [← hs9] at hs9_st
        obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_x4_raw, hs9_reg⟩ := hs9_st
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 9)) := by
          rw [hs9_pc_raw, hs8_pc]; exact pc_step e.base (loopBase a.preset + 8)
        have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
        have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
        have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
        -- +9: b -> +0
        have hf9 : e.prog.fetchMem s9.mem s9.pc = some iLoopB := by
          rw [hs9_mem, hs9_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 9)
            (by cases a.preset <;> simp [loopBase, presetWords_size])]
          exact dec_lt9 a.preset
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iLoopB s9 := ⟨_, rfl⟩
        have hs10_st := step_b e.prog s9 0xffffffffffffffdc#64
        rw [← hs10] at hs10_st
        obtain ⟨hs10_pc_raw, hs10_mem_raw, hs10_run_raw, hs10_sp_raw, _, hs10_reg⟩ := hs10_st
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
          rw [hs10_pc_raw, hs9_pc]; exact pc_back_jump e.base (loopBase a.preset)
        have hs10_mem : s10.mem = e.state.mem := hs10_mem_raw.trans hs9_mem
        have hs10_run : s10.status = .Running := hs10_run_raw.trans hs9_run
        have hs10_sp : s10.sp = e.state.sp := hs10_sp_raw.trans hs9_sp
        have hs10_other : ∀ j : BitVec 5, j ≠ 2#5 → j ≠ 4#5 → j ≠ 5#5 →
            s10.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
          intro j hj2 hj4 hj5
          rw [hs10_reg j, hs9_reg j hj4, hs8_reg j hj2, hs7_other j hj5]
        have hs10_x9 : s10.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (currentEpoch m a) := by
          rw [hs10_other 9#5 (by decide) (by decide) (by decide), hx9]
        have hs10_x1 : s10.readReg64 (.gpr 1#5) = addr a.out := by
          rw [hs10_other 1#5 (by decide) (by decide) (by decide), hx1]
        have hs10_x3 : s10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (buildersCount m a) := by
          rw [hs10_other 3#5 (by decide) (by decide) (by decide), hx3]
        have hs10_x4 : s10.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (idx + 1) := by
          rw [hs10_reg 4#5, hs9_x4_raw, hs8_reg 4#5 (by decide), hs7_other 4#5 (by decide), hx4,
            show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl, ← BitVec.ofNat_add]
        have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr (builderAddr m a (idx + 1)) := by
          have hbm : builderAddr m a idx + builderMemBytes = builderAddr m a (idx + 1) := by
            unfold builderAddr builderMemBytes; omega
          rw [hs10_reg 2#5, hs9_reg 2#5 (by decide), hs8_x2_raw, hs7_other 2#5 (by decide), hx2,
            show (0x060#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 builderMemBytes from rfl,
            ← BitVec.ofNat_add, hbm]
        have hs10_saved : ∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          dsimp only [argReg] at hsaved ⊢; rw [hs10_other _ hne2 hne4 hne5, hsaved k hk1 hk2]
        have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
          dsimp only [argReg] at hx18 ⊢; rw [hs10_other _ (by decide) (by decide) (by decide), hx18]
        have hs10_x30 : s10.readReg64 (.gpr 30#5) = ret e := by
          rw [hs10_other 30#5 (by decide) (by decide) (by decide), hx30]
        obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl, hf_mem, hf_run, hf_pc, hf_sp,
            hf_saved, hf_x18, hf_x0⟩ :=
          ih (idx + 1) (by omega) s10 hs10_run hs10_pc hs10_mem hs10_sp hs10_x9 hs10_x1 hs10_x3
            hs10_x4 hs10_x2 hs10_saved hs10_x18 hs10_x30
        have hev7 : e.mkEvent iAddPtr s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
        have hev8 : e.mkEvent iAddIdx s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
        have hev9 : e.mkEvent iLoopB s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs9_sp]
        have hwalk : DWalk e.prog e.mkEvent 0 s f
            (e.mkEvent iCmpIdx s :: e.mkEvent iBhsExit s1 :: e.mkEvent iLdrWe s2 ::
             e.mkEvent iCmpWe s3 :: e.mkEvent iBhiNext s4 :: e.mkEvent iLdrBal s5 ::
             e.mkEvent iCbzExit s6 :: e.mkEvent iAddPtr s7 :: e.mkEvent iAddIdx s8 ::
             e.mkEvent iLoopB s9 :: evs_tl) := by
          apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
          apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
          apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
          apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
          apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
          apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
          apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]
          apply dwalk_step_nc hs7_run hf7 rfl rfl; rw [← hs8]
          apply dwalk_step_nc hs8_run hf8 rfl rfl; rw [← hs9]
          apply dwalk_step_nc hs9_run hf9 rfl rfl; rw [← hs10]
          exact hwalk_tl
        refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
        · simp [loopSteps, hwe, hbal, hlen_tl]; omega
        · simp [loopAccesses, hwe, hbal, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hacc_tl]
        · change calls e ([e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1, e.mkEvent iLdrWe s2, e.mkEvent iCmpWe s3, e.mkEvent iBhiNext s4, e.mkEvent iLdrBal s5, e.mkEvent iCbzExit s6, e.mkEvent iAddPtr s7, e.mkEvent iAddIdx s8, e.mkEvent iLoopB s9] ++ evs_tl) = []
          rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
        · change stackUse e ([e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1, e.mkEvent iLdrWe s2,
              e.mkEvent iCmpWe s3, e.mkEvent iBhiNext s4, e.mkEvent iLdrBal s5,
              e.mkEvent iCbzExit s6, e.mkEvent iAddPtr s7, e.mkEvent iAddIdx s8,
              e.mkEvent iLoopB s9] ++ evs_tl) = 0
          rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]))]
          exact hstack_tl
        · simpa [findRem, hwe, hbal] using hf_mem
    · -- ¬ (builderWithdrawableEpoch ≤ currentEpoch): b.hi taken to +7
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)) := by
        rw [hs5_pc_raw, hs4_hi, decide_eq_true (by omega)]; simp only [reduceIte]
        rw [hs4_pc, show (0xc#64 : BitVec 64) = BitVec.ofNat 64 (4 * 3) from rfl,
          pc_jump e.base (loopBase a.preset + 4) 3, show loopBase a.preset + 4 + 3 = loopBase a.preset + 7 by omega]
      have hs5_other : ∀ j : BitVec 5, j ≠ 5#5 → s5.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj5
        rw [hs5_reg j, hs4_reg j, hs3_reg j hj5, hs2_reg j, hs1_reg j]
      -- +7: add x2, x2, #0x60
      have hf7 : e.prog.fetchMem s5.mem s5.pc = some iAddPtr := by
        rw [hs5_mem, hs5_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 7)
          (by cases a.preset <;> simp [loopBase, presetWords_size])]
        exact dec_lt7 a.preset
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iAddPtr s5 := ⟨_, rfl⟩
      have hs6_st := step_add_imm e.prog s5 2#5 2#5 (by decide) 0x060#12
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x2_raw, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 8)) := by
        rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base (loopBase a.preset + 7)
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      -- +8: add x4, x4, #1
      have hf8 : e.prog.fetchMem s6.mem s6.pc = some iAddIdx := by
        rw [hs6_mem, hs6_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 8)
          (by cases a.preset <;> simp [loopBase, presetWords_size])]
        exact dec_lt8 a.preset
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iAddIdx s6 := ⟨_, rfl⟩
      have hs7_st := step_add_imm e.prog s6 4#5 4#5 (by decide) 1#12
      rw [← hs7] at hs7_st
      obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_x4_raw, hs7_reg⟩ := hs7_st
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 9)) := by
        rw [hs7_pc_raw, hs6_pc]; exact pc_step e.base (loopBase a.preset + 8)
      have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
      have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
      have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
      -- +9: b -> +0
      have hf9 : e.prog.fetchMem s7.mem s7.pc = some iLoopB := by
        rw [hs7_mem, hs7_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 9)
          (by cases a.preset <;> simp [loopBase, presetWords_size])]
        exact dec_lt9 a.preset
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iLoopB s7 := ⟨_, rfl⟩
      have hs8_st := step_b e.prog s7 0xffffffffffffffdc#64
      rw [← hs8] at hs8_st
      obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_reg⟩ := hs8_st
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs8_pc_raw, hs7_pc]; exact pc_back_jump e.base (loopBase a.preset)
      have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
      have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
      have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
      have hs8_other : ∀ j : BitVec 5, j ≠ 2#5 → j ≠ 4#5 → j ≠ 5#5 →
          s8.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj2 hj4 hj5
        rw [hs8_reg j, hs7_reg j hj4, hs6_reg j hj2, hs5_other j hj5]
      have hs8_x9 : s8.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs8_other 9#5 (by decide) (by decide) (by decide), hx9]
      have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.out := by
        rw [hs8_other 1#5 (by decide) (by decide) (by decide), hx1]
      have hs8_x3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs8_other 3#5 (by decide) (by decide) (by decide), hx3]
      have hs8_x4 : s8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (idx + 1) := by
        rw [hs8_reg 4#5, hs7_x4_raw, hs6_reg 4#5 (by decide), hs5_other 4#5 (by decide), hx4,
          show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl, ← BitVec.ofNat_add]
      have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr (builderAddr m a (idx + 1)) := by
        have hbm : builderAddr m a idx + builderMemBytes = builderAddr m a (idx + 1) := by
          unfold builderAddr builderMemBytes; omega
        rw [hs8_reg 2#5, hs7_reg 2#5 (by decide), hs6_x2_raw, hs5_other 2#5 (by decide), hx2,
          show (0x060#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 builderMemBytes from rfl,
          ← BitVec.ofNat_add, hbm]
      have hs8_saved : ∀ k, 19 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        dsimp only [argReg] at hsaved ⊢; rw [hs8_other _ hne2 hne4 hne5, hsaved k hk1 hk2]
      have hs8_x18 : s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        dsimp only [argReg] at hx18 ⊢; rw [hs8_other _ (by decide) (by decide) (by decide), hx18]
      have hs8_x30 : s8.readReg64 (.gpr 30#5) = ret e := by
        rw [hs8_other 30#5 (by decide) (by decide) (by decide), hx30]
      obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl, hf_mem, hf_run, hf_pc, hf_sp,
          hf_saved, hf_x18, hf_x0⟩ :=
        ih (idx + 1) (by omega) s8 hs8_run hs8_pc hs8_mem hs8_sp hs8_x9 hs8_x1 hs8_x3
          hs8_x4 hs8_x2 hs8_saved hs8_x18 hs8_x30
      have hev7 : e.mkEvent iAddPtr s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev8 : e.mkEvent iAddIdx s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      have hev9 : e.mkEvent iLoopB s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
      have hwalk : DWalk e.prog e.mkEvent 0 s f
          (e.mkEvent iCmpIdx s :: e.mkEvent iBhsExit s1 :: e.mkEvent iLdrWe s2 ::
           e.mkEvent iCmpWe s3 :: e.mkEvent iBhiNext s4 :: e.mkEvent iAddPtr s5 ::
           e.mkEvent iAddIdx s6 :: e.mkEvent iLoopB s7 :: evs_tl) := by
        apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
        apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
        apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
        apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
        apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
        apply dwalk_step_nc hs5_run hf7 rfl rfl; rw [← hs6]
        apply dwalk_step_nc hs6_run hf8 rfl rfl; rw [← hs7]
        apply dwalk_step_nc hs7_run hf9 rfl rfl; rw [← hs8]
        exact hwalk_tl
      refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
      · simp [loopSteps, hwe, hlen_tl]; omega
      · simp [loopAccesses, hwe, hev0, hev1, hev2, hev3, hev4, hev7, hev8, hev9, hacc_tl]
      · change calls e ([e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1, e.mkEvent iLdrWe s2, e.mkEvent iCmpWe s3, e.mkEvent iBhiNext s4, e.mkEvent iAddPtr s5, e.mkEvent iAddIdx s6, e.mkEvent iLoopB s7] ++ evs_tl) = []
        rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev7, hev8, hev9]
      · change stackUse e ([e.mkEvent iCmpIdx s, e.mkEvent iBhsExit s1, e.mkEvent iLdrWe s2,
            e.mkEvent iCmpWe s3, e.mkEvent iBhiNext s4, e.mkEvent iAddPtr s5,
            e.mkEvent iAddIdx s6, e.mkEvent iLoopB s7] ++ evs_tl) = 0
        rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev7, hev8, hev9]))]
        exact hstack_tl
      · simpa [findRem, hwe] using hf_mem

/-! ### Full Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = (loopBase a.preset) + loopSteps m a 0 (buildersCount m a) + 3 ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  obtain ⟨⟨_hfix, hadm_base⟩, hvm⟩ := hadm
  obtain ⟨v, hv_mem, hv_preset, himg_v, htb_v, hmk, hentry⟩ := hvm
  have hvw : variantWords v = presetWords a.preset := variantWords_eq_presetWords hv_mem hv_preset
  have himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList := by
    rw [← hvw]; exact himg_v
  have htb : e.textBytes = 4 * (presetWords a.preset).size := by
    rw [← hvw]; exact htb_v
  obtain ⟨_hal, hfit_st, _hpart_al, _hpart_ge, hfit_part, _hout_al, hfit_out, _hapart1, _hapart2⟩ := hent
  have hlod := hadm_base.loaded
  have hdataApart := hadm_base.dataApart
  have hrun0 := hadm_base.running
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm_base.pc, hentry]
  have hmem0 := hadm_base.memory
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hadm_base.argRegs 0 (by simp [argsList, GetIndexForNewBuilder.argsList])
    simpa [argReg, argsList, GetIndexForNewBuilder.argsList] using h
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.out := by
    have h := hadm_base.argRegs 1 (by simp [argsList, GetIndexForNewBuilder.argsList])
    simpa [argReg, argsList, GetIndexForNewBuilder.argsList] using h
  have hcan_read : ∀ p, spec.readable m a p → e.state.mem.canRead p 1 = true := hadm_base.readPerm
  have hcan_part : ∀ p, Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p →
      e.state.mem.canRead p 1 = true := fun p hp => hcan_read p (Or.inr hp)
  have hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_within e.state.mem a.out hadm_base.writePerm hfit_out
  have hfit_slot : Fits (a.state + beaconStateSlotOffset) 8 :=
    fits_of_sub hfit_st (slot_offset_fits a.preset)
  have hcan_slot : e.state.mem.canRead (addr (a.state + beaconStateSlotOffset)) 8 = true :=
    canRead8_of_within e.state.mem _ _ (fun p hp => hcan_read p (Or.inl hp)) _ hfit_slot
      (fun j hj => @within_state_field a hfit_st beaconStateSlotOffset (slot_offset_fits a.preset) j hj)
  have hfit_ptr : Fits (a.state + buildersOffset a.preset) 8 :=
    fits_of_sub hfit_st (builders_offset_fits a.preset)
  have hcan_ptr : e.state.mem.canRead (addr (a.state + buildersOffset a.preset)) 8 = true :=
    canRead8_of_within e.state.mem _ _ (fun p hp => hcan_read p (Or.inl hp)) _ hfit_ptr
      (fun j hj => @within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj)
  have hfit_cnt : Fits (a.state + buildersCountOffset a.preset) 8 :=
    fits_of_sub hfit_st (builders_count_offset_fits a.preset)
  have hcan_cnt : e.state.mem.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true :=
    canRead8_of_within e.state.mem _ _ (fun p hp => hcan_read p (Or.inl hp)) _ hfit_cnt
      (fun j hj => @within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj)
  have hpro : ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = (loopBase a.preset) + loopSteps m a 0 (buildersCount m a) + 3 ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a)) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
    have hslot_lt : stateSlot m a < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
    have hepoch_lt : currentEpoch m a < 2 ^ 64 := by
      unfold currentEpoch; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hslot_lt
    have hpart_lt : buildersPartOffset m a < 2 ^ 64 := GetIndexForNewBuilder.u64At_lt m _
    have hba0 : builderAddr m a 0 = a.state + buildersPartOffset m a := by
      unfold builderAddr; simp
    cases hp : a.preset
    · -- Mainnet prologue (10 instructions)
      -- 0: ldr x9, [x0, #0x30]
      have hea0 : e.state.readReg64 (.gpr 0#5) + 0x30#64 = addr (a.state + beaconStateSlotOffset) := by
        rw [hx0, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 beaconStateSlotOffset from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_slot; omega)
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrSlot := by
        rw [hpc0, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 0 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m0
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrSlot e.state := ⟨_, rfl⟩
      have hs1_st := step_ldr_off e.prog e.state 9#5 0#5 (by decide) 0x30#64 _ hea0 hcan_slot
      rw [← hs1] at hs1_st
      obtain ⟨hs1_pc_raw, hs1_mem, hs1_run_raw, hs1_sp_raw, _, hs1_x9_raw, hs1_reg⟩ := hs1_st
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
        rw [hs1_pc_raw, hpc0]; exact pc_step e.base 0
      have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
      have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw
      have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (stateSlot m a) := by
        rw [hs1_x9_raw]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 1: lsr x9, x9, #5
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some imLsr := by
        rw [hs1_mem, hs1_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 1 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m1
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst imLsr s1 := ⟨_, rfl⟩
      have hs2_st := step_ubfm_lsr e.prog s1 9#5 9#5 (by decide) 5
      rw [← hs2] at hs2_st
      obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x9_raw, hs2_reg⟩ := hs2_st
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
      have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs2_x9_raw, hs1_x9]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt hepoch_lt, currentEpoch_eq_shift, hp]
        rfl
      -- 2: movz x16, #0xc4f8
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some imMovzPtr := by
        rw [hs2_mem, hs2_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 2 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m2
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imMovzPtr s2 := ⟨_, rfl⟩
      have hs3_st := step_movz e.prog s2 16#5 (by decide) 0xc4f8#16
      rw [← hs3] at hs3_st
      obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x16_raw, hs3_reg⟩ := hs3_st
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
      -- 3: movk x16, #0x29, lsl #16
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some imMovk := by
        rw [hs3_mem, hs3_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 3 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m3
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imMovk s3 := ⟨_, rfl⟩
      have hs4_st := step_movk16 e.prog s3 16#5 (by decide) 0x0029#16
      rw [← hs4] at hs4_st
      obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x16_raw, hs4_reg⟩ := hs4_st
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
        rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
      have hs4_x16 : s4.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersOffset .mainnet) := by
        rw [hs4_x16_raw, hs3_x16_raw]; decide
      -- 4: ldr x2, [x0, x16]
      have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs4_reg 0#5 (by decide), hs3_reg 0#5 (by decide), hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
      have hea4 : s4.readReg64 (.gpr 0#5) + s4.readReg64 (.gpr 16#5) = addr (a.state + buildersOffset .mainnet) := by
        rw [hs4_x0, hs4_x16]; exact addr_add_nat _ _ (by unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega)
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some imLdrPtr := by
        rw [hs4_mem, hs4_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 4 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imLdrPtr s4 := ⟨_, rfl⟩
      have hs5_st := step_ldr_reg e.prog s4 2#5 0#5 16#5 (by decide) _ hea4 (by rw [hs4_mem, ← hp]; exact hcan_ptr)
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x2_raw, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
        rw [hs5_x2_raw, hs4_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 5: movz x16, #0xc500
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some imMovzCnt := by
        rw [hs5_mem, hs5_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 5 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imMovzCnt s5 := ⟨_, rfl⟩
      have hs6_st := step_movz e.prog s5 16#5 (by decide) 0xc500#16
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x16_raw, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
        rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base 5
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      -- 6: movk x16, #0x29, lsl #16
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some imMovk := by
        rw [hs6_mem, hs6_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 6 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m6
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst imMovk s6 := ⟨_, rfl⟩
      have hs7_st := step_movk16 e.prog s6 16#5 (by decide) 0x0029#16
      rw [← hs7] at hs7_st
      obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_x16_raw, hs7_reg⟩ := hs7_st
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
        rw [hs7_pc_raw, hs6_pc]; exact pc_step e.base 6
      have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
      have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
      have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
      have hs7_x16 : s7.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersCountOffset .mainnet) := by
        rw [hs7_x16_raw, hs6_x16_raw]; decide
      -- 7: ldr x3, [x0, x16]
      have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs7_reg 0#5 (by decide), hs6_reg 0#5 (by decide), hs5_reg 0#5 (by decide), hs4_x0]
      have hea7 : s7.readReg64 (.gpr 0#5) + s7.readReg64 (.gpr 16#5) = addr (a.state + buildersCountOffset .mainnet) := by
        rw [hs7_x0, hs7_x16]; exact addr_add_nat _ _ (by unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega)
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some imLdrCnt := by
        rw [hs7_mem, hs7_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 7 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m7
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst imLdrCnt s7 := ⟨_, rfl⟩
      have hs8_st := step_ldr_reg e.prog s7 3#5 0#5 16#5 (by decide) _ hea7 (by rw [hs7_mem, ← hp]; exact hcan_cnt)
      rw [← hs8] at hs8_st
      obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x3_raw, hs8_reg⟩ := hs8_st
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base 7
      have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
      have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
      have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
      have hs8_x3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs8_x3_raw, hs7_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 8: add x2, x0, x2
      have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by rw [hs8_reg 0#5 (by decide), hs7_x0]
      have hs8_x2 : s8.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
        rw [hs8_reg 2#5 (by decide), hs7_reg 2#5 (by decide), hs6_reg 2#5 (by decide), hs5_x2]
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some iAddBase := by
        rw [hs8_mem, hs8_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 8 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m8
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iAddBase s8 := ⟨_, rfl⟩
      have hs9_st := step_add_shift e.prog s8 2#5 0#5 2#5 (by decide)
      rw [← hs9] at hs9_st
      obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_x2_raw, hs9_reg⟩ := hs9_st
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        rw [hs9_pc_raw, hs8_pc]; exact pc_step e.base 8
      have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
      have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
      have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
      have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr (builderAddr m a 0) := by
        rw [hs9_x2_raw, hs8_x0, hs8_x2, hba0, ← BitVec.ofNat_add]
      -- 9: mov x4, #0
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some iMovZeroIdx := by
        rw [hs9_mem, hs9_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 9 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m9
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iMovZeroIdx s9 := ⟨_, rfl⟩
      have hs10_st := step_movz e.prog s9 4#5 (by decide) 0#16
      rw [← hs10] at hs10_st
      obtain ⟨hs10_pc_raw, hs10_mem_raw, hs10_run_raw, hs10_sp_raw, _, hs10_x4_raw, hs10_reg⟩ := hs10_st
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs10_pc_raw, hs9_pc, hp]; exact pc_step e.base 9
      have hs10_mem : s10.mem = e.state.mem := hs10_mem_raw.trans hs9_mem
      have hs10_run : s10.status = .Running := hs10_run_raw.trans hs9_run
      have hs10_sp : s10.sp = e.state.sp := hs10_sp_raw.trans hs9_sp
      have hs10_other : ∀ k : BitVec 5, k ≠ 2#5 → k ≠ 3#5 → k ≠ 4#5 → k ≠ 9#5 → k ≠ 16#5 →
          s10.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
        intro k hk2 hk3 hk4 hk9 hk16
        rw [hs10_reg k hk4, hs9_reg k hk2, hs8_reg k hk3, hs7_reg k hk16, hs6_reg k hk16,
          hs5_reg k hk2, hs4_reg k hk16, hs3_reg k hk16, hs2_reg k hk9, hs1_reg k hk9]
      have hs10_x9 : s10.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs10_reg 9#5 (by decide), hs9_reg 9#5 (by decide), hs8_reg 9#5 (by decide),
          hs7_reg 9#5 (by decide), hs6_reg 9#5 (by decide), hs5_reg 9#5 (by decide),
          hs4_reg 9#5 (by decide), hs3_reg 9#5 (by decide), hs2_x9]
      have hs10_x1 : s10.readReg64 (.gpr 1#5) = addr a.out := by
        rw [hs10_other 1#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx1]
      have hs10_x3 : s10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs10_reg 3#5 (by decide), hs9_reg 3#5 (by decide), hs8_x3]
      have hs10_x4 : s10.readReg64 (.gpr 4#5) = BitVec.ofNat 64 0 := hs10_x4_raw
      have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr (builderAddr m a 0) := by
        rw [hs10_reg 2#5 (by decide), hs9_x2]
      have hs10_saved : ∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        dsimp only [argReg]; exact hs10_other _ hne2 hne3 hne4 hne9 hne16
      have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        dsimp only [argReg]; exact hs10_other _ (by decide) (by decide) (by decide) (by decide) (by decide)
      have hs10_x30 : s10.readReg64 (.gpr 30#5) = ret e :=
        hs10_other _ (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨f, evs_lp, hwalk_lp, hlen_lp, hacc_lp, hcalls_lp, hstack_lp, hf_mem, hf_run, hf_pc, hf_sp,
          hf_saved, hf_x18, hf_x0⟩ :=
        loop_eval e m a himg hmk htb hfit_out hdataApart hlod hmem0 hfit_part hcan_part hcanW_out
          (buildersCount m a) 0 (by omega) s10 hs10_run hs10_pc hs10_mem hs10_sp
          hs10_x9 hs10_x1 hs10_x3 hs10_x4 hs10_x2 hs10_saved hs10_x18 hs10_x30
      have hev0 : e.mkEvent iLdrSlot e.state = ⟨e.state.pc, e.state.sp,
          [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hea0]
      have hev1 : e.mkEvent imLsr s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
      have hev2 : e.mkEvent imMovzPtr s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
      have hev3 : e.mkEvent imMovk s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
      have hev4 : e.mkEvent imLdrPtr s4 = ⟨s4.pc, e.state.sp,
          [⟨false, addr (a.state + buildersOffset .mainnet), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]
        rw [BitVec.shiftLeft_zero, hs4_sp, hea4]
      have hev5 : e.mkEvent imMovzCnt s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hev6 : e.mkEvent imMovk s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
      have hev7 : e.mkEvent imLdrCnt s7 = ⟨s7.pc, e.state.sp,
          [⟨false, addr (a.state + buildersCountOffset .mainnet), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]
        rw [BitVec.shiftLeft_zero, hs7_sp, hea7]
      have hev8 : e.mkEvent iAddBase s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
      have hev9 : e.mkEvent iMovZeroIdx s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs9_sp]
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f
          (e.mkEvent iLdrSlot e.state :: e.mkEvent imLsr s1 :: e.mkEvent imMovzPtr s2 ::
           e.mkEvent imMovk s3 :: e.mkEvent imLdrPtr s4 :: e.mkEvent imMovzCnt s5 ::
           e.mkEvent imMovk s6 :: e.mkEvent imLdrCnt s7 :: e.mkEvent iAddBase s8 ::
           e.mkEvent iMovZeroIdx s9 :: evs_lp) := by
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
      refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
      · simp [fullAccesses, hp, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hacc_lp]
      · simp [loopBase, hlen_lp]; omega
      · change calls e ([e.mkEvent iLdrSlot e.state, e.mkEvent imLsr s1, e.mkEvent imMovzPtr s2,
            e.mkEvent imMovk s3, e.mkEvent imLdrPtr s4, e.mkEvent imMovzCnt s5,
            e.mkEvent imMovk s6, e.mkEvent imLdrCnt s7, e.mkEvent iAddBase s8,
            e.mkEvent iMovZeroIdx s9] ++ evs_lp) = []
        rw [calls_append, hcalls_lp, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
      · change stackUse e ([e.mkEvent iLdrSlot e.state, e.mkEvent imLsr s1, e.mkEvent imMovzPtr s2,
            e.mkEvent imMovk s3, e.mkEvent imLdrPtr s4, e.mkEvent imMovzCnt s5,
            e.mkEvent imMovk s6, e.mkEvent imLdrCnt s7, e.mkEvent iAddBase s8,
            e.mkEvent iMovZeroIdx s9] ++ evs_lp) = 0
        rw [stackUse_append e _ evs_lp (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]))]
        exact hstack_lp
      · rwa [newBuilderIndex_eq_findRem]
    · -- Minimal prologue (6 instructions)
      -- 0: ldr x9, [x0, #0x30]
      have hea0 : e.state.readReg64 (.gpr 0#5) + 0x30#64 = addr (a.state + beaconStateSlotOffset) := by
        rw [hx0, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 beaconStateSlotOffset from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_slot; omega)
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrSlot := by
        rw [hpc0, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 0 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n0
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrSlot e.state := ⟨_, rfl⟩
      have hs1_st := step_ldr_off e.prog e.state 9#5 0#5 (by decide) 0x30#64 _ hea0 hcan_slot
      rw [← hs1] at hs1_st
      obtain ⟨hs1_pc_raw, hs1_mem, hs1_run_raw, hs1_sp_raw, _, hs1_x9_raw, hs1_reg⟩ := hs1_st
      have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
        rw [hs1_pc_raw, hpc0]; exact pc_step e.base 0
      have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
      have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw
      have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (stateSlot m a) := by
        rw [hs1_x9_raw]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 1: lsr x9, x9, #3
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some inLsr := by
        rw [hs1_mem, hs1_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 1 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n1
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst inLsr s1 := ⟨_, rfl⟩
      have hs2_st := step_ubfm_lsr e.prog s1 9#5 9#5 (by decide) 3
      rw [← hs2] at hs2_st
      obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x9_raw, hs2_reg⟩ := hs2_st
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
        rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
      have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
      have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs2_x9_raw, hs1_x9]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hslot_lt, Nat.mod_eq_of_lt hepoch_lt, currentEpoch_eq_shift, hp]
        rfl
      -- 2: ldr x2, [x0, #0x2978]
      have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
      have hea2 : s2.readReg64 (.gpr 0#5) + 0x2978#64 = addr (a.state + buildersOffset .minimal) := by
        rw [hs2_x0, show (0x2978#64 : BitVec 64) = BitVec.ofNat 64 (buildersOffset .minimal) from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega)
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some inLdrPtr := by
        rw [hs2_mem, hs2_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 2 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n2
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst inLdrPtr s2 := ⟨_, rfl⟩
      have hs3_st := step_ldr_off e.prog s2 2#5 0#5 (by decide) 0x2978#64 _ hea2 (by rw [hs2_mem, ← hp]; exact hcan_ptr)
      rw [← hs3] at hs3_st
      obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x2_raw, hs3_reg⟩ := hs3_st
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
      have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
      have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
        rw [hs3_x2_raw, hs2_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 3: ldr x3, [x0, #0x2980]
      have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by rw [hs3_reg 0#5 (by decide), hs2_x0]
      have hea3 : s3.readReg64 (.gpr 0#5) + 0x2980#64 = addr (a.state + buildersCountOffset .minimal) := by
        rw [hs3_x0, show (0x2980#64 : BitVec 64) = BitVec.ofNat 64 (buildersCountOffset .minimal) from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega)
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some inLdrCnt := by
        rw [hs3_mem, hs3_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 3 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n3
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst inLdrCnt s3 := ⟨_, rfl⟩
      have hs4_st := step_ldr_off e.prog s3 3#5 0#5 (by decide) 0x2980#64 _ hea3 (by rw [hs3_mem, ← hp]; exact hcan_cnt)
      rw [← hs4] at hs4_st
      obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x3_raw, hs4_reg⟩ := hs4_st
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
        rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
      have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
      have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs4_x3_raw, hs3_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
      -- 4: add x2, x0, x2
      have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by rw [hs4_reg 0#5 (by decide), hs3_x0]
      have hs4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
        rw [hs4_reg 2#5 (by decide), hs3_x2]
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iAddBase := by
        rw [hs4_mem, hs4_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 4 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAddBase s4 := ⟨_, rfl⟩
      have hs5_st := step_add_shift e.prog s4 2#5 0#5 2#5 (by decide)
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x2_raw, hs5_reg⟩ := hs5_st
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base 4
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr (builderAddr m a 0) := by
        rw [hs5_x2_raw, hs4_x0, hs4_x2, hba0, ← BitVec.ofNat_add]
      -- 5: mov x4, #0
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some iMovZeroIdx := by
        rw [hs5_mem, hs5_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 5 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iMovZeroIdx s5 := ⟨_, rfl⟩
      have hs6_st := step_movz e.prog s5 4#5 (by decide) 0#16
      rw [← hs6] at hs6_st
      obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x4_raw, hs6_reg⟩ := hs6_st
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs6_pc_raw, hs5_pc, hp]; exact pc_step e.base 5
      have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
      have hs6_other : ∀ k : BitVec 5, k ≠ 2#5 → k ≠ 3#5 → k ≠ 4#5 → k ≠ 9#5 →
          s6.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
        intro k hk2 hk3 hk4 hk9
        rw [hs6_reg k hk4, hs5_reg k hk2, hs4_reg k hk3, hs3_reg k hk2, hs2_reg k hk9, hs1_reg k hk9]
      have hs6_x9 : s6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [hs6_reg 9#5 (by decide), hs5_reg 9#5 (by decide), hs4_reg 9#5 (by decide),
          hs3_reg 9#5 (by decide), hs2_x9]
      have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.out := by
        rw [hs6_other 1#5 (by decide) (by decide) (by decide) (by decide), hx1]
      have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs6_reg 3#5 (by decide), hs5_reg 3#5 (by decide), hs4_x3]
      have hs6_x4 : s6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 0 := hs6_x4_raw
      have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr (builderAddr m a 0) := by
        rw [hs6_reg 2#5 (by decide), hs5_x2]
      have hs6_saved : ∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        dsimp only [argReg]; exact hs6_other _ hne2 hne3 hne4 hne9
      have hs6_x18 : s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        dsimp only [argReg]; exact hs6_other _ (by decide) (by decide) (by decide) (by decide)
      have hs6_x30 : s6.readReg64 (.gpr 30#5) = ret e :=
        hs6_other _ (by decide) (by decide) (by decide) (by decide)
      obtain ⟨f, evs_lp, hwalk_lp, hlen_lp, hacc_lp, hcalls_lp, hstack_lp, hf_mem, hf_run, hf_pc, hf_sp,
          hf_saved, hf_x18, hf_x0⟩ :=
        loop_eval e m a himg hmk htb hfit_out hdataApart hlod hmem0 hfit_part hcan_part hcanW_out
          (buildersCount m a) 0 (by omega) s6 hs6_run hs6_pc hs6_mem hs6_sp
          hs6_x9 hs6_x1 hs6_x3 hs6_x4 hs6_x2 hs6_saved hs6_x18 hs6_x30
      have hev0 : e.mkEvent iLdrSlot e.state = ⟨e.state.pc, e.state.sp,
          [⟨false, addr (a.state + beaconStateSlotOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hea0]
      have hev1 : e.mkEvent inLsr s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
      have hev2 : e.mkEvent inLdrPtr s2 = ⟨s2.pc, e.state.sp,
          [⟨false, addr (a.state + buildersOffset .minimal), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs2_sp, hea2]
      have hev3 : e.mkEvent inLdrCnt s3 = ⟨s3.pc, e.state.sp,
          [⟨false, addr (a.state + buildersCountOffset .minimal), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs3_sp, hea3]
      have hev4 : e.mkEvent iAddBase s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      have hev5 : e.mkEvent iMovZeroIdx s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f
          (e.mkEvent iLdrSlot e.state :: e.mkEvent inLsr s1 :: e.mkEvent inLdrPtr s2 ::
           e.mkEvent inLdrCnt s3 :: e.mkEvent iAddBase s4 :: e.mkEvent iMovZeroIdx s5 :: evs_lp) := by
        apply dwalk_step_nc hrun0 hf0 rfl rfl; rw [← hs1]
        apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
        apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
        apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
        apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
        apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
        exact hwalk_lp
      refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
      · simp [fullAccesses, hp, hev0, hev1, hev2, hev3, hev4, hev5, hacc_lp]
      · simp [loopBase, hlen_lp]; omega
      · change calls e ([e.mkEvent iLdrSlot e.state, e.mkEvent inLsr s1, e.mkEvent inLdrPtr s2,
            e.mkEvent inLdrCnt s3, e.mkEvent iAddBase s4, e.mkEvent iMovZeroIdx s5] ++ evs_lp) = []
        rw [calls_append, hcalls_lp, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4, hev5]
      · change stackUse e ([e.mkEvent iLdrSlot e.state, e.mkEvent inLsr s1, e.mkEvent inLdrPtr s2,
            e.mkEvent inLdrCnt s3, e.mkEvent iAddBase s4, e.mkEvent iMovZeroIdx s5] ++ evs_lp) = 0
        rw [stackUse_append e _ evs_lp (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5]))]
        exact hstack_lp
      · rwa [newBuilderIndex_eq_findRem]
  obtain ⟨f, evs, hwalk, hacc_full, hlen_full, hcalls, hstack, hf_mem, _hf_run, hf_pc, hf_sp,
      hf_saved, hf_x18, hf_x0⟩ := hpro
  have hst : (project e f evs).status = Status.OK := by
    simp [project, Status.OK, hf_x0]
  have hguar_result : spec.result m a (project e f evs).status (project e f evs).after := by
    refine ⟨hst, newBuilderIndex_lt m a, ?_⟩
    change u64At (fun p => f.mem.read8 p) a.out = newBuilderIndex m a
    have hmem_eq : (fun p => f.mem.read8 p) =
        (fun p => (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a))).read8 p) :=
      funext (fun p => by rw [hf_mem])
    rw [hmem_eq]
    change u64At (fun p => (e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (newBuilderIndex m a))).read8 p) a.out =
      newBuilderIndex m a
    rw [readLE_write64 e.state.mem a.out _ hfit_out, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (newBuilderIndex_lt m a)]
  have hguar_writes : ∀ p ∈ (project e f evs).writes, spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    dsimp only [project, dataBytes] at hp
    rw [hacc_full] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, hacc_in, hp_acc⟩, _⟩
    rcases hacc_in with ⟨hacc_full_in, hacc_w⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
    rcases hacc_full_in with (((h | h | h) | hlp) | h)
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · rw [h] at hacc_w; simp at hacc_w
    · have hw := loopAccesses_writes_empty m a (buildersCount m a) 0 acc hlp
      rw [hw] at hacc_w; simp at hacc_w
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      exact Or.inl (within_of_add hfit_out hj)
  have hguar_reads : ∀ p ∈ (project e f evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    dsimp only [project, dataBytes] at hp
    rw [hacc_full] at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, hacc_in, hp_acc⟩, _⟩
    rcases hacc_in with ⟨hacc_full_in, hacc_r⟩
    simp only [fullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_full_in
    rcases hacc_full_in with (((h | h | h) | hlp) | h)
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hfit_slot; omega)]
      exact Or.inl (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (slot_offset_fits a.preset) j hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hfit_ptr; omega)]
      exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
    · rw [h] at hp_acc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hfit_cnt; omega)]
      exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
    · exact Or.inl (Or.inr (loopAccesses_reads_subset m a (buildersCount m a) 0 acc (by omega) hfit_part hlp p hp_acc))
    · rw [h] at hacc_r; simp at hacc_r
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
      effects := by simp [project, spec, GetIndexForNewBuilder.spec]
      stack := by simp [project, hstack, spec, GetIndexForNewBuilder.spec]
      steps := by
        simp only [project, hlen_full, stepBound]
        have hlp := loopSteps_le m a (buildersCount m a) 0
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
  obtain ⟨_, hfit_st, _, _, hfit_part, _, _, _, _⟩ := hent1
  have hslot_eq : stateSlot m₁ a = stateSlot m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st beaconStateSlotOffset (slot_offset_fits a.preset) j hj)) id
  have hepoch_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    unfold currentEpoch; rw [hslot_eq]
  have hpart_eq : buildersPartOffset m₁ a = buildersPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj)) id
  have hcnt_eq : buildersCount m₁ a = buildersCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj)) id
  have hba_eq : ∀ i, builderAddr m₁ a i = builderAddr m₂ a i := by
    intro i; unfold builderAddr; rw [hpart_eq]
  have hwe_eq : ∀ i < buildersCount m₁ a, builderWithdrawableEpoch m₁ a i = builderWithdrawableEpoch m₂ a i := by
    intro i hi
    unfold builderWithdrawableEpoch; rw [hba_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (by
      have hw := within_builder_field m₁ a hfit_part hi builderWithdrawableEpochOffset (by decide) j hj
      rwa [hba_eq i] at hw)) id
  have hbal_eq : ∀ i < buildersCount m₁ a, builderBalance m₁ a i = builderBalance m₂ a i := by
    intro i hi
    unfold builderBalance; rw [hba_eq i]
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (by
      have hw := within_builder_field m₁ a hfit_part hi builderBalanceOffset (by decide) j hj
      rwa [hba_eq i] at hw)) id
  have hloop_eq : ∀ rem idx, idx + rem = buildersCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem ∧
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopAccesses, loopSteps]
    | succ rem ih =>
      intro idx hsum
      have hi : idx < buildersCount m₁ a := by omega
      have ⟨ihA, ihS⟩ := ih (idx + 1) (by omega)
      dsimp only [loopAccesses, loopSteps]
      rw [hwe_eq idx hi, hbal_eq idx hi, hepoch_eq, hba_eq idx, ihA, ihS]
      exact ⟨rfl, rfl⟩
  obtain ⟨hlA, hlS⟩ := hloop_eq (buildersCount m₁ a) 0 (by omega)
  have hfull_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    rw [← hcnt_eq, hlA]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hfull_eq]
  have hreads : (project e₁ f₁' evs1).reads = (project e₂ f₂' evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (project e₁ f₁' evs1).writes = (project e₂ f₂' evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (project e₁ f₁' evs1).calls = (project e₂ f₂' evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁' evs1).steps = (project e₂ f₂' evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, ← hcnt_eq, hlS]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem : Arm64.Memory :=
  nvBaseMem.write64 (addr (0x100000 + buildersOffset .minimal)) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    ((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.out)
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
      textBytes := 76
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
    have hlen : nvProg.code.length = 76 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi76 : i < 76 := by rw [hlen] at hi; exact hi
    have haddr : (nvProg.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x102988) ∨
        (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200008)) := by
      rw [haddr]; omega
    have hcell : nvBaseMem.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvBaseMem]; rw [ite_eq_right hnotData]
    change nvBaseMem.read8 _ = nvProg.code[i] ∧ nvBaseMem.perm _ = some Perm.rx ∧ nvBaseMem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  have hLoaded : nvProg.CodeLoaded nvMem := by
    apply @codeLoaded_write64_outside nvProg base nvBaseMem 76 hBaseLoad rfl
      (by simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide))
      (0x100000 + buildersOffset .minimal) (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) (by unfold Fits; decide)
    intro p hp hw
    change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 76 at hw
    unfold Within at hp
    change 0x100000 + 0x2978 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x2978 + 8 at hp
    omega
  have hpart_val : buildersPartOffset (fun p => nvMem.read8 p) a = beaconStateMinBytes .minimal := by
    change u64At (fun p => (nvBaseMem.write64 (addr (0x100000 + buildersOffset .minimal))
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal))).read8 p) (0x100000 + buildersOffset .minimal) =
      beaconStateMinBytes .minimal
    rw [readLE_write64 nvBaseMem (0x100000 + buildersOffset .minimal) _ (by unfold Fits; decide),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : beaconStateMinBytes .minimal < 2 ^ 64)]
  have hcnt_val : buildersCount (fun p => nvMem.read8 p) a = 0 := by
    have h0 : 0x100000 + buildersOffset .minimal + 8 ≤ 0x100000 + buildersCountOffset .minimal := by decide
    have h1 : 0x100000 ≤ 0x100000 + buildersCountOffset .minimal := by decide
    have h2 : 0x100000 + buildersCountOffset .minimal + 8 ≤ 0x102988 := by decide
    have hdisj : ∀ j < 8, ¬Within (0x100000 + buildersOffset .minimal) 8
        (addr (0x100000 + buildersCountOffset .minimal + j)) := by
      intro j hj hw
      dsimp only [Within, addr] at hw
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
      omega
    have heq : u64At (fun p => nvMem.read8 p) (0x100000 + buildersCountOffset .minimal) =
        u64At (fun p => nvBaseMem.read8 p) (0x100000 + buildersCountOffset .minimal) := by
      apply u64At_eq_of_agree
      intro j hj
      exact read8_write64_outside nvBaseMem (0x100000 + buildersOffset .minimal) (by unfold Fits; decide) _ _ (hdisj j hj)
    have hbase0 : u64At (fun p => nvBaseMem.read8 p) (0x100000 + buildersCountOffset .minimal) = 0 := by
      have hb : ∀ j < 8, nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + j)) = 0#8 := by
        intro j hj
        have hmem : 0x100000 ≤ (addr (0x100000 + buildersCountOffset .minimal + j)).toNat ∧
            (addr (0x100000 + buildersCountOffset .minimal + j)).toNat < 0x102988 := by
          dsimp only [addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        have hcell : nvBaseMem.cells (addr (0x100000 + buildersCountOffset .minimal + j)) = some (some Perm.rw, 0#8) := by
          dsimp only [nvBaseMem]; rw [ite_eq_left (Or.inl hmem)]
        simp [Arm64.Memory.read8, hcell]
      change readLE (fun p => nvBaseMem.read8 p) (0x100000 + buildersCountOffset .minimal) 8 = 0
      simp only [readLE, byteAt]
      have hb0 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal)) = 0#8 := by
        simpa using hb 0 (by omega)
      have hb1 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1)) = 0#8 := hb 1 (by omega)
      have hb2 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1)) = 0#8 := hb 2 (by omega)
      have hb3 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1)) = 0#8 := hb 3 (by omega)
      have hb4 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1 + 1)) = 0#8 := hb 4 (by omega)
      have hb5 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 5 (by omega)
      have hb6 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 6 (by omega)
      have hb7 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 7 (by omega)
      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
      decide
    change u64At (fun p => nvMem.read8 p) (0x100000 + buildersCountOffset .minimal) = 0
    rw [heq, hbase0]
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ?_, ⟨_, hv, rfl, himg⟩⟩
  · refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide, Or.inr (by decide), ?_⟩
    · rw [hpart_val]; decide
    · rw [hpart_val]; exact Nat.le_refl _
    · rw [hpart_val, hcnt_val]; unfold Fits; dsimp only [a]; decide
    · rw [hpart_val, hcnt_val]; right; dsimp only [a]; decide
  · refine ⟨⟨_, hv, himg⟩, ?_⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 76 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, GetIndexForNewBuilder.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, GetIndexForNewBuilder.argsList, a] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x40004c at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by
            left
            rcases hp with h1 | h2
            · change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x2988 at h1; omega
            · unfold Within at h2; rw [hpart_val, hcnt_val] at h2; omega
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

end Lantern.Proofs.ARM64.lantern_get_index_for_new_builder

namespace Lantern.ARM64.lantern_get_index_for_new_builder

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetIndexForNewBuilder.Args :=
  Lantern.Proofs.ARM64.lantern_get_index_for_new_builder.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetIndexForNewBuilder.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_index_for_new_builder.stepBound

theorem equal : Lantern.Reference.GetIndexForNewBuilder.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_index_for_new_builder.equal

theorem publicTrace : Lantern.Reference.GetIndexForNewBuilder.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_index_for_new_builder.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetIndexForNewBuilder.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_index_for_new_builder.nonVacuity

end Lantern.ARM64.lantern_get_index_for_new_builder
