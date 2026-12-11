import LanternReference.IsValidGenesisState
import LanternModels.ARM64.lantern_is_valid_genesis_stateImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_is_valid_genesis_state` (`phase0` × `mainnet`/`minimal`, 0-call leaf).
-/
namespace Lantern.Proofs.ARM64.lantern_is_valid_genesis_state

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_valid_genesis_state
open Lantern.Reference
open Lantern.Reference.IsValidGenesisState
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsValidGenesisState.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.IsValidGenesisState.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  20 + 9 * validatorsCount m a

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .phase0, 0⟩ => words0
  | ⟨none, .minimal, some .phase0, 1⟩ => words1
  | _ => words0

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 28 | .minimal => 24 := by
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

-- Shared prologue (indices 0..4)
@[reducible] private def iLdrGt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 8#64)
@[reducible] private def iLdrMgt   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0x3a0#64)
@[reducible] private def iMov0Fail : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 5#5) 0#16 0
@[reducible] private def iCmpGt    : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 4#5) .LSL 0
@[reducible] private def imBccTail : Arm64.Instr := .bCond .CC 0x54#64
@[reducible] private def inBccTail : Arm64.Instr := .bCond .CC 0x44#64

-- Mainnet setup (indices 5..12)
@[reducible] private def imMovzOff : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x128#16 0
@[reducible] private def imMovk8   : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
@[reducible] private def imLdrPtr  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
@[reducible] private def imLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 7#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal setup (indices 5..6)
@[reducible] private def inLdrPtr  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 0#5) 0x1128#64)
@[reducible] private def inLdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 7#5) (.Offset (.gpr 0#5) 0x1130#64)

-- Shared validator setup tail (mainnet 11..12, minimal 7..8)
@[reducible] private def iAddBase  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 0#5) (.gpr 6#5) .LSL 0
@[reducible] private def iMov0Acc  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 8#5) 0#16 0

-- Shared loop + epilogue + tail (from `loopBase p`: 13 for mainnet, 9 for minimal)
@[reducible] private def iCbzExit  : Arm64.Instr := .cbz .W64 false (.gpr 7#5) 0x24#64
@[reducible] private def iLdrAct   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 6#5) 0x68#64)
@[reducible] private def iLdrEx    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 6#5) 0x70#64)
@[reducible] private def iAddPtr   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 6#5) (.gpr 6#5) 0x80#12 false
@[reducible] private def iSubRem   : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 7#5) (.gpr 7#5) 1#12 false
@[reducible] private def iCbnzAct  : Arm64.Instr := .cbz .W64 true (.gpr 9#5) 0xffffffffffffffec#64
@[reducible] private def iCbzEx    : Arm64.Instr := .cbz .W64 false (.gpr 10#5) 0xffffffffffffffe8#64
@[reducible] private def iAddAcc   : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false
@[reducible] private def iLoopB    : Arm64.Instr := .b 0xffffffffffffffe0#64
@[reducible] private def iLdrMcnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0x3a8#64)
@[reducible] private def iCmpCnt   : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 4#5) .LSL 0
@[reducible] private def iCsincRes : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 5#5) .xzr .xzr .CC
@[reducible] private def iStrOut   : Arm64.Instr := .str .X64 (.gpr 5#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def iRetMov0  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet      : Arm64.Instr := .ret (.gpr 30#5)

private def loopBase : Preset → Nat
  | .mainnet => 13
  | .minimal => 9

-- Mainnet decodes
private theorem dec_m0  : Arm64.decode words0[0]  = some iLdrGt    := by decide
private theorem dec_m1  : Arm64.decode words0[1]  = some iLdrMgt   := by decide
private theorem dec_m2  : Arm64.decode words0[2]  = some iMov0Fail := by decide
private theorem dec_m3  : Arm64.decode words0[3]  = some iCmpGt    := by decide
private theorem dec_m4  : Arm64.decode words0[4]  = some imBccTail := by decide
private theorem dec_m5  : Arm64.decode words0[5]  = some imMovzOff := by decide
private theorem dec_m6  : Arm64.decode words0[6]  = some imMovk8   := by decide
private theorem dec_m7  : Arm64.decode words0[7]  = some imLdrPtr  := by decide
private theorem dec_m8  : Arm64.decode words0[8]  = some imMovzCnt := by decide
private theorem dec_m9  : Arm64.decode words0[9]  = some imMovk8   := by decide
private theorem dec_m10 : Arm64.decode words0[10] = some imLdrCnt  := by decide
private theorem dec_m11 : Arm64.decode words0[11] = some iAddBase  := by decide
private theorem dec_m12 : Arm64.decode words0[12] = some iMov0Acc  := by decide

-- Minimal decodes
private theorem dec_n0  : Arm64.decode words1[0]  = some iLdrGt    := by decide
private theorem dec_n1  : Arm64.decode words1[1]  = some iLdrMgt   := by decide
private theorem dec_n2  : Arm64.decode words1[2]  = some iMov0Fail := by decide
private theorem dec_n3  : Arm64.decode words1[3]  = some iCmpGt    := by decide
private theorem dec_n4  : Arm64.decode words1[4]  = some inBccTail := by decide
private theorem dec_n5  : Arm64.decode words1[5]  = some inLdrPtr  := by decide
private theorem dec_n6  : Arm64.decode words1[6]  = some inLdrCnt  := by decide
private theorem dec_n7  : Arm64.decode words1[7]  = some iAddBase  := by decide
private theorem dec_n8  : Arm64.decode words1[8]  = some iMov0Acc  := by decide

-- Loop + epilogue + tail decodes
private theorem dec_lp0 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p]'(by cases p <;> simp [loopBase, presetWords_size])) = some iCbzExit := by
  cases p <;> decide
private theorem dec_lp1 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 1]'(by cases p <;> simp [loopBase, presetWords_size])) = some iLdrAct := by
  cases p <;> decide
private theorem dec_lp2 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 2]'(by cases p <;> simp [loopBase, presetWords_size])) = some iLdrEx := by
  cases p <;> decide
private theorem dec_lp3 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 3]'(by cases p <;> simp [loopBase, presetWords_size])) = some iAddPtr := by
  cases p <;> decide
private theorem dec_lp4 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 4]'(by cases p <;> simp [loopBase, presetWords_size])) = some iSubRem := by
  cases p <;> decide
private theorem dec_lp5 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 5]'(by cases p <;> simp [loopBase, presetWords_size])) = some iCbnzAct := by
  cases p <;> decide
private theorem dec_lp6 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 6]'(by cases p <;> simp [loopBase, presetWords_size])) = some iCbzEx := by
  cases p <;> decide
private theorem dec_lp7 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 7]'(by cases p <;> simp [loopBase, presetWords_size])) = some iAddAcc := by
  cases p <;> decide
private theorem dec_lp8 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 8]'(by cases p <;> simp [loopBase, presetWords_size])) = some iLoopB := by
  cases p <;> decide
private theorem dec_lp9 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 9]'(by cases p <;> simp [loopBase, presetWords_size])) = some iLdrMcnt := by
  cases p <;> decide
private theorem dec_lp10 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 10]'(by cases p <;> simp [loopBase, presetWords_size])) = some iCmpCnt := by
  cases p <;> decide
private theorem dec_lp11 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 11]'(by cases p <;> simp [loopBase, presetWords_size])) = some iCsincRes := by
  cases p <;> decide
private theorem dec_lp12 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 12]'(by cases p <;> simp [loopBase, presetWords_size])) = some iStrOut := by
  cases p <;> decide
private theorem dec_lp13 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 13]'(by cases p <;> simp [loopBase, presetWords_size])) = some iRetMov0 := by
  cases p <;> decide
private theorem dec_lp14 (p : Preset) :
    Arm64.decode ((presetWords p)[loopBase p + 14]'(by cases p <;> simp [loopBase, presetWords_size])) = some iRet := by
  cases p <;> decide

/-! ### Arithmetic, Memory, and Trace Helpers -/

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h : 4 * k + 4 = 4 * (k + 1) := by omega
  rw [h]

private theorem codeLoaded_write64_outside {prog : Arm64.Program} {mem : Arm64.Memory}
    (hlod : prog.CodeLoaded mem) (hprog_base : prog.base = base) (hprog_len : prog.code.length = len)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hApart : ∀ p, Within a 8 p → ¬Within base.toNat len p) :
    prog.CodeLoaded (mem.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hlod ⊢
  obtain ⟨hal, hfit_c, hbytes⟩ := hlod
  refine ⟨hal, hfit_c, fun i hi => ?_⟩
  have hlen_lt : base.toNat + len ≤ 2 ^ 64 := hprog_base ▸ hprog_len ▸ hfit_c
  have hnot : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hApart _ hw
    rw [hprog_base]
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + i < 2 ^ 64)]
    rw [hprog_len] at hi
    exact ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨by rw [read8_write64_outside mem a hfit v _ hnot, hr],
    by rw [perm_write64, hp],
    isLazyFree_write64_false _ _ _ _ hl⟩

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (p : Nat)
    (h : ∀ j < 8, m₁ (addr (p + j)) = m₂ (addr (p + j))) :
    u64At m₁ p = u64At m₂ p := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  simp only [u64At, readLE, byteAt]
  rw [show p + 1 + 1 = p + 2 from rfl,
    show p + 2 + 1 = p + 3 from rfl,
    show p + 3 + 1 = p + 4 from rfl,
    show p + 4 + 1 = p + 5 from rfl,
    show p + 5 + 1 = p + 6 from rfl,
    show p + 6 + 1 = p + 7 from rfl]
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (a : Nat)
    (_hfit : Fits a 8) (hmem : ∀ p, mem.read8 p = m p) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hmem a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a)]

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

private theorem genesis_time_fits (p : Preset) :
    genesisTimeOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem min_genesis_time_fits :
    configMinGenesisTimeOffset + 8 ≤ configSize := by decide

private theorem min_genesis_active_cnt_fits :
    configMinGenesisActiveValidatorCountOffset + 8 ≤ configSize := by decide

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
    {vidx : Nat} (hvidx : vidx < validatorsCount m a)
    (off : Nat) (hoff : off + 8 ≤ validatorMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a vidx + off + j)) := by
  unfold Fits at hfit
  have hmul : validatorMemBytes * vidx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
    calc validatorMemBytes * vidx + validatorMemBytes
        = validatorMemBytes * vidx + validatorMemBytes * 1 := by rw [Nat.mul_one]
      _ = validatorMemBytes * (vidx + 1) := by rw [← Nat.mul_add]
      _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hvidx
  have h128 : validatorMemBytes = 128 := rfl
  have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
  rw [h128] at hfit hmul
  have hlt : validatorAddr m a vidx + off + j < 2 ^ 64 := by
    unfold validatorAddr validatorAddrAt
    rw [← hvpo, h128]
    omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold validatorAddr validatorAddrAt
  rw [← hvpo, h128]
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

private theorem step_add_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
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

private theorem step_b_cc (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CC off) s
    s'.pc = (if !s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : (!s.pstate.c) = true
  · have heq : prog.evalInst (.bCond .CC off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, ite_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.bCond .CC off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_csinc_cc_xzr (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSINC (.gpr rd) .xzr .xzr .CC) s
    let res := if s.pstate.c then 1#64 else 0#64
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = res ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.condSelect .W64 .CSINC (.gpr rd) .xzr .xzr .CC) s =
      (s.writeReg64 (.gpr rd) (if s.pstate.c then 1#64 else 0#64)).advancePC := by
    by_cases hc : s.pstate.c = true
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect, ConditionHolds,
        hc, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.readReg, Arm64.State.writeReg]
      rfl
    · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect, ConditionHolds,
        hcf, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Arm64.State.readReg, Arm64.State.writeReg]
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
    rw [heq]; simp only [hz, ite_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, ite_false]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_cbnz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 true (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + 4#64 else s.pc + off) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr rt) == 0#64) = true
  · have heq : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, ite_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hne : s.readReg64 (.gpr rt) ≠ 0#64 := fun h => hz (beq_iff_eq.mpr h)
    have heq : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hne]
    rw [heq]; simp only [hz, Bool.false_eq_true, ite_false]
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
  if genesisTime m a < minGenesisTime m a then
    [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
     ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩,
     ⟨true, addr a.out, 8⟩]
  else
    [⟨false, addr (a.state + genesisTimeOffset), 8⟩,
     ⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩,
     ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩,
     ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩] ++
    loopAccesses m a 0 (validatorsCount m a) ++
    [⟨false, addr (a.config + configMinGenesisActiveValidatorCountOffset), 8⟩,
     ⟨true, addr a.out, 8⟩]

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat
  | _, 0 => 7
  | idx, rem + 1 =>
    (if validatorActivationEpoch m a idx = 0 then
       if validatorExitEpoch m a idx = 0 then 7 else 9
     else 6) + loopSteps m a (idx + 1) rem

private def fullSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if genesisTime m a < minGenesisTime m a then 8
  else (loopBase a.preset) + loopSteps m a 0 (validatorsCount m a)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, loopSteps m a idx rem ≤ 7 + 9 * rem
  | 0, _ => by simp [loopSteps]
  | rem + 1, idx => by
    have ih := loopSteps_le m a rem (idx + 1)
    unfold loopSteps
    by_cases h1 : validatorActivationEpoch m a idx = 0
    · by_cases h2 : validatorExitEpoch m a idx = 0 <;> simp [h1, h2] <;> omega
    · simp [h1]; omega

private theorem fullSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    fullSteps m a ≤ stepBound m a := by
  unfold fullSteps stepBound
  by_cases hlt : genesisTime m a < minGenesisTime m a
  · simp [hlt]; omega
  · simp [hlt]
    have hle := loopSteps_le m a (validatorsCount m a) 0
    cases a.preset <;> simp [loopBase] at * <;> omega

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
      exact Or.inr (Or.inl (within_validator_field m a hfit_part hidx validatorActivationEpochOffset
        (by unfold validatorActivationEpochOffset validatorMemBytes; omega) j hj))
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
      exact Or.inr (Or.inl (within_validator_field m a hfit_part hidx validatorExitEpochOffset
        (by unfold validatorExitEpochOffset validatorMemBytes; omega) j hj))
    · exact ih (idx + 1) acc (by omega) hfit_part hrest p hp

/-! ### Tail, Loop & Top-Level Function Evaluation -/

private theorem tail_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hfit_out : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (s : Arm64.State) (resBool : Bool)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 12)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx5 : s.readReg64 (.gpr 5#5) = if resBool then 1#64 else 0#64)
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
      f.mem = e.state.mem.write64 (addr a.out) (if resBool then 1#64 else 0#64) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  have hlen_code : e.prog.code.length = 4 * (presetWords a.preset).size := by
    rw [himg]; simpa [Array.length_toList] using ofWords_code_length e.base (presetWords a.preset).toList
  -- +12: str x5, [x2]
  have hf12 : e.prog.fetchMem s.mem s.pc = some iStrOut := by
    rw [hpc, fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset + 12)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp12 a.preset
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iStrOut s := ⟨_, rfl⟩
  have hs1_st := step_str_off e.prog s 5#5 2#5 0#64 (addr a.out)
    (if resBool then 1#64 else 0#64) (by rw [hx2, BitVec.add_zero]) hx5 (hmem ▸ hcanW_out)
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 13)) := by
    rw [hs1_pc_raw, hpc]; exact pc_step e.base (loopBase a.preset + 12)
  have hs1_mem : s1.mem = e.state.mem.write64 (addr a.out) (if resBool then 1#64 else 0#64) :=
    hs1_mem_raw.trans (congrArg (fun mem => mem.write64 (addr a.out) (if resBool then 1#64 else 0#64)) hmem)
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
  have hcl1 : e.prog.CodeLoaded s1.mem := by
    rw [hs1_mem]
    refine codeLoaded_write64_outside hlod (by rw [himg]) hlen_code a.out _ hfit_out ?_
    intro p hp hw
    apply hdataApart p hp
    change Within e.base.toNat e.textBytes p
    rw [htb]
    simpa [Arm64.Program.ofWords, himg] using hw
  -- +13: mov x0, #0
  have hf13 : e.prog.fetchMem s1.mem s1.pc = some iRetMov0 := by
    rw [hs1_pc, fetch_at e a.preset s1.mem himg hcl1 (loopBase a.preset + 13)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp13 a.preset
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iRetMov0 s1 := ⟨_, rfl⟩
  have hs2_st := step_movz e.prog s1 0#5 (by decide) 0#16
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x0_raw, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 14)) := by
    rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base (loopBase a.preset + 13)
  have hs2_mem : s2.mem = s1.mem := hs2_mem_raw
  have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
  have hcl2 : e.prog.CodeLoaded s2.mem := hs2_mem ▸ hcl1
  -- +14: ret
  have hf14 : e.prog.fetchMem s2.mem s2.pc = some iRet := by
    rw [hs2_pc, fetch_at e a.preset s2.mem himg hcl2 (loopBase a.preset + 14)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp14 a.preset
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet s2 := ⟨_, rfl⟩
  have hf_st := step_ret e.prog s2
  rw [← hf] at hf_st
  obtain ⟨hf_pc_raw, hf_mem_raw, hf_run_raw, hf_sp_raw, hf_reg⟩ := hf_st
  have hf_run : f.status = .Running := hf_run_raw.trans hs2_run
  have hf_mem : f.mem = e.state.mem.write64 (addr a.out) (if resBool then 1#64 else 0#64) :=
    hf_mem_raw.trans (hs2_mem.trans hs1_mem)
  have hf_sp : f.sp = e.state.sp := hf_sp_raw.trans hs2_sp
  have hreg_kept : ∀ r : BitVec 5, r ≠ 0#5 → f.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr0
    rw [hf_reg r, hs2_reg r hr0, hs1_reg r]
  have hf_pc : f.pc = ret e := by
    rw [hf_pc_raw, ← hf_reg 30#5]
    exact (hreg_kept 30#5 (by decide)).trans hx30
  have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : (BitVec.ofNat 5 k) ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    simpa [argReg] using (hreg_kept _ hne0).trans (hsaved k hk1 hk2)
  have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    simpa [argReg] using (hreg_kept 18#5 (by decide)).trans hx18
  have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by
    simpa [argReg] using (hf_reg 0#5).trans hs2_x0_raw
  have hev1 : e.mkEvent iStrOut s = ⟨s.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hsp, hx2, BitVec.add_zero]
  have hev2 : e.mkEvent iRetMov0 s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
  have hev3 : e.mkEvent iRet s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
  have hwalk : DWalk e.prog e.mkEvent 0 s f
      [e.mkEvent iStrOut s, e.mkEvent iRetMov0 s1, e.mkEvent iRet s2] := by
    apply dwalk_step_nc hrun hf12 rfl rfl; rw [← hs1]
    apply dwalk_step_nc hs1_run hf13 rfl rfl; rw [← hs2]
    rw [hf]; exact DWalk.last hs2_run hf14 rfl (by rw [← hf]; exact hf_run)
  refine ⟨f, _, hwalk, rfl, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
  · simp [hev1, hev2, hev3]
  · simp [calls, hev1, hev2, hev3]
  · exact stackUse_eq_zero_of_sp e _ (by simp [hev1, hev2, hev3])

private theorem loop_eval_zero (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hfit_cfg : Fits a.config configSize)
    (hfit_out : Fits a.out 8)
    (hcanR_mcnt : e.state.mem.canRead (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (idx acc : Nat) (s : Arm64.State)
    (hbound : acc + 0 < 2 ^ 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.config)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx7 : s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 0)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.flatMap Event.accesses = loopAccesses m a idx 0 ++
        [⟨false, addr (a.config + configMinGenesisActiveValidatorCountOffset), 8⟩,
         ⟨true, addr a.out, 8⟩] ∧
      evs.length = loopSteps m a idx 0 ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out)
        (if decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a idx 0 acc) then 1#64 else 0#64) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  -- +0: cbz x7, +0x24 -> loopBase + 9
  have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzExit := by
    rw [hpc, fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp0 a.preset
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzExit s := ⟨_, rfl⟩
  have hs1_st := step_cbz e.prog s 7#5 0x24#64
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, hs1_ps_raw, hs1_reg⟩ := hs1_st
  have hz7 : (s.readReg64 (.gpr 7#5) == 0#64) = true := by rw [hx7]; decide
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 9)) := by
    rw [hs1_pc_raw, hz7]; simp only [ite_true, hpc]
    rw [show (0x24#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (e.base + BitVec.ofNat 64 ·) (by omega)
  have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
  -- +9: ldr x4, [x1, #0x3a8]
  have hea9 : s1.readReg64 (.gpr 1#5) + 0x3a8#64 = addr (a.config + configMinGenesisActiveValidatorCountOffset) := by
    rw [hs1_reg 1#5, hx1, show (0x3a8#64 : BitVec 64) = BitVec.ofNat 64 configMinGenesisActiveValidatorCountOffset from rfl]
    exact addr_add_nat _ _ (by unfold Fits at hfit_cfg; unfold configMinGenesisActiveValidatorCountOffset configSize at *; omega)
  have hf9 : e.prog.fetchMem s1.mem s1.pc = some iLdrMcnt := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 9)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp9 a.preset
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrMcnt s1 := ⟨_, rfl⟩
  have hs2_st := step_ldr_off e.prog s1 4#5 1#5 (by decide) 0x3a8#64
    (addr (a.config + configMinGenesisActiveValidatorCountOffset)) hea9 (hs1_mem ▸ hcanR_mcnt)
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x4_raw, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 10)) := by
    rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base (loopBase a.preset + 9)
  have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
  have hfit_mcnt : Fits (a.config + configMinGenesisActiveValidatorCountOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; unfold configMinGenesisActiveValidatorCountOffset configSize at *; omega
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (minGenesisActiveValidatorCount m a) := by
    rw [hs2_x4_raw, hs1_mem, read64_eq_ofNat_u64At e.state.mem m _ hfit_mcnt hmem0]; rfl
  have hs2_x8 : s2.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc := by
    rw [hs2_reg 8#5 (by decide), hs1_reg 8#5, hx8]
  -- +10: subs xzr, x8, x4
  have hf10 : e.prog.fetchMem s2.mem s2.pc = some iCmpCnt := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 10)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp10 a.preset
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iCmpCnt s2 := ⟨_, rfl⟩
  have hs3_st := step_cmp_subs e.prog s2 8#5 4#5
  rw [← hs3] at hs3_st
  obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, hs3_ps_raw, hs3_reg⟩ := hs3_st
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 11)) := by
    rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base (loopBase a.preset + 10)
  have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
  have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
  have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
  have hmcnt_lt : minGenesisActiveValidatorCount m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
  have hs3_c : s3.pstate.c = decide (minGenesisActiveValidatorCount m a ≤ acc) := by
    rw [hs3_ps_raw, cmp_cs_flag, hs2_x8, hs2_x4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt hmcnt_lt]
  -- +11: csinc x5, xzr, xzr, cc
  have hf11 : e.prog.fetchMem s3.mem s3.pc = some iCsincRes := by
    rw [hs3_mem, hs3_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 11)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp11 a.preset
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iCsincRes s3 := ⟨_, rfl⟩
  have hs4_st := step_csinc_cc_xzr e.prog s3 5#5 (by decide)
  rw [← hs4] at hs4_st
  obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x5_raw, hs4_reg⟩ := hs4_st
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 12)) := by
    rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base (loopBase a.preset + 11)
  have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
  have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
  have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
  have hs4_x5 : s4.readReg64 (.gpr 5#5) =
      if decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a idx 0 acc) then 1#64 else 0#64 := by
    rw [hs4_x5_raw, hs3_c]; rfl
  have hreg4_kept : ∀ r : BitVec 5, r ≠ 4#5 → r ≠ 5#5 → s4.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr4 hr5
    rw [hs4_reg r hr5, hs3_reg r, hs2_reg r hr4, hs1_reg r]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out :=
    (hreg4_kept 2#5 (by decide) (by decide)).trans hx2
  have hs4_saved : ∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    exact (hreg4_kept _ hne4 hne5).trans (hsaved k hk1 hk2)
  have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hreg4_kept 18#5 (by decide) (by decide)).trans hx18
  have hs4_x30 : s4.readReg64 (.gpr 30#5) = ret e :=
    (hreg4_kept 30#5 (by decide) (by decide)).trans hx30
  obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl,
    hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
    tail_eval e m a himg hmk htb hfit_out hdataApart hlod s4
      (decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a idx 0 acc))
      hs4_run hs4_pc hs4_mem hs4_sp hs4_x2 hs4_x5 hcanW_out hs4_saved hs4_x18 hs4_x30
  have hev0 : e.mkEvent iCbzExit s = ⟨s.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
  have hev1 : e.mkEvent iLdrMcnt s1 = ⟨s1.pc, e.state.sp,
      [⟨false, addr (a.config + configMinGenesisActiveValidatorCountOffset), 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs1_sp, hea9]
  have hev2 : e.mkEvent iCmpCnt s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
  have hev3 : e.mkEvent iCsincRes s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
  have hwalk : DWalk e.prog e.mkEvent 0 s f
      (e.mkEvent iCbzExit s :: e.mkEvent iLdrMcnt s1 :: e.mkEvent iCmpCnt s2 :: e.mkEvent iCsincRes s3 :: evs_tl) := by
    apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
    apply dwalk_step_nc hs1_run hf9 rfl rfl; rw [← hs2]
    apply dwalk_step_nc hs2_run hf10 rfl rfl; rw [← hs3]
    apply dwalk_step_nc hs3_run hf11 rfl rfl; rw [← hs4]
    exact hwalk_tl
  refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
  · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, hacc_tl]
    simp [loopAccesses, hev0, hev1, hev2, hev3]
  · simp only [List.length_cons, loopSteps, hlen_tl]
  · change calls e ([e.mkEvent iCbzExit s, e.mkEvent iLdrMcnt s1, e.mkEvent iCmpCnt s2, e.mkEvent iCsincRes s3] ++ evs_tl) = []
    rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3]
  · change stackUse e ([e.mkEvent iCbzExit s, e.mkEvent iLdrMcnt s1, e.mkEvent iCmpCnt s2, e.mkEvent iCsincRes s3] ++ evs_tl) = 0
    rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3]))]
    exact hstack_tl

private theorem loop_eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hcanR_part : ∀ vidx < validatorsCount m a,
      e.state.mem.canRead (addr (validatorAddr m a vidx + validatorActivationEpochOffset)) 8 = true ∧
      e.state.mem.canRead (addr (validatorAddr m a vidx + validatorExitEpochOffset)) 8 = true)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (rem idx acc : Nat) (s : Arm64.State)
    (hsum : idx + (rem + 1) = validatorsCount m a)
    (hbound : acc + (rem + 1) < 2 ^ 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.config)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx6 : s.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx))
    (hx7 : s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (rem + 1))
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = ret e) :
    ∃ (s5 : Arm64.State) (evs5 : List Event),
      evs5 = [⟨s.pc, e.state.sp, [], none⟩,
              ⟨e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 1)), e.state.sp,
                [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩], none⟩,
              ⟨e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 2)), e.state.sp,
                [⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩], none⟩,
              ⟨e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 3)), e.state.sp, [], none⟩,
              ⟨e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 4)), e.state.sp, [], none⟩] ∧
      (∀ f evs_rest, DWalk e.prog e.mkEvent 0 s5 f evs_rest →
        DWalk e.prog e.mkEvent 0 s f (evs5 ++ evs_rest)) ∧
      s5.status = .Running ∧
      s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 5)) ∧
      s5.mem = e.state.mem ∧
      s5.sp = e.state.sp ∧
      s5.readReg64 (.gpr 1#5) = addr a.config ∧
      s5.readReg64 (.gpr 2#5) = addr a.out ∧
      s5.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1)) ∧
      s5.readReg64 (.gpr 7#5) = BitVec.ofNat 64 rem ∧
      s5.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc ∧
      s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) ∧
      s5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s5.readReg64 (.gpr 30#5) = ret e := by
  have hidx : idx < validatorsCount m a := by omega
  have hrem_lt : rem + 1 < 2 ^ 64 := by omega
  have hnz7 : (s.readReg64 (.gpr 7#5) == 0#64) = false := by
    rw [hx7]; apply beq_false_of_ne
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at this
    omega
  have hfit_act : Fits (validatorAddr m a idx + validatorActivationEpochOffset) 8 := by
    unfold Fits at hfit_part ⊢
    have hmul : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
      calc validatorMemBytes * idx + validatorMemBytes
          = validatorMemBytes * idx + validatorMemBytes * 1 := by rw [Nat.mul_one]
        _ = validatorMemBytes * (idx + 1) := by rw [← Nat.mul_add]
        _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hidx
    unfold validatorAddr validatorAddrAt validatorMemBytes validatorActivationEpochOffset at *
    have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
    rw [hvpo] at hfit_part; omega
  have hfit_ex : Fits (validatorAddr m a idx + validatorExitEpochOffset) 8 := by
    unfold Fits at hfit_part ⊢
    have hmul : validatorMemBytes * idx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
      calc validatorMemBytes * idx + validatorMemBytes
          = validatorMemBytes * idx + validatorMemBytes * 1 := by rw [Nat.mul_one]
        _ = validatorMemBytes * (idx + 1) := by rw [← Nat.mul_add]
        _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hidx
    unfold validatorAddr validatorAddrAt validatorMemBytes validatorExitEpochOffset at *
    have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
    rw [hvpo] at hfit_part; omega
  -- +0: cbz x7, +0x24 (not taken)
  have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzExit := by
    rw [hpc, fetch_at e a.preset s.mem himg (hmem ▸ hlod) (loopBase a.preset)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp0 a.preset
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzExit s := ⟨_, rfl⟩
  have hs1_st := step_cbz e.prog s 7#5 0x24#64
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc_raw, hs1_mem_raw, hs1_run_raw, hs1_sp_raw, _, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 1)) := by
    rw [hs1_pc_raw, hnz7]; simp only [Bool.false_eq_true, ite_false, hpc]; exact pc_step e.base (loopBase a.preset)
  have hs1_mem : s1.mem = e.state.mem := hs1_mem_raw.trans hmem
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp_raw.trans hsp
  -- +1: ldr x9, [x6, #0x68]
  have hea1 : s1.readReg64 (.gpr 6#5) + 0x68#64 = addr (validatorAddr m a idx + validatorActivationEpochOffset) := by
    rw [hs1_reg 6#5, hx6]
    unfold validatorAddr validatorAddrAt validatorActivationEpochOffset
    have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
    rw [← hvpo]
    exact addr_add_nat _ 0x68 (by unfold Fits at hfit_act; unfold validatorAddr validatorAddrAt validatorActivationEpochOffset at hfit_act; rw [← hvpo] at hfit_act; omega)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iLdrAct := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 1)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp1 a.preset
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrAct s1 := ⟨_, rfl⟩
  have hs2_st := step_ldr_off e.prog s1 9#5 6#5 (by decide) 0x68#64
    (addr (validatorAddr m a idx + validatorActivationEpochOffset)) hea1 (hs1_mem ▸ (hcanR_part idx hidx).1)
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x9_raw, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 2)) := by
    rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base (loopBase a.preset + 1)
  have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
  have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
    rw [hs2_x9_raw, hs1_mem, read64_eq_ofNat_u64At e.state.mem m _ hfit_act hmem0]; rfl
  -- +2: ldr x10, [x6, #0x70]
  have hea2 : s2.readReg64 (.gpr 6#5) + 0x70#64 = addr (validatorAddr m a idx + validatorExitEpochOffset) := by
    rw [hs2_reg 6#5 (by decide), hs1_reg 6#5, hx6]
    unfold validatorAddr validatorAddrAt validatorExitEpochOffset
    have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
    rw [← hvpo]
    exact addr_add_nat _ 0x70 (by unfold Fits at hfit_ex; unfold validatorAddr validatorAddrAt validatorExitEpochOffset at hfit_ex; rw [← hvpo] at hfit_ex; omega)
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some iLdrEx := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 2)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp2 a.preset
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iLdrEx s2 := ⟨_, rfl⟩
  have hs3_st := step_ldr_off e.prog s2 10#5 6#5 (by decide) 0x70#64
    (addr (validatorAddr m a idx + validatorExitEpochOffset)) hea2 (hs2_mem ▸ (hcanR_part idx hidx).2)
  rw [← hs3] at hs3_st
  obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x10_raw, hs3_reg⟩ := hs3_st
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 3)) := by
    rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base (loopBase a.preset + 2)
  have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
  have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
  have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
  have hs3_x10 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
    rw [hs3_x10_raw, hs2_mem, read64_eq_ofNat_u64At e.state.mem m _ hfit_ex hmem0]; rfl
  -- +3: add x6, x6, #0x80
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some iAddPtr := by
    rw [hs3_mem, hs3_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 3)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp3 a.preset
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iAddPtr s3 := ⟨_, rfl⟩
  have hs4_st := step_add_imm e.prog s3 6#5 6#5 (by decide) 0x80#12
  rw [← hs4] at hs4_st
  obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x6_raw, hs4_reg⟩ := hs4_st
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 4)) := by
    rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base (loopBase a.preset + 3)
  have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
  have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
  have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
  have hs4_x6 : s4.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1)) := by
    rw [hs4_x6_raw, hs3_reg 6#5 (by decide), hs2_reg 6#5 (by decide), hs1_reg 6#5, hx6]
    rw [show (0x80#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 validatorMemBytes from rfl]
    unfold addr; rw [← BitVec.ofNat_add]
    have hnat : a.state + validatorsPartOffset m a + validatorMemBytes * idx + validatorMemBytes =
        a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1) := by
      unfold validatorMemBytes; omega
    rw [hnat]
  -- +4: sub x7, x7, #1
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some iSubRem := by
    rw [hs4_mem, hs4_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 4)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp4 a.preset
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iSubRem s4 := ⟨_, rfl⟩
  have hs5_st := step_sub_imm e.prog s4 7#5 7#5 (by decide) 1#12
  rw [← hs5] at hs5_st
  obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x7_raw, hs5_reg⟩ := hs5_st
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 5)) := by
    rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base (loopBase a.preset + 4)
  have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
  have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
  have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
  have hs5_x7 : s5.readReg64 (.gpr 7#5) = BitVec.ofNat 64 rem := by
    rw [hs5_x7_raw, hs4_reg 7#5 (by decide), hs3_reg 7#5 (by decide),
      hs2_reg 7#5 (by decide), hs1_reg 7#5, hx7]
    rw [show (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rem + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
    have hsub : 2 ^ 64 - 1 + (rem + 1) = 2 ^ 64 + rem := by omega
    rw [hsub, Nat.add_mod, Nat.mod_self, Nat.zero_add]; simp only [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
  have hreg5_kept : ∀ r : BitVec 5, r ≠ 6#5 → r ≠ 7#5 → r ≠ 9#5 → r ≠ 10#5 →
      s5.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r h6 h7 h9 h10
    rw [hs5_reg r h7, hs4_reg r h6, hs3_reg r h10, hs2_reg r h9, hs1_reg r]
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.config :=
    (hreg5_kept 1#5 (by decide) (by decide) (by decide) (by decide)).trans hx1
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out :=
    (hreg5_kept 2#5 (by decide) (by decide) (by decide) (by decide)).trans hx2
  have hs5_x8 : s5.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc :=
    (hreg5_kept 8#5 (by decide) (by decide) (by decide) (by decide)).trans hx8
  have hs5_x9 : s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
    rw [hs5_reg 9#5 (by decide), hs4_reg 9#5 (by decide), hs3_reg 9#5 (by decide), hs2_x9]
  have hs5_x10 : s5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
    rw [hs5_reg 10#5 (by decide), hs4_reg 10#5 (by decide), hs3_x10]
  have hs5_saved : ∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h6 : BitVec.ofNat 5 k ≠ 6#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have h7 : BitVec.ofNat 5 k ≠ 7#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have h9 : BitVec.ofNat 5 k ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have h10 : BitVec.ofNat 5 k ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    exact (hreg5_kept _ h6 h7 h9 h10).trans (hsaved k hk1 hk2)
  have hs5_x18 : s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hreg5_kept 18#5 (by decide) (by decide) (by decide) (by decide)).trans hx18
  have hs5_x30 : s5.readReg64 (.gpr 30#5) = ret e :=
    (hreg5_kept 30#5 (by decide) (by decide) (by decide) (by decide)).trans hx30
  -- Events 0..4
  have hev0 : e.mkEvent iCbzExit s = ⟨s.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hsp]
  have hev1 : e.mkEvent iLdrAct s1 = ⟨s1.pc, e.state.sp,
      [⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs1_sp, hea1]
  have hev2 : e.mkEvent iLdrEx s2 = ⟨s2.pc, e.state.sp,
      [⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs2_sp, hea2]
  have hev3 : e.mkEvent iAddPtr s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
  have hev4 : e.mkEvent iSubRem s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
  have hs5_x6 : s5.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * (idx + 1)) := by
    rw [hs5_reg 6#5 (by decide), hs4_x6]
  refine ⟨s5, [e.mkEvent iCbzExit s, e.mkEvent iLdrAct s1, e.mkEvent iLdrEx s2,
      e.mkEvent iAddPtr s3, e.mkEvent iSubRem s4], ?_, ?_, hs5_run, hs5_pc, hs5_mem, hs5_sp,
    hs5_x1, hs5_x2, hs5_x6, hs5_x7, hs5_x8, hs5_x9, hs5_x10, hs5_saved, hs5_x18, hs5_x30⟩
  · simp [hev0, hev1, hev2, hev3, hev4, hs1_pc, hs2_pc, hs3_pc, hs4_pc]
  · intro f evs_rest hrest
    apply dwalk_step_nc hrun hf0 rfl rfl; rw [← hs1]
    apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
    apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
    apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
    apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
    exact hrest

private theorem loop_step_exited (e : Env) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (s5 s6 : Arm64.State)
    (hs6_run : s6.status = .Running)
    (hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 6)))
    (hs6_mem : s6.mem = e.state.mem)
    (hs6_sp : s6.sp = e.state.sp)
    (hs6_reg : ∀ k : BitVec 5, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k))
    (hcbz_t : (s6.readReg64 (.gpr 10#5) == 0#64) = true) :
    ∃ (s7 : Arm64.State) (ev6 : Event),
      ev6 = ⟨s6.pc, e.state.sp, [], none⟩ ∧
      (∀ f evs_rest, DWalk e.prog e.mkEvent 0 s7 f evs_rest →
        DWalk e.prog e.mkEvent 0 s6 f (ev6 :: evs_rest)) ∧
      s7.status = .Running ∧
      s7.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) ∧
      s7.mem = e.state.mem ∧
      s7.sp = e.state.sp ∧
      (∀ k : BitVec 5, s7.readReg64 (.gpr k) = s5.readReg64 (.gpr k)) := by
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some iCbzEx := by
    rw [hs6_mem, hs6_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 6)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp6 a.preset
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iCbzEx s6 := ⟨_, rfl⟩
  have hs7_st := step_cbz e.prog s6 10#5 0xffffffffffffffe8#64
  rw [← hs7] at hs7_st
  obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_reg⟩ := hs7_st
  have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
  have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
  have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
    rw [hs7_pc_raw, hcbz_t]; simp only [ite_true, hs6_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by cases a.preset <;> decide)
  have hev6 : e.mkEvent iCbzEx s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
  refine ⟨s7, e.mkEvent iCbzEx s6, hev6, ?_, hs7_run, hs7_pc, hs7_mem, hs7_sp,
    fun k => (hs7_reg k).trans (hs6_reg k)⟩
  intro f evs_rest hrest
  apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]; exact hrest

private theorem loop_step_active (e : Env) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (hlod : e.prog.CodeLoaded e.state.mem)
    (acc : Nat) (s5 s6 : Arm64.State)
    (hs5_x8 : s5.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc)
    (hs6_run : s6.status = .Running)
    (hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 6)))
    (hs6_mem : s6.mem = e.state.mem)
    (hs6_sp : s6.sp = e.state.sp)
    (hs6_reg : ∀ k : BitVec 5, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k))
    (hcbz_f : (s6.readReg64 (.gpr 10#5) == 0#64) = false) :
    ∃ (s9 : Arm64.State) (evs_act : List Event),
      evs_act = [⟨s6.pc, e.state.sp, [], none⟩,
                 ⟨e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)), e.state.sp, [], none⟩,
                 ⟨e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 8)), e.state.sp, [], none⟩] ∧
      (∀ f evs_rest, DWalk e.prog e.mkEvent 0 s9 f evs_rest →
        DWalk e.prog e.mkEvent 0 s6 f (evs_act ++ evs_rest)) ∧
      s9.status = .Running ∧
      s9.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) ∧
      s9.mem = e.state.mem ∧
      s9.sp = e.state.sp ∧
      s9.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (acc + 1) ∧
      (∀ k : BitVec 5, k ≠ 8#5 → s9.readReg64 (.gpr k) = s5.readReg64 (.gpr k)) := by
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some iCbzEx := by
    rw [hs6_mem, hs6_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 6)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp6 a.preset
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iCbzEx s6 := ⟨_, rfl⟩
  have hs7_st := step_cbz e.prog s6 10#5 0xffffffffffffffe8#64
  rw [← hs7] at hs7_st
  obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_reg⟩ := hs7_st
  have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
  have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
  have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 7)) := by
    rw [hs7_pc_raw, hcbz_f]; simp only [Bool.false_eq_true, ite_false, hs6_pc]; exact pc_step e.base (loopBase a.preset + 6)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some iAddAcc := by
    rw [hs7_mem, hs7_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 7)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp7 a.preset
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iAddAcc s7 := ⟨_, rfl⟩
  have hs8_st := step_add_imm e.prog s7 8#5 8#5 (by decide) 1#12
  rw [← hs8] at hs8_st
  obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x8_raw, hs8_reg⟩ := hs8_st
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 8)) := by
    rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base (loopBase a.preset + 7)
  have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
  have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
  have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
  have hs8_x8 : s8.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (acc + 1) := by
    rw [hs8_x8_raw, hs7_reg 8#5, hs6_reg 8#5, hs5_x8,
      show (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
    unfold BitVec.ofNat; exact (BitVec.ofNat_add _ _).symm
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some iLoopB := by
    rw [hs8_mem, hs8_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 8)
      (by cases a.preset <;> simp [loopBase, presetWords_size])]
    exact dec_lp8 a.preset
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iLoopB s8 := ⟨_, rfl⟩
  have hs9_st := step_b e.prog s8 0xffffffffffffffe0#64
  rw [← hs9] at hs9_st
  obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_reg⟩ := hs9_st
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
    rw [hs9_pc_raw, hs8_pc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by cases a.preset <;> decide)
  have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
  have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
  have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
  have hev6 : e.mkEvent iCbzEx s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
  have hev7 : e.mkEvent iAddAcc s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
  have hev8 : e.mkEvent iLoopB s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
  refine ⟨s9, [e.mkEvent iCbzEx s6, e.mkEvent iAddAcc s7, e.mkEvent iLoopB s8], ?_, ?_,
    hs9_run, hs9_pc, hs9_mem, hs9_sp, (hs9_reg 8#5).trans hs8_x8,
    fun k hk8 => (hs9_reg k).trans ((hs8_reg k hk8).trans ((hs7_reg k).trans (hs6_reg k)))⟩
  · simp [hev6, hev7, hev8, hs7_pc, hs8_pc]
  · intro f evs_rest hrest
    apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]
    apply dwalk_step_nc hs7_run hf7 rfl rfl; rw [← hs8]
    apply dwalk_step_nc hs8_run hf8 rfl rfl; rw [← hs9]
    exact hrest

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hfit_cfg : Fits a.config configSize)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hfit_out : Fits a.out 8)
    (hcanR_mcnt : e.state.mem.canRead (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8 = true)
    (hcanR_part : ∀ vidx < validatorsCount m a,
      e.state.mem.canRead (addr (validatorAddr m a vidx + validatorActivationEpochOffset)) 8 = true ∧
      e.state.mem.canRead (addr (validatorAddr m a vidx + validatorExitEpochOffset)) 8 = true)
    (hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hlod : e.prog.CodeLoaded e.state.mem) :
    ∀ (rem idx acc : Nat) (s : Arm64.State),
      idx + rem = validatorsCount m a →
      acc + rem < 2 ^ 64 →
      acc + rem ≤ validatorsCount m a →
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) →
      s.mem = e.state.mem →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 1#5) = addr a.config →
      s.readReg64 (.gpr 2#5) = addr a.out →
      s.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * idx) →
      s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (.gpr 30#5) = ret e →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        evs.flatMap Event.accesses = loopAccesses m a idx rem ++
          [⟨false, addr (a.config + configMinGenesisActiveValidatorCountOffset), 8⟩,
           ⟨true, addr a.out, 8⟩] ∧
        evs.length = loopSteps m a idx rem ∧
        calls e evs = [] ∧
        stackUse e evs = 0 ∧
        f.mem = e.state.mem.write64 (addr a.out)
          (if decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a idx rem acc) then 1#64 else 0#64) ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        f.readReg64 (argReg 0) = 0#64 := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc s _ hbound _ hrun hpc hmem hsp hx1 hx2 _ hx7 hx8 hsaved hx18 hx30
    exact loop_eval_zero e m a himg hmk htb hmem0 hfit_cfg hfit_out hcanR_mcnt hcanW_out hdataApart hlod
      idx acc s hbound hrun hpc hmem hsp hx1 hx2 hx7 hx8 hsaved hx18 hx30
  | succ rem ih =>
    intro idx acc s hsum hbound hbound_cnt hrun hpc hmem hsp hx1 hx2 hx6 hx7 hx8 hsaved hx18 hx30
    obtain ⟨s5, evs5, hevs5, hpref5, hs5_run, hs5_pc, hs5_mem, hs5_sp,
      hs5_x1, hs5_x2, hs5_x6, hs5_x7, hs5_x8, hs5_x9, hs5_x10, hs5_saved, hs5_x18, hs5_x30⟩ :=
      loop_eval_prefix e m a himg hmk hmem0 hfit_part hcanR_part hlod rem idx acc s
        hsum hbound hrun hpc hmem hsp hx1 hx2 hx6 hx7 hx8 hsaved hx18 hx30
    -- +5: cbnz x9, -0x14
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some iCbnzAct := by
      rw [hs5_mem, hs5_pc, fetch_at e a.preset e.state.mem himg hlod (loopBase a.preset + 5)
        (by cases a.preset <;> simp [loopBase, presetWords_size])]
      exact dec_lp5 a.preset
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iCbnzAct s5 := ⟨_, rfl⟩
    have hs6_st := step_cbnz e.prog s5 9#5 0xffffffffffffffec#64
    rw [← hs6] at hs6_st
    obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_reg⟩ := hs6_st
    have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
    have hev5 : e.mkEvent iCbnzAct s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
    have hact_lt : validatorActivationEpoch m a idx < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
    have hact_iff : (s5.readReg64 (.gpr 9#5) == 0#64) = true ↔ validatorActivationEpoch m a idx = 0 := by
      rw [hs5_x9, beq_iff_eq]
      constructor
      · intro h; have := congrArg BitVec.toNat h
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hact_lt] using this
      · intro h; rw [h]
    by_cases hact : validatorActivationEpoch m a idx = 0
    · have hcbnz_t : (s5.readReg64 (.gpr 9#5) == 0#64) = true := hact_iff.mpr hact
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 6)) := by
        rw [hs6_pc_raw, hcbnz_t]; simp only [ite_true, hs5_pc]; exact pc_step e.base (loopBase a.preset + 5)
      have hex_lt : validatorExitEpoch m a idx < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
      have hex_iff : (s6.readReg64 (.gpr 10#5) == 0#64) = true ↔ validatorExitEpoch m a idx = 0 := by
        rw [hs6_reg 10#5, hs5_x10, beq_iff_eq]
        constructor
        · intro h; have := congrArg BitVec.toNat h
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hex_lt] using this
        · intro h; rw [h]
      by_cases hex : validatorExitEpoch m a idx = 0
      · obtain ⟨s7, ev6, hev6, hpref_ex, hs7_run, hs7_pc, hs7_mem, hs7_sp, hs7_reg⟩ :=
          loop_step_exited e a himg hmk hlod s5 s6 hs6_run hs6_pc hs6_mem hs6_sp hs6_reg (hex_iff.mpr hex)
        obtain ⟨f, evs_rest, hwalk_rest, hacc_rest, hlen_rest, hcalls_rest, hstack_rest,
          hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
          ih (idx + 1) acc s7 (by omega) (by omega) (by omega) hs7_run hs7_pc hs7_mem hs7_sp
            ((hs7_reg 1#5).trans hs5_x1)
            ((hs7_reg 2#5).trans hs5_x2)
            ((hs7_reg 6#5).trans hs5_x6)
            ((hs7_reg 7#5).trans hs5_x7)
            ((hs7_reg 8#5).trans hs5_x8)
            (fun k hk1 hk2 => by
              change s7.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
              rw [hs7_reg (BitVec.ofNat 5 k)]; exact hs5_saved k hk1 hk2)
            (by change s7.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18); rw [hs7_reg 18#5]; exact hs5_x18)
            ((hs7_reg 30#5).trans hs5_x30)
        have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem acc := by
          simp [countActiveRem, hact, hex]
        have hwalk : DWalk e.prog e.mkEvent 0 s f
            (evs5 ++ e.mkEvent iCbnzAct s5 :: (ev6 :: evs_rest)) :=
          hpref5 f _ (by
            apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
            exact hpref_ex f evs_rest hwalk_rest)
        refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
        · rw [hevs5, hev6]; simp [loopAccesses, hev5, hacc_rest]
        · rw [List.length_append, List.length_cons, List.length_cons, hevs5]
          simp [List.length_cons, List.length_nil, loopSteps, hact, hex, hlen_rest]; omega
        · rw [show evs5 ++ e.mkEvent iCbnzAct s5 :: (ev6 :: evs_rest) =
              (evs5 ++ [e.mkEvent iCbnzAct s5, ev6]) ++ evs_rest by simp [List.append_assoc]]
          rw [calls_append, hcalls_rest, List.append_nil, hevs5, hev6]
          simp [hev5, calls]
        · rw [show evs5 ++ e.mkEvent iCbnzAct s5 :: (ev6 :: evs_rest) =
              (evs5 ++ [e.mkEvent iCbnzAct s5, ev6]) ++ evs_rest by simp [List.append_assoc]]
          have hsp_pref : ∀ ev ∈ evs5 ++ [e.mkEvent iCbnzAct s5, ev6], ev.low = e.state.sp := by
            intro ev hev; rw [hevs5, hev6] at hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> simp [hev5]
          rw [stackUse_append e _ evs_rest (stackUse_eq_zero_of_sp e _ hsp_pref)]
          exact hstack_rest
        · rw [hcnt_eq]; exact hf_mem
      · have hcbz_f : (s6.readReg64 (.gpr 10#5) == 0#64) = false := Bool.eq_false_iff.mpr (fun h => hex (hex_iff.mp h))
        obtain ⟨s9, evs_act, hevs_act, hpref_act, hs9_run, hs9_pc, hs9_mem, hs9_sp, hs9_x8, hs9_reg⟩ :=
          loop_step_active e a himg hmk hlod acc s5 s6 hs5_x8 hs6_run hs6_pc hs6_mem hs6_sp hs6_reg hcbz_f
        obtain ⟨f, evs_rest, hwalk_rest, hacc_rest, hlen_rest, hcalls_rest, hstack_rest,
          hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
          ih (idx + 1) (acc + 1) s9 (by omega) (by omega) (by omega) hs9_run hs9_pc hs9_mem hs9_sp
            ((hs9_reg 1#5 (by decide)).trans hs5_x1)
            ((hs9_reg 2#5 (by decide)).trans hs5_x2)
            ((hs9_reg 6#5 (by decide)).trans hs5_x6)
            ((hs9_reg 7#5 (by decide)).trans hs5_x7)
            hs9_x8
            (fun k hk1 hk2 => by
              have hne8 : BitVec.ofNat 5 k ≠ 8#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
              change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
              rw [hs9_reg (BitVec.ofNat 5 k) hne8]; exact hs5_saved k hk1 hk2)
            (by change s9.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18); rw [hs9_reg 18#5 (by decide)]; exact hs5_x18)
            ((hs9_reg 30#5 (by decide)).trans hs5_x30)
        have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem (acc + 1) := by
          simp [countActiveRem, hact, hex]
        have hwalk : DWalk e.prog e.mkEvent 0 s f
            (evs5 ++ e.mkEvent iCbnzAct s5 :: (evs_act ++ evs_rest)) :=
          hpref5 f _ (by
            apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
            exact hpref_act f evs_rest hwalk_rest)
        refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
        · rw [hevs5, hevs_act]; simp [loopAccesses, hev5, hacc_rest]
        · rw [List.length_append, List.length_cons, List.length_append, hevs5, hevs_act]
          simp [List.length_cons, List.length_nil, loopSteps, hact, hex, hlen_rest]; omega
        · rw [show evs5 ++ e.mkEvent iCbnzAct s5 :: (evs_act ++ evs_rest) =
              (evs5 ++ [e.mkEvent iCbnzAct s5] ++ evs_act) ++ evs_rest by simp [List.append_assoc]]
          rw [calls_append, hcalls_rest, List.append_nil, hevs5, hevs_act]
          simp [hev5, calls]
        · rw [show evs5 ++ e.mkEvent iCbnzAct s5 :: (evs_act ++ evs_rest) =
              (evs5 ++ [e.mkEvent iCbnzAct s5] ++ evs_act) ++ evs_rest by simp [List.append_assoc]]
          have hsp_pref : ∀ ev ∈ evs5 ++ [e.mkEvent iCbnzAct s5] ++ evs_act, ev.low = e.state.sp := by
            intro ev hev; rw [hevs5, hevs_act] at hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with ((rfl | rfl | rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl) <;> simp [hev5]
          rw [stackUse_append e _ evs_rest (stackUse_eq_zero_of_sp e _ hsp_pref)]
          exact hstack_rest
        · rw [hcnt_eq]; exact hf_mem
    · have hcbnz_f : (s5.readReg64 (.gpr 9#5) == 0#64) = false := Bool.eq_false_iff.mpr (fun h => hact (hact_iff.mp h))
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
        rw [hs6_pc_raw, hcbnz_f]; simp only [Bool.false_eq_true, ite_false, hs5_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by cases a.preset <;> decide)
      obtain ⟨f, evs_rest, hwalk_rest, hacc_rest, hlen_rest, hcalls_rest, hstack_rest,
        hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
        ih (idx + 1) acc s6 (by omega) (by omega) (by omega) hs6_run hs6_pc hs6_mem hs6_sp
          ((hs6_reg 1#5).trans hs5_x1)
          ((hs6_reg 2#5).trans hs5_x2)
          ((hs6_reg 6#5).trans hs5_x6)
          ((hs6_reg 7#5).trans hs5_x7)
          ((hs6_reg 8#5).trans hs5_x8)
          (fun k hk1 hk2 => by
            change s6.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
            rw [hs6_reg (BitVec.ofNat 5 k)]; exact hs5_saved k hk1 hk2)
          (by change s6.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18); rw [hs6_reg 18#5]; exact hs5_x18)
          ((hs6_reg 30#5).trans hs5_x30)
      have hcnt_eq : countActiveRem m a idx (rem + 1) acc = countActiveRem m a (idx + 1) rem acc := by
        simp [countActiveRem, hact]
      have hwalk : DWalk e.prog e.mkEvent 0 s f (evs5 ++ e.mkEvent iCbnzAct s5 :: evs_rest) :=
        hpref5 f _ (by
          apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
          exact hwalk_rest)
      refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
      · rw [hevs5]; simp [loopAccesses, hev5, hacc_rest]
      · rw [List.length_append, List.length_cons, hevs5]
        simp [List.length_cons, List.length_nil, loopSteps, hact, hlen_rest]; omega
      · rw [show evs5 ++ e.mkEvent iCbnzAct s5 :: evs_rest =
            (evs5 ++ [e.mkEvent iCbnzAct s5]) ++ evs_rest by simp [List.append_assoc]]
        rw [calls_append, hcalls_rest, List.append_nil, hevs5]
        simp [hev5, calls]
      · rw [show evs5 ++ e.mkEvent iCbnzAct s5 :: evs_rest =
            (evs5 ++ [e.mkEvent iCbnzAct s5]) ++ evs_rest by simp [List.append_assoc]]
        have hsp_pref : ∀ ev ∈ evs5 ++ [e.mkEvent iCbnzAct s5], ev.low = e.state.sp := by
          intro ev hev; rw [hevs5] at hev
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl | rfl | rfl) | rfl <;> simp [hev5]
        rw [stackUse_append e _ evs_rest (stackUse_eq_zero_of_sp e _ hsp_pref)]
        exact hstack_rest
      · rw [hcnt_eq]; exact hf_mem

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = fullSteps m a ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  have hent_orig := hent
  obtain ⟨⟨⟨_, _, _⟩, hadm_base⟩, ⟨v, hv, hpv, himg_v⟩⟩ := hadm
  obtain ⟨hprog_v, htb_v, hmk, hentry⟩ := himg_v
  have hvw : variantWords v = presetWords a.preset := variantWords_eq_presetWords hv hpv
  have himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList := by
    simpa [hvw] using hprog_v
  have htb : e.textBytes = 4 * (presetWords a.preset).size := by
    simpa [hvw] using htb_v
  have hlod : e.prog.CodeLoaded e.state.mem := hadm_base.loaded
  have hrun0 : e.state.status = .Running := hadm_base.running
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hadm_base.pc, hentry, BitVec.add_zero]
  have hmem0 : ∀ p, e.state.mem.read8 p = m p := hadm_base.memory
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argsList, IsValidGenesisState.argsList, argReg] using
      hadm_base.argRegs 0 (by simp [argsList, IsValidGenesisState.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.config := by
    simpa [argsList, IsValidGenesisState.argsList, argReg] using
      hadm_base.argRegs 1 (by simp [argsList, IsValidGenesisState.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, IsValidGenesisState.argsList, argReg] using
      hadm_base.argRegs 2 (by simp [argsList, IsValidGenesisState.argsList])
  have hstate_fit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) :=
    hent.2.2.2.2.1
  have hfit_cfg : Fits a.config configSize := hent.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  have hfit_gt : Fits (a.state + genesisTimeOffset) 8 := by
    unfold Fits at hstate_fit ⊢; have := genesis_time_fits a.preset; omega
  have hfit_mgt : Fits (a.config + configMinGenesisTimeOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; have := min_genesis_time_fits; omega
  have hfit_ptr : Fits (a.state + validatorsOffset a.preset) 8 := by
    unfold Fits at hstate_fit ⊢; have := validators_offset_fits a.preset; omega
  have hfit_cnt : Fits (a.state + validatorsCountOffset a.preset) 8 := by
    unfold Fits at hstate_fit ⊢; have := validators_count_offset_fits a.preset; omega
  have hfit_mcnt : Fits (a.config + configMinGenesisActiveValidatorCountOffset) 8 := by
    unfold Fits at hfit_cfg ⊢; have := min_genesis_active_cnt_fits; omega
  have hcanR_gt : e.state.mem.canRead (addr (a.state + genesisTimeOffset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hadm_base.readPerm _ (by
      rw [addr_add_nat _ j (by unfold Fits at hfit_gt; omega)]
      exact Or.inl (within_state_field a hstate_fit _ (genesis_time_fits a.preset) j hj))
  have hcanR_mgt : e.state.mem.canRead (addr (a.config + configMinGenesisTimeOffset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hadm_base.readPerm _ (by
      rw [addr_add_nat _ j (by unfold Fits at hfit_mgt; omega)]
      exact Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_time_fits j hj)))
  have hcanR_ptr : e.state.mem.canRead (addr (a.state + validatorsOffset a.preset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hadm_base.readPerm _ (by
      rw [addr_add_nat _ j (by unfold Fits at hfit_ptr; omega)]
      exact Or.inl (within_state_field a hstate_fit _ (validators_offset_fits a.preset) j hj))
  have hcanR_cnt : e.state.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hadm_base.readPerm _ (by
      rw [addr_add_nat _ j (by unfold Fits at hfit_cnt; omega)]
      exact Or.inl (within_state_field a hstate_fit _ (validators_count_offset_fits a.preset) j hj))
  have hcanR_mcnt : e.state.mem.canRead (addr (a.config + configMinGenesisActiveValidatorCountOffset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hadm_base.readPerm _ (by
      rw [addr_add_nat _ j (by unfold Fits at hfit_mcnt; omega)]
      exact Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_active_cnt_fits j hj)))
  have hcanR_part : ∀ vidx < validatorsCount m a,
      e.state.mem.canRead (addr (validatorAddr m a vidx + validatorActivationEpochOffset)) 8 = true ∧
      e.state.mem.canRead (addr (validatorAddr m a vidx + validatorExitEpochOffset)) 8 = true := by
    intro vidx hvidx
    have hmul : validatorMemBytes * vidx + validatorMemBytes ≤ validatorMemBytes * validatorsCount m a := by
      calc validatorMemBytes * vidx + validatorMemBytes
          = validatorMemBytes * vidx + validatorMemBytes * 1 := by rw [Nat.mul_one]
        _ = validatorMemBytes * (vidx + 1) := by rw [← Nat.mul_add]
        _ ≤ validatorMemBytes * validatorsCount m a := Nat.mul_le_mul_left _ hvidx
    have hvpo : validatorsPartOffset m a = validatorsPartOffsetAt a.preset m a.state := rfl
    have hfa : Fits (validatorAddr m a vidx + validatorActivationEpochOffset) 8 := by
      unfold Fits at hfit_part ⊢; unfold validatorAddr validatorAddrAt validatorMemBytes validatorActivationEpochOffset at *
      rw [hvpo] at hfit_part; omega
    have hfe : Fits (validatorAddr m a vidx + validatorExitEpochOffset) 8 := by
      unfold Fits at hfit_part ⊢; unfold validatorAddr validatorAddrAt validatorMemBytes validatorExitEpochOffset at *
      rw [hvpo] at hfit_part; omega
    refine ⟨canRead8_of_canRead1 _ _ fun j hj => hadm_base.readPerm _ ?_,
            canRead8_of_canRead1 _ _ fun j hj => hadm_base.readPerm _ ?_⟩
    · rw [addr_add_nat _ j (by unfold Fits at hfa; omega)]
      exact Or.inr (Or.inl (within_validator_field m a hfit_part hvidx _ (by unfold validatorActivationEpochOffset validatorMemBytes; omega) j hj))
    · rw [addr_add_nat _ j (by unfold Fits at hfe; omega)]
      exact Or.inr (Or.inl (within_validator_field m a hfit_part hvidx _ (by unfold validatorExitEpochOffset validatorMemBytes; omega) j hj))
  have hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    exact (hadm_base.writePerm _ (within_of_add hfit_out hj)).2
  have hdataApart : ∀ p, spec.writable m a p → ¬image e p := hadm_base.dataApart
  -- Shared prologue: indices 0..3
  -- 0: ldr x3, [x0, #8]
  have hea0 : e.state.readReg64 (.gpr 0#5) + 8#64 = addr (a.state + genesisTimeOffset) := by
    rw [hx0, show (8#64 : BitVec 64) = BitVec.ofNat 64 genesisTimeOffset from rfl]
    exact addr_add_nat _ _ (by unfold Fits at hfit_gt; omega)
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrGt := by
    rw [hpc0, fetch_at e a.preset e.state.mem himg hlod 0 (by cases a.preset <;> simp [presetWords_size])]
    cases a.preset
    · exact dec_m0
    · exact dec_n0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrGt e.state := ⟨_, rfl⟩
  have hs1_st := step_ldr_off e.prog e.state 3#5 0#5 (by decide) 8#64
    (addr (a.state + genesisTimeOffset)) hea0 hcanR_gt
  rw [← hs1] at hs1_st
  obtain ⟨hs1_pc_raw, hs1_mem, hs1_run_raw, hs1_sp, _, hs1_x3_raw, hs1_reg⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc_raw, hpc0]; exact pc_step e.base 0
  have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (genesisTime m a) := by
    rw [hs1_x3_raw, read64_eq_ofNat_u64At e.state.mem m _ hfit_gt hmem0]; rfl
  -- 1: ldr x4, [x1, #0x3a0]
  have hea1 : s1.readReg64 (.gpr 1#5) + 0x3a0#64 = addr (a.config + configMinGenesisTimeOffset) := by
    rw [hs1_reg 1#5 (by decide), hx1, show (0x3a0#64 : BitVec 64) = BitVec.ofNat 64 configMinGenesisTimeOffset from rfl]
    exact addr_add_nat _ _ (by unfold Fits at hfit_mgt; omega)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iLdrMgt := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset e.state.mem himg hlod 1 (by cases a.preset <;> simp [presetWords_size])]
    cases a.preset
    · exact dec_m1
    · exact dec_n1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrMgt s1 := ⟨_, rfl⟩
  have hs2_st := step_ldr_off e.prog s1 4#5 1#5 (by decide) 0x3a0#64
    (addr (a.config + configMinGenesisTimeOffset)) hea1 (hs1_mem ▸ hcanR_mgt)
  rw [← hs2] at hs2_st
  obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x4_raw, hs2_reg⟩ := hs2_st
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
  have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (minGenesisTime m a) := by
    rw [hs2_x4_raw, hs1_mem, read64_eq_ofNat_u64At e.state.mem m _ hfit_mgt hmem0]; rfl
  -- 2: mov x5, #0
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some iMov0Fail := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset e.state.mem himg hlod 2 (by cases a.preset <;> simp [presetWords_size])]
    cases a.preset
    · exact dec_m2
    · exact dec_n2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iMov0Fail s2 := ⟨_, rfl⟩
  have hs3_st := step_movz e.prog s2 5#5 (by decide) 0#16
  rw [← hs3] at hs3_st
  obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x5_raw, hs3_reg⟩ := hs3_st
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
  have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
  have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
  have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
  -- 3: subs xzr, x3, x4
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some iCmpGt := by
    rw [hs3_mem, hs3_pc, fetch_at e a.preset e.state.mem himg hlod 3 (by cases a.preset <;> simp [presetWords_size])]
    cases a.preset
    · exact dec_m3
    · exact dec_n3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iCmpGt s3 := ⟨_, rfl⟩
  have hs4_st := step_cmp_subs e.prog s3 3#5 4#5
  rw [← hs4] at hs4_st
  obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, hs4_ps_raw, hs4_reg⟩ := hs4_st
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
  have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
  have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
  have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
  have hgt_lt : genesisTime m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
  have hmgt_lt : minGenesisTime m a < 2 ^ 64 := IsValidGenesisState.u64At_lt m _
  have hs4_c : s4.pstate.c = decide (minGenesisTime m a ≤ genesisTime m a) := by
    rw [hs4_ps_raw, cmp_cs_flag]
    rw [hs3_reg 3#5 (by decide), hs2_reg 3#5 (by decide), hs1_x3,
      hs3_reg 4#5 (by decide), hs2_x4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hgt_lt, Nat.mod_eq_of_lt hmgt_lt]
  have hs4_kept : ∀ r : BitVec 5, r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 →
      s4.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
    intro r hr3 hr4 hr5
    rw [hs4_reg r, hs3_reg r hr5, hs2_reg r hr4, hs1_reg r hr3]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := (hs4_kept 0#5 (by decide) (by decide) (by decide)).trans hx0
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.config := (hs4_kept 1#5 (by decide) (by decide) (by decide)).trans hx1
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := (hs4_kept 2#5 (by decide) (by decide) (by decide)).trans hx2
  have hs4_x5 : s4.readReg64 (.gpr 5#5) = 0#64 := by rw [hs4_reg 5#5, hs3_x5_raw]; rfl
  have hs4_saved : ∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h3 : BitVec.ofNat 5 k ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have h4 : BitVec.ofNat 5 k ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    have h5 : BitVec.ofNat 5 k ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
    exact hs4_kept _ h3 h4 h5
  have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    hs4_kept 18#5 (by decide) (by decide) (by decide)
  have hs4_x30 : s4.readReg64 (.gpr 30#5) = ret e :=
    (hs4_kept 30#5 (by decide) (by decide) (by decide)).trans rfl
  have hev0 : e.mkEvent iLdrGt e.state = ⟨e.state.pc, e.state.sp, [⟨false, addr (a.state + genesisTimeOffset), 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hea0]
  have hev1 : e.mkEvent iLdrMgt s1 = ⟨s1.pc, e.state.sp, [⟨false, addr (a.config + configMinGenesisTimeOffset), 8⟩], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs1_sp, hea1]
  have hev2 : e.mkEvent iMov0Fail s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
  have hev3 : e.mkEvent iCmpGt s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
    rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
  have hpre : ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses m a ∧
      evs.length = fullSteps m a ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = e.state.mem.write64 (addr a.out) (if isValidGenesisBool m a then 1#64 else 0#64) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
    cases hp : a.preset
    · -- Mainnet
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some imBccTail := by
        rw [hs4_mem, hs4_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 4 (by simp [presetWords_size])]
        simpa [presetWords] using dec_m4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imBccTail s4 := ⟨_, rfl⟩
      have hs5_st := step_b_cc e.prog s4 0x54#64
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_reg⟩ := hs5_st
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      have hev4 : e.mkEvent imBccTail s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      by_cases hlt : genesisTime m a < minGenesisTime m a
      · have hbcc_t : (!s4.pstate.c) = true := by
          rw [hs4_c, show decide (minGenesisTime m a ≤ genesisTime m a) = false from decide_eq_false (by omega)]; rfl
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 12)) := by
          rw [hs5_pc_raw, hbcc_t]; simp only [ite_true, hs4_pc, hp, BitVec.add_assoc, ← BitVec.ofNat_add]
          rfl
        have hres_f : isValidGenesisBool m a = false := by
          rw [isValidGenesisBool_eq]; exact decide_eq_false (fun h => by omega)
        obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl,
          hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
          tail_eval e m a himg hmk htb hfit_out hdataApart hlod s5 false
            hs5_run hs5_pc hs5_mem hs5_sp
            (by rw [hs5_reg 2#5]; exact hs4_x2)
            (by rw [hs5_reg 5#5]; exact hs4_x5)
            hcanW_out
            (fun k hk1 hk2 => by
              change s5.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
              rw [hs5_reg (BitVec.ofNat 5 k)]; exact hs4_saved k hk1 hk2)
            (by change s5.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18); rw [hs5_reg 18#5]; exact hs4_x18)
            (by rw [hs5_reg 30#5]; exact hs4_x30)
        have hwalk : DWalk e.prog e.mkEvent 0 e.state f
            (e.mkEvent iLdrGt e.state :: e.mkEvent iLdrMgt s1 :: e.mkEvent iMov0Fail s2 ::
             e.mkEvent iCmpGt s3 :: e.mkEvent imBccTail s4 :: evs_tl) := by
          apply dwalk_step_nc hrun0 hf0 rfl rfl; rw [← hs1]
          apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
          apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
          apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
          apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
          exact hwalk_tl
        refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
        · simp [fullAccesses, hlt, hev0, hev1, hev2, hev3, hev4, hacc_tl]
        · simp [fullSteps, hlt, hlen_tl]
        · change calls e ([e.mkEvent iLdrGt e.state, e.mkEvent iLdrMgt s1, e.mkEvent iMov0Fail s2,
              e.mkEvent iCmpGt s3, e.mkEvent imBccTail s4] ++ evs_tl) = []
          rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4]
        · change stackUse e ([e.mkEvent iLdrGt e.state, e.mkEvent iLdrMgt s1, e.mkEvent iMov0Fail s2,
              e.mkEvent iCmpGt s3, e.mkEvent imBccTail s4] ++ evs_tl) = 0
          rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4]))]
          exact hstack_tl
        · rw [hres_f]; exact hf_mem
      · have hbcc_f : (!s4.pstate.c) = false := by
          rw [hs4_c, show decide (minGenesisTime m a ≤ genesisTime m a) = true from decide_eq_true (by omega)]; rfl
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
          rw [hs5_pc_raw, hbcc_f]; simp only [Bool.false_eq_true, ite_false, hs4_pc]; exact pc_step e.base 4
        -- 5: movz x16, #0x128
        have hf5 : e.prog.fetchMem s5.mem s5.pc = some imMovzOff := by
          rw [hs5_mem, hs5_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 5 (by simp [presetWords_size])]
          simpa [presetWords] using dec_m5
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imMovzOff s5 := ⟨_, rfl⟩
        have hs6_st := step_movz e.prog s5 16#5 (by decide) 0x128#16
        rw [← hs6] at hs6_st
        obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x16_raw, hs6_reg⟩ := hs6_st
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base 5
        have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
        have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
        have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
        -- 6: movk x16, #0x8, lsl #16
        have hf6 : e.prog.fetchMem s6.mem s6.pc = some imMovk8 := by
          rw [hs6_mem, hs6_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 6 (by simp [presetWords_size])]
          simpa [presetWords] using dec_m6
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst imMovk8 s6 := ⟨_, rfl⟩
        have hs7_st := step_movk16 e.prog s6 16#5 (by decide) 0x8#16
        rw [← hs7] at hs7_st
        obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_x16_raw, hs7_reg⟩ := hs7_st
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc_raw, hs6_pc]; exact pc_step e.base 6
        have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
        have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
        have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
        have hs7_x16 : s7.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
          rw [hs7_x16_raw, hs6_x16_raw]; unfold validatorsOffset; decide
        -- 7: ldr x6, [x0, x16]
        have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
          rw [hs7_reg 0#5 (by decide), hs6_reg 0#5 (by decide), hs5_reg 0#5, hs4_x0]
        have hea7 : s7.readReg64 (.gpr 0#5) + s7.readReg64 (.gpr 16#5) = addr (a.state + validatorsOffset .mainnet) := by
          rw [hs7_x0, hs7_x16]
          exact addr_add_nat _ _ (by unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega)
        have hf7 : e.prog.fetchMem s7.mem s7.pc = some imLdrPtr := by
          rw [hs7_mem, hs7_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 7 (by simp [presetWords_size])]
          simpa [presetWords] using dec_m7
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst imLdrPtr s7 := ⟨_, rfl⟩
        have hs8_st := step_ldr_reg e.prog s7 6#5 0#5 16#5 (by decide)
          (addr (a.state + validatorsOffset .mainnet)) hea7 (hs7_mem ▸ hp ▸ hcanR_ptr)
        rw [← hs8] at hs8_st
        obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x6_raw, hs8_reg⟩ := hs8_st
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base 7
        have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
        have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
        have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
        have hs8_x6 : s8.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
          rw [hs8_x6_raw, hs7_mem, read64_eq_ofNat_u64At e.state.mem m _ (hp ▸ hfit_ptr) hmem0]
          unfold validatorsPartOffset validatorsPartOffsetAt; rw [hp]
        -- 8: movz x16, #0x130
        have hf8 : e.prog.fetchMem s8.mem s8.pc = some imMovzCnt := by
          rw [hs8_mem, hs8_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 8 (by simp [presetWords_size])]
          simpa [presetWords] using dec_m8
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst imMovzCnt s8 := ⟨_, rfl⟩
        have hs9_st := step_movz e.prog s8 16#5 (by decide) 0x130#16
        rw [← hs9] at hs9_st
        obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_x16_raw, hs9_reg⟩ := hs9_st
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc_raw, hs8_pc]; exact pc_step e.base 8
        have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
        have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
        have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
        -- 9: movk x16, #0x8, lsl #16
        have hf9 : e.prog.fetchMem s9.mem s9.pc = some imMovk8 := by
          rw [hs9_mem, hs9_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 9 (by simp [presetWords_size])]
          simpa [presetWords] using dec_m9
        obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst imMovk8 s9 := ⟨_, rfl⟩
        have hs10_st := step_movk16 e.prog s9 16#5 (by decide) 0x8#16
        rw [← hs10] at hs10_st
        obtain ⟨hs10_pc_raw, hs10_mem_raw, hs10_run_raw, hs10_sp_raw, _, hs10_x16_raw, hs10_reg⟩ := hs10_st
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by rw [hs10_pc_raw, hs9_pc]; exact pc_step e.base 9
        have hs10_mem : s10.mem = e.state.mem := hs10_mem_raw.trans hs9_mem
        have hs10_run : s10.status = .Running := hs10_run_raw.trans hs9_run
        have hs10_sp : s10.sp = e.state.sp := hs10_sp_raw.trans hs9_sp
        have hs10_x16 : s10.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
          rw [hs10_x16_raw, hs9_x16_raw]; unfold validatorsCountOffset validatorsOffset; decide
        -- 10: ldr x7, [x0, x16]
        have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.state := by
          rw [hs10_reg 0#5 (by decide), hs9_reg 0#5 (by decide), hs8_reg 0#5 (by decide), hs7_x0]
        have hea10 : s10.readReg64 (.gpr 0#5) + s10.readReg64 (.gpr 16#5) = addr (a.state + validatorsCountOffset .mainnet) := by
          rw [hs10_x0, hs10_x16]
          exact addr_add_nat _ _ (by unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega)
        have hf10 : e.prog.fetchMem s10.mem s10.pc = some imLdrCnt := by
          rw [hs10_mem, hs10_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 10 (by simp [presetWords_size])]
          simpa [presetWords] using dec_m10
        obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst imLdrCnt s10 := ⟨_, rfl⟩
        have hs11_st := step_ldr_reg e.prog s10 7#5 0#5 16#5 (by decide)
          (addr (a.state + validatorsCountOffset .mainnet)) hea10 (hs10_mem ▸ hp ▸ hcanR_cnt)
        rw [← hs11] at hs11_st
        obtain ⟨hs11_pc_raw, hs11_mem_raw, hs11_run_raw, hs11_sp_raw, _, hs11_x7_raw, hs11_reg⟩ := hs11_st
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [hs11_pc_raw, hs10_pc]; exact pc_step e.base 10
        have hs11_mem : s11.mem = e.state.mem := hs11_mem_raw.trans hs10_mem
        have hs11_run : s11.status = .Running := hs11_run_raw.trans hs10_run
        have hs11_sp : s11.sp = e.state.sp := hs11_sp_raw.trans hs10_sp
        have hs11_x7 : s11.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs11_x7_raw, hs10_mem, read64_eq_ofNat_u64At e.state.mem m _ (hp ▸ hfit_cnt) hmem0]
          unfold validatorsCount validatorsCountAt; rw [hp]
        -- 11: add x6, x0, x6
        have hf11 : e.prog.fetchMem s11.mem s11.pc = some iAddBase := by
          rw [hs11_mem, hs11_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 11 (by simp [presetWords_size])]
          simpa [presetWords] using dec_m11
        obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst iAddBase s11 := ⟨_, rfl⟩
        have hs12_st := step_add_shift e.prog s11 6#5 0#5 6#5 (by decide)
        rw [← hs12] at hs12_st
        obtain ⟨hs12_pc_raw, hs12_mem_raw, hs12_run_raw, hs12_sp_raw, _, hs12_x6_raw, hs12_reg⟩ := hs12_st
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [hs12_pc_raw, hs11_pc]; exact pc_step e.base 11
        have hs12_mem : s12.mem = e.state.mem := hs12_mem_raw.trans hs11_mem
        have hs12_run : s12.status = .Running := hs12_run_raw.trans hs11_run
        have hs12_sp : s12.sp = e.state.sp := hs12_sp_raw.trans hs11_sp
        have hs12_x6 : s12.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
          rw [hs12_x6_raw, hs11_reg 0#5 (by decide), hs10_x0,
            hs11_reg 6#5 (by decide), hs10_reg 6#5 (by decide), hs9_reg 6#5 (by decide), hs8_x6]
          unfold addr; rw [← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]
        -- 12: movz x8, #0
        have hf12 : e.prog.fetchMem s12.mem s12.pc = some iMov0Acc := by
          rw [hs12_mem, hs12_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hlod 12 (by simp [presetWords_size])]
          simpa [presetWords] using dec_m12
        obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst iMov0Acc s12 := ⟨_, rfl⟩
        have hs13_st := step_movz e.prog s12 8#5 (by decide) 0#16
        rw [← hs13] at hs13_st
        obtain ⟨hs13_pc_raw, hs13_mem_raw, hs13_run_raw, hs13_sp_raw, _, hs13_x8_raw, hs13_reg⟩ := hs13_st
        have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
          rw [hs13_pc_raw, hs12_pc, hp]; exact pc_step e.base 12
        have hs13_mem : s13.mem = e.state.mem := hs13_mem_raw.trans hs12_mem
        have hs13_run : s13.status = .Running := hs13_run_raw.trans hs12_run
        have hs13_sp : s13.sp = e.state.sp := hs13_sp_raw.trans hs12_sp
        have hreg13_kept : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 → r ≠ 16#5 →
            s13.readReg64 (.gpr r) = s4.readReg64 (.gpr r) := by
          intro r h0 h6 h7 h8 h16
          rw [hs13_reg r h8, hs12_reg r h6, hs11_reg r h7, hs10_reg r h16, hs9_reg r h16,
            hs8_reg r h6, hs7_reg r h16, hs6_reg r h16, hs5_reg r]
        have hs13_x1 : s13.readReg64 (.gpr 1#5) = addr a.config :=
          (hreg13_kept 1#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x1
        have hs13_x2 : s13.readReg64 (.gpr 2#5) = addr a.out :=
          (hreg13_kept 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x2
        have hs13_x6 : s13.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
          rw [hs13_reg 6#5 (by decide), hs12_x6]
        have hs13_x7 : s13.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs13_reg 7#5 (by decide), hs12_reg 7#5 (by decide), hs11_x7]
        have hs13_x8 : s13.readReg64 (.gpr 8#5) = BitVec.ofNat 64 0 := by rw [hs13_x8_raw]; rfl
        have hs13_saved : ∀ k, 19 ≤ k → k ≤ 29 → s13.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have h0 : BitVec.ofNat 5 k ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
          have h6 : BitVec.ofNat 5 k ≠ 6#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
          have h7 : BitVec.ofNat 5 k ≠ 7#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
          have h8 : BitVec.ofNat 5 k ≠ 8#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
          have h16 : BitVec.ofNat 5 k ≠ 16#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
          exact (hreg13_kept _ h0 h6 h7 h8 h16).trans (hs4_saved k hk1 hk2)
        have hs13_x18 : s13.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
          (hreg13_kept 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x18
        have hs13_x30 : s13.readReg64 (.gpr 30#5) = ret e :=
          (hreg13_kept 30#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x30
        have hvcnt_bound : 0 + validatorsCount m a < 2 ^ 64 := by
          unfold Fits at hfit_part; unfold validatorMemBytes at hfit_part; omega
        obtain ⟨f, evs_lp, hwalk_lp, hacc_lp, hlen_lp, hcalls_lp, hstack_lp,
          hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
          loop_eval e m a himg hmk htb hmem0 hfit_cfg hfit_part hfit_out hcanR_mcnt hcanR_part
            hcanW_out hdataApart hlod (validatorsCount m a) 0 0 s13
            (Nat.zero_add _) hvcnt_bound (Nat.le_of_eq (Nat.zero_add _))
            hs13_run hs13_pc hs13_mem hs13_sp hs13_x1 hs13_x2 hs13_x6 hs13_x7 hs13_x8
            hs13_saved hs13_x18 hs13_x30
        have hev5 : e.mkEvent imMovzOff s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
        have hev6 : e.mkEvent imMovk8 s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs6_sp]
        have hev7 : e.mkEvent imLdrPtr s7 = ⟨s7.pc, e.state.sp, [⟨false, addr (a.state + validatorsOffset .mainnet), 8⟩], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]; rw [hs7_sp, BitVec.shiftLeft_zero, hea7]
        have hev8 : e.mkEvent imMovzCnt s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
        have hev9 : e.mkEvent imMovk8 s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs9_sp]
        have hev10 : e.mkEvent imLdrCnt s10 = ⟨s10.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset .mainnet), 8⟩], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]; rw [hs10_sp, BitVec.shiftLeft_zero, hea10]
        have hev11 : e.mkEvent iAddBase s11 = ⟨s11.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs11_sp]
        have hev12 : e.mkEvent iMov0Acc s12 = ⟨s12.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs12_sp]
        have hres_eq : decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a 0 (validatorsCount m a) 0) =
            isValidGenesisBool m a := by
          rw [isValidGenesisBool_eq]; have hge : minGenesisTime m a ≤ genesisTime m a := by omega
          simp [hge, countActive]
        have hwalk : DWalk e.prog e.mkEvent 0 e.state f
            (e.mkEvent iLdrGt e.state :: e.mkEvent iLdrMgt s1 :: e.mkEvent iMov0Fail s2 ::
             e.mkEvent iCmpGt s3 :: e.mkEvent imBccTail s4 :: e.mkEvent imMovzOff s5 ::
             e.mkEvent imMovk8 s6 :: e.mkEvent imLdrPtr s7 :: e.mkEvent imMovzCnt s8 ::
             e.mkEvent imMovk8 s9 :: e.mkEvent imLdrCnt s10 :: e.mkEvent iAddBase s11 ::
             e.mkEvent iMov0Acc s12 :: evs_lp) := by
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
          apply dwalk_step_nc hs10_run hf10 rfl rfl; rw [← hs11]
          apply dwalk_step_nc hs11_run hf11 rfl rfl; rw [← hs12]
          apply dwalk_step_nc hs12_run hf12 rfl rfl; rw [← hs13]
          exact hwalk_lp
        refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
        · simp [fullAccesses, hlt, hp, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hacc_lp]
        · simp only [List.length_cons, fullSteps, hlt, hp, loopBase, hlen_lp, ite_false]; omega
        · change calls e ([e.mkEvent iLdrGt e.state, e.mkEvent iLdrMgt s1, e.mkEvent iMov0Fail s2,
              e.mkEvent iCmpGt s3, e.mkEvent imBccTail s4, e.mkEvent imMovzOff s5,
              e.mkEvent imMovk8 s6, e.mkEvent imLdrPtr s7, e.mkEvent imMovzCnt s8,
              e.mkEvent imMovk8 s9, e.mkEvent imLdrCnt s10, e.mkEvent iAddBase s11,
              e.mkEvent iMov0Acc s12] ++ evs_lp) = []
          rw [calls_append, hcalls_lp, List.append_nil]
          simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12]
        · change stackUse e ([e.mkEvent iLdrGt e.state, e.mkEvent iLdrMgt s1, e.mkEvent iMov0Fail s2,
              e.mkEvent iCmpGt s3, e.mkEvent imBccTail s4, e.mkEvent imMovzOff s5,
              e.mkEvent imMovk8 s6, e.mkEvent imLdrPtr s7, e.mkEvent imMovzCnt s8,
              e.mkEvent imMovk8 s9, e.mkEvent imLdrCnt s10, e.mkEvent iAddBase s11,
              e.mkEvent iMov0Acc s12] ++ evs_lp) = 0
          rw [stackUse_append e _ evs_lp (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12]))]
          exact hstack_lp
        · rw [← hres_eq]; exact hf_mem
    · -- Minimal
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some inBccTail := by
        rw [hs4_mem, hs4_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 4 (by simp [presetWords_size])]
        simpa [presetWords] using dec_n4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst inBccTail s4 := ⟨_, rfl⟩
      have hs5_st := step_b_cc e.prog s4 0x44#64
      rw [← hs5] at hs5_st
      obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_reg⟩ := hs5_st
      have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
      have hev4 : e.mkEvent inBccTail s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
      by_cases hlt : genesisTime m a < minGenesisTime m a
      · have hbcc_t : (!s4.pstate.c) = true := by
          rw [hs4_c, show decide (minGenesisTime m a ≤ genesisTime m a) = false from decide_eq_false (by omega)]; rfl
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (loopBase a.preset + 12)) := by
          rw [hs5_pc_raw, hbcc_t]; simp only [ite_true, hs4_pc, hp, BitVec.add_assoc, ← BitVec.ofNat_add]
          rfl
        have hres_f : isValidGenesisBool m a = false := by
          rw [isValidGenesisBool_eq]; exact decide_eq_false (fun h => by omega)
        obtain ⟨f, evs_tl, hwalk_tl, hlen_tl, hacc_tl, hcalls_tl, hstack_tl,
          hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
          tail_eval e m a himg hmk htb hfit_out hdataApart hlod s5 false
            hs5_run hs5_pc hs5_mem hs5_sp
            (by rw [hs5_reg 2#5]; exact hs4_x2)
            (by rw [hs5_reg 5#5]; exact hs4_x5)
            hcanW_out
            (fun k hk1 hk2 => by
              change s5.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
              rw [hs5_reg (BitVec.ofNat 5 k)]; exact hs4_saved k hk1 hk2)
            (by change s5.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18); rw [hs5_reg 18#5]; exact hs4_x18)
            (by rw [hs5_reg 30#5]; exact hs4_x30)
        have hwalk : DWalk e.prog e.mkEvent 0 e.state f
            (e.mkEvent iLdrGt e.state :: e.mkEvent iLdrMgt s1 :: e.mkEvent iMov0Fail s2 ::
             e.mkEvent iCmpGt s3 :: e.mkEvent inBccTail s4 :: evs_tl) := by
          apply dwalk_step_nc hrun0 hf0 rfl rfl; rw [← hs1]
          apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
          apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
          apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
          apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
          exact hwalk_tl
        refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
        · simp [fullAccesses, hlt, hev0, hev1, hev2, hev3, hev4, hacc_tl]
        · simp [fullSteps, hlt, hlen_tl]
        · change calls e ([e.mkEvent iLdrGt e.state, e.mkEvent iLdrMgt s1, e.mkEvent iMov0Fail s2,
              e.mkEvent iCmpGt s3, e.mkEvent inBccTail s4] ++ evs_tl) = []
          rw [calls_append, hcalls_tl, List.append_nil]; simp [calls, hev0, hev1, hev2, hev3, hev4]
        · change stackUse e ([e.mkEvent iLdrGt e.state, e.mkEvent iLdrMgt s1, e.mkEvent iMov0Fail s2,
              e.mkEvent iCmpGt s3, e.mkEvent inBccTail s4] ++ evs_tl) = 0
          rw [stackUse_append e _ evs_tl (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4]))]
          exact hstack_tl
        · rw [hres_f]; exact hf_mem
      · have hbcc_f : (!s4.pstate.c) = false := by
          rw [hs4_c, show decide (minGenesisTime m a ≤ genesisTime m a) = true from decide_eq_true (by omega)]; rfl
        have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
          rw [hs5_pc_raw, hbcc_f]; simp only [Bool.false_eq_true, ite_false, hs4_pc]; exact pc_step e.base 4
        -- 5: ldr x6, [x0, #0x1128]
        have hea5 : s5.readReg64 (.gpr 0#5) + 0x1128#64 = addr (a.state + validatorsOffset .minimal) := by
          rw [hs5_reg 0#5, hs4_x0, show (0x1128#64 : BitVec 64) = BitVec.ofNat 64 (validatorsOffset .minimal) from rfl]
          exact addr_add_nat _ _ (by unfold Fits at hfit_ptr; rw [hp] at hfit_ptr; omega)
        have hf5 : e.prog.fetchMem s5.mem s5.pc = some inLdrPtr := by
          rw [hs5_mem, hs5_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 5 (by simp [presetWords_size])]
          simpa [presetWords] using dec_n5
        obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst inLdrPtr s5 := ⟨_, rfl⟩
        have hs6_st := step_ldr_off e.prog s5 6#5 0#5 (by decide) 0x1128#64
          (addr (a.state + validatorsOffset .minimal)) hea5 (hs5_mem ▸ hp ▸ hcanR_ptr)
        rw [← hs6] at hs6_st
        obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x6_raw, hs6_reg⟩ := hs6_st
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base 5
        have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
        have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
        have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
        have hs6_x6 : s6.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
          rw [hs6_x6_raw, hs5_mem, read64_eq_ofNat_u64At e.state.mem m _ (hp ▸ hfit_ptr) hmem0]
          unfold validatorsPartOffset validatorsPartOffsetAt; rw [hp]
        -- 6: ldr x7, [x0, #0x1130]
        have hea6 : s6.readReg64 (.gpr 0#5) + 0x1130#64 = addr (a.state + validatorsCountOffset .minimal) := by
          rw [hs6_reg 0#5 (by decide), hs5_reg 0#5, hs4_x0,
            show (0x1130#64 : BitVec 64) = BitVec.ofNat 64 (validatorsCountOffset .minimal) from rfl]
          exact addr_add_nat _ _ (by unfold Fits at hfit_cnt; rw [hp] at hfit_cnt; omega)
        have hf6 : e.prog.fetchMem s6.mem s6.pc = some inLdrCnt := by
          rw [hs6_mem, hs6_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 6 (by simp [presetWords_size])]
          simpa [presetWords] using dec_n6
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst inLdrCnt s6 := ⟨_, rfl⟩
        have hs7_st := step_ldr_off e.prog s6 7#5 0#5 (by decide) 0x1130#64
          (addr (a.state + validatorsCountOffset .minimal)) hea6 (hs6_mem ▸ hp ▸ hcanR_cnt)
        rw [← hs7] at hs7_st
        obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_x7_raw, hs7_reg⟩ := hs7_st
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc_raw, hs6_pc]; exact pc_step e.base 6
        have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
        have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
        have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
        have hs7_x7 : s7.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs7_x7_raw, hs6_mem, read64_eq_ofNat_u64At e.state.mem m _ (hp ▸ hfit_cnt) hmem0]
          unfold validatorsCount validatorsCountAt; rw [hp]
        -- 7: add x6, x0, x6
        have hf7 : e.prog.fetchMem s7.mem s7.pc = some iAddBase := by
          rw [hs7_mem, hs7_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 7 (by simp [presetWords_size])]
          simpa [presetWords] using dec_n7
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iAddBase s7 := ⟨_, rfl⟩
        have hs8_st := step_add_shift e.prog s7 6#5 0#5 6#5 (by decide)
        rw [← hs8] at hs8_st
        obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x6_raw, hs8_reg⟩ := hs8_st
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base 7
        have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
        have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
        have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
        have hs8_x6 : s8.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
          rw [hs8_x6_raw, hs7_reg 0#5 (by decide), hs6_reg 0#5 (by decide), hs5_reg 0#5, hs4_x0,
            hs7_reg 6#5 (by decide), hs6_x6]
          unfold addr; rw [← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]
        -- 8: movz x8, #0
        have hf8 : e.prog.fetchMem s8.mem s8.pc = some iMov0Acc := by
          rw [hs8_mem, hs8_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hlod 8 (by simp [presetWords_size])]
          simpa [presetWords] using dec_n8
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iMov0Acc s8 := ⟨_, rfl⟩
        have hs9_st := step_movz e.prog s8 8#5 (by decide) 0#16
        rw [← hs9] at hs9_st
        obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_x8_raw, hs9_reg⟩ := hs9_st
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * loopBase a.preset) := by
          rw [hs9_pc_raw, hs8_pc, hp]; exact pc_step e.base 8
        have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
        have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
        have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
        have hreg9_kept : ∀ r : BitVec 5, r ≠ 6#5 → r ≠ 7#5 → r ≠ 8#5 →
            s9.readReg64 (.gpr r) = s4.readReg64 (.gpr r) := by
          intro r h6 h7 h8
          rw [hs9_reg r h8, hs8_reg r h6, hs7_reg r h7, hs6_reg r h6, hs5_reg r]
        have hs9_x1 : s9.readReg64 (.gpr 1#5) = addr a.config :=
          (hreg9_kept 1#5 (by decide) (by decide) (by decide)).trans hs4_x1
        have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.out :=
          (hreg9_kept 2#5 (by decide) (by decide) (by decide)).trans hs4_x2
        have hs9_x6 : s9.readReg64 (.gpr 6#5) = addr (a.state + validatorsPartOffset m a + validatorMemBytes * 0) := by
          rw [hs9_reg 6#5 (by decide), hs8_x6]
        have hs9_x7 : s9.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (validatorsCount m a) := by
          rw [hs9_reg 7#5 (by decide), hs8_reg 7#5 (by decide), hs7_x7]
        have hs9_x8 : s9.readReg64 (.gpr 8#5) = BitVec.ofNat 64 0 := by rw [hs9_x8_raw]; rfl
        have hs9_saved : ∀ k, 19 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have h6 : BitVec.ofNat 5 k ≠ 6#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
          have h7 : BitVec.ofNat 5 k ≠ 7#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
          have h8 : BitVec.ofNat 5 k ≠ 8#5 := by intro h; have := congrArg BitVec.toNat h; revert this; simp; omega
          exact (hreg9_kept _ h6 h7 h8).trans (hs4_saved k hk1 hk2)
        have hs9_x18 : s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
          (hreg9_kept 18#5 (by decide) (by decide) (by decide)).trans hs4_x18
        have hs9_x30 : s9.readReg64 (.gpr 30#5) = ret e :=
          (hreg9_kept 30#5 (by decide) (by decide) (by decide)).trans hs4_x30
        have hvcnt_bound : 0 + validatorsCount m a < 2 ^ 64 := by
          unfold Fits at hfit_part; unfold validatorMemBytes at hfit_part; omega
        obtain ⟨f, evs_lp, hwalk_lp, hacc_lp, hlen_lp, hcalls_lp, hstack_lp,
          hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ :=
          loop_eval e m a himg hmk htb hmem0 hfit_cfg hfit_part hfit_out hcanR_mcnt hcanR_part
            hcanW_out hdataApart hlod (validatorsCount m a) 0 0 s9
            (Nat.zero_add _) hvcnt_bound (Nat.le_of_eq (Nat.zero_add _))
            hs9_run hs9_pc hs9_mem hs9_sp hs9_x1 hs9_x2 hs9_x6 hs9_x7 hs9_x8
            hs9_saved hs9_x18 hs9_x30
        have hev5 : e.mkEvent inLdrPtr s5 = ⟨s5.pc, e.state.sp, [⟨false, addr (a.state + validatorsOffset .minimal), 8⟩], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs5_sp, hea5]
        have hev6 : e.mkEvent inLdrCnt s6 = ⟨s6.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset .minimal), 8⟩], none⟩ := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs6_sp, hea6]
        have hev7 : e.mkEvent iAddBase s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
        have hev8 : e.mkEvent iMov0Acc s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
        have hres_eq : decide (minGenesisActiveValidatorCount m a ≤ countActiveRem m a 0 (validatorsCount m a) 0) =
            isValidGenesisBool m a := by
          rw [isValidGenesisBool_eq]; have hge : minGenesisTime m a ≤ genesisTime m a := by omega
          simp [hge, countActive]
        have hwalk : DWalk e.prog e.mkEvent 0 e.state f
            (e.mkEvent iLdrGt e.state :: e.mkEvent iLdrMgt s1 :: e.mkEvent iMov0Fail s2 ::
             e.mkEvent iCmpGt s3 :: e.mkEvent inBccTail s4 :: e.mkEvent inLdrPtr s5 ::
             e.mkEvent inLdrCnt s6 :: e.mkEvent iAddBase s7 :: e.mkEvent iMov0Acc s8 :: evs_lp) := by
          apply dwalk_step_nc hrun0 hf0 rfl rfl; rw [← hs1]
          apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
          apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
          apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
          apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
          apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
          apply dwalk_step_nc hs6_run hf6 rfl rfl; rw [← hs7]
          apply dwalk_step_nc hs7_run hf7 rfl rfl; rw [← hs8]
          apply dwalk_step_nc hs8_run hf8 rfl rfl; rw [← hs9]
          exact hwalk_lp
        refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
        · simp [fullAccesses, hlt, hp, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hacc_lp]
        · simp only [List.length_cons, fullSteps, hlt, hp, loopBase, hlen_lp, ite_false]; omega
        · change calls e ([e.mkEvent iLdrGt e.state, e.mkEvent iLdrMgt s1, e.mkEvent iMov0Fail s2,
              e.mkEvent iCmpGt s3, e.mkEvent inBccTail s4, e.mkEvent inLdrPtr s5,
              e.mkEvent inLdrCnt s6, e.mkEvent iAddBase s7, e.mkEvent iMov0Acc s8] ++ evs_lp) = []
          rw [calls_append, hcalls_lp, List.append_nil]
          simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
        · change stackUse e ([e.mkEvent iLdrGt e.state, e.mkEvent iLdrMgt s1, e.mkEvent iMov0Fail s2,
              e.mkEvent iCmpGt s3, e.mkEvent inBccTail s4, e.mkEvent inLdrPtr s5,
              e.mkEvent inLdrCnt s6, e.mkEvent iAddBase s7, e.mkEvent iMov0Acc s8] ++ evs_lp) = 0
          rw [stackUse_append e _ evs_lp (stackUse_eq_zero_of_sp e _ (by simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]))]
          exact hstack_lp
        · rw [← hres_eq]; exact hf_mem
  obtain ⟨f, evs, hwalk, hacc_full, hlen_full, hcalls, hstack,
    hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩ := hpre
  have hst : (project e f evs).status = Status.OK := by
    simp only [project, hf_x0, Status.OK]; rfl
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    { result := by
        refine ⟨hst, ?_, ?_⟩
        · cases isValidGenesisBool m a <;> decide
        · change u64At (fun p => f.mem.read8 p) a.out = if isValidGenesisBool m a then 1 else 0
          have hmem_eq : (fun p => f.mem.read8 p) =
              (e.state.mem.write64 (addr a.out) (if isValidGenesisBool m a then 1#64 else 0#64)).read8 :=
            funext (fun p => by rw [hf_mem])
          rw [hmem_eq, readLE_write64 e.state.mem a.out _ hfit_out]
          cases isValidGenesisBool m a <;> decide
      writes := by
        intro p hp
        simp only [project, dataBytes, hacc_full, List.mem_filter, List.mem_flatMap,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
        unfold fullAccesses at hacc_in
        by_cases hlt : genesisTime m a < minGenesisTime m a
        · simp only [hlt, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
          rcases hacc_in with rfl | rfl | rfl
          · simp at hacc_w
          · simp at hacc_w
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (within_of_add hfit_out hj)
        · simp only [hlt, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
          rcases hacc_in with ((rfl | rfl | rfl | rfl) | hlp) | (rfl | rfl)
          · simp at hacc_w
          · simp at hacc_w
          · simp at hacc_w
          · simp at hacc_w
          · have hwf := loopAccesses_writes_empty m a (validatorsCount m a) 0 acc hlp; simp [hwf] at hacc_w
          · simp at hacc_w
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            exact Or.inl (within_of_add hfit_out hj)
      reads := by
        intro p hp
        simp only [project, dataBytes, hacc_full, List.mem_filter, List.mem_flatMap,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
        unfold fullAccesses at hacc_in
        by_cases hlt : genesisTime m a < minGenesisTime m a
        · simp only [hlt, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
          rcases hacc_in with rfl | rfl | rfl
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            rw [addr_add_nat _ j (by unfold Fits at hfit_gt; omega)]
            exact Or.inl (Or.inl (within_state_field a hstate_fit _ (genesis_time_fits a.preset) j hj))
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            rw [addr_add_nat _ j (by unfold Fits at hfit_mgt; omega)]
            exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_time_fits j hj)))
          · simp at hacc_r
        · simp only [hlt, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
          rcases hacc_in with ((rfl | rfl | rfl | rfl) | hlp) | (rfl | rfl)
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            rw [addr_add_nat _ j (by unfold Fits at hfit_gt; omega)]
            exact Or.inl (Or.inl (within_state_field a hstate_fit _ (genesis_time_fits a.preset) j hj))
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            rw [addr_add_nat _ j (by unfold Fits at hfit_mgt; omega)]
            exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_time_fits j hj)))
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            rw [addr_add_nat _ j (by unfold Fits at hfit_ptr; omega)]
            exact Or.inl (Or.inl (within_state_field a hstate_fit _ (validators_offset_fits a.preset) j hj))
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            rw [addr_add_nat _ j (by unfold Fits at hfit_cnt; omega)]
            exact Or.inl (Or.inl (within_state_field a hstate_fit _ (validators_count_offset_fits a.preset) j hj))
          · exact Or.inl (loopAccesses_reads_subset m a (validatorsCount m a) 0 acc (by omega) hfit_part hlp p hp_acc)
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
            rcases hp_acc with ⟨j, hj, rfl⟩
            rw [addr_add_nat _ j (by unfold Fits at hfit_mcnt; omega)]
            exact Or.inl (Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_active_cnt_fits j hj)))
          · simp at hacc_r
      unchanged := fun p hnw _ _ => by
        change f.mem.read8 p = m p
        rw [hf_mem, read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hmem0 p]
      rollback := fun hnz _ => absurd hst hnz
      noFailedEffects := fun hnz => absurd hst hnz
      calls := by simp [project, hcalls]
      effects := rfl
      stack := by simp [project, hstack, spec, IsValidGenesisState.spec]
      steps := by simp only [project, hlen_full]; exact fullSteps_le m a }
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
  obtain ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, _⟩ := hent1
  have hgt_eq : genesisTime m₁ a = genesisTime m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (genesis_time_fits a.preset) j hj)) id
  have hmgt_eq : minGenesisTime m₁ a = minGenesisTime m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_config_field a hfit_cfg _ min_genesis_time_fits j hj))) id
  have hpo_eq : validatorsPartOffset m₁ a = validatorsPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (validators_offset_fits a.preset) j hj)) id
  have hvc_eq : validatorsCount m₁ a = validatorsCount m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inl (within_state_field a hfit_st _ (validators_count_offset_fits a.preset) j hj)) id
  have hv_act_eq : ∀ idx < validatorsCount m₁ a,
      validatorActivationEpoch m₁ a idx = validatorActivationEpoch m₂ a idx := by
    intro idx hi
    unfold validatorActivationEpoch validatorActivationEpochAt validatorAddrAt
    rw [show validatorsPartOffsetAt a.preset m₂ a.state = validatorsPartOffsetAt a.preset m₁ a.state from hpo_eq.symm]
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_validator_field m₁ a hfit_part hi validatorActivationEpochOffset
      (by unfold validatorActivationEpochOffset validatorMemBytes; omega) j hj
    exact hmem_agree _ (Or.inr (Or.inl hw)) id
  have hv_ex_eq : ∀ idx < validatorsCount m₁ a,
      validatorExitEpoch m₁ a idx = validatorExitEpoch m₂ a idx := by
    intro idx hi
    unfold validatorExitEpoch validatorExitEpochAt validatorAddrAt
    rw [show validatorsPartOffsetAt a.preset m₂ a.state = validatorsPartOffsetAt a.preset m₁ a.state from hpo_eq.symm]
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_validator_field m₁ a hfit_part hi validatorExitEpochOffset
      (by unfold validatorExitEpochOffset validatorMemBytes; omega) j hj
    exact hmem_agree _ (Or.inr (Or.inl hw)) id
  have hloop_acc_eq : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopAccesses]
    | succ rem ih =>
      intro idx hsum
      have hva : validatorAddr m₁ a idx = validatorAddr m₂ a idx := by
        unfold validatorAddr validatorAddrAt
        rw [show validatorsPartOffsetAt a.preset m₁ a.state = validatorsPartOffsetAt a.preset m₂ a.state from hpo_eq]
      dsimp only [loopAccesses]
      rw [hva, ih (idx + 1) (by omega)]
  have hloop_stp_eq : ∀ rem idx, idx + rem = validatorsCount m₁ a →
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; simp [loopSteps]
    | succ rem ih =>
      intro idx hsum
      have hi : idx < validatorsCount m₁ a := by omega
      dsimp only [loopSteps]
      rw [hv_act_eq idx hi, hv_ex_eq idx hi, ih (idx + 1) (by omega)]
  have hfull_acc_eq : fullAccesses m₁ a = fullAccesses m₂ a := by
    unfold fullAccesses
    by_cases hlt : genesisTime m₁ a < minGenesisTime m₁ a
    · have hlt2 : genesisTime m₂ a < minGenesisTime m₂ a := by rw [← hgt_eq, ← hmgt_eq]; exact hlt
      simp only [hlt, hlt2, ite_true]
    · have hlt2 : ¬(genesisTime m₂ a < minGenesisTime m₂ a) := by rw [← hgt_eq, ← hmgt_eq]; exact hlt
      simp only [hlt, hlt2, ite_false, ← hvc_eq, hloop_acc_eq (validatorsCount m₁ a) 0 (by omega)]
  have hfull_stp_eq : fullSteps m₁ a = fullSteps m₂ a := by
    unfold fullSteps
    by_cases hlt : genesisTime m₁ a < minGenesisTime m₁ a
    · have hlt2 : genesisTime m₂ a < minGenesisTime m₂ a := by rw [← hgt_eq, ← hmgt_eq]; exact hlt
      simp only [hlt, hlt2, ite_true]
    · have hlt2 : ¬(genesisTime m₂ a < minGenesisTime m₂ a) := by rw [← hgt_eq, ← hmgt_eq]; exact hlt
      simp only [hlt, hlt2, ite_false, ← hvc_eq, hloop_stp_eq (validatorsCount m₁ a) 0 (by omega)]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hfull_acc_eq]
  have hreads : (project e₁ f₁' evs1).reads = (project e₂ f₂' evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (project e₁ f₁' evs1).writes = (project e₂ f₂' evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (project e₁ f₁' evs1).calls = (project e₂ f₂' evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁' evs1).steps = (project e₂ f₂' evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, hfull_stp_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
         (0x110000 ≤ p.toNat ∧ p.toNat < 0x110000 + 1928) ∨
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
      textBytes := 96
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
    have hlen : nvProg.code.length = 96 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi96 : i < 96 := by rwa [hlen] at hi
    have hbase_nat : base.toNat = 0x400000 := rfl
    have hlt_i : i < 2 ^ 64 := by omega
    have hlt_sum : 0x400000 + i < 2 ^ 64 := by omega
    have hlo : 0x400000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat := by
      change 0x400000 ≤ (base + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hhi : (nvProg.base + BitVec.ofNat 64 i).toNat < 0x400060 := by
      change (base + BitVec.ofNat 64 i).toNat < 0x400060
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_sum]; omega
    have hnot : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
        (0x110000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x110000 + 1928) ∨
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
    have hlen_nv : nvProg.code.length = 96 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    refine codeLoaded_write64_outside hBaseLoad rfl hlen_nv
      (0x100000 + validatorsOffset .minimal) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))
      (by unfold Fits; decide) ?_
    intro p hp hw
    change 0x101128 ≤ p.toNat ∧ p.toNat < 0x101130 at hp
    change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400060 at hw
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
        unfold validatorsCountOffset validatorsOffset addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x100000 + (0x1128 + 8) + j < 2 ^ 64)]
        omega
      have hcond : (0x100000 ≤ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat ∧
            (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat < 0x101be8) ∨
          (0x110000 ≤ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat ∧
            (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat < 0x110000 + 1928) ∨
          (0x200000 ≤ (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat ∧
            (addr (0x100000 + validatorsCountOffset .minimal + j)).toNat < 0x200008) := Or.inl hin
      have hcell : nvBaseMem.cells (addr (0x100000 + validatorsCountOffset .minimal + j)) = some (some Perm.rw, 0#8) := by
        dsimp only [nvBaseMem]; simp only [hcond, ite_true]
      simp [Arm64.Memory.read8, hcell]
    have hread0 : ∀ j < 8, nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + j)) = 0#8 := by
      intro j hj
      have hnot : ¬Within (0x100000 + validatorsOffset .minimal) 8 (addr (0x100000 + validatorsCountOffset .minimal + j)) := by
        unfold Within validatorsCountOffset validatorsOffset addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x100000 + (0x1128 + 8) + j < 2 ^ 64)]
        dsimp only; omega
      change (nvBaseMem.write64 (addr (0x100000 + validatorsOffset .minimal)) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))).read8
          (addr (0x100000 + validatorsCountOffset .minimal + j)) = 0#8
      rw [read8_write64_outside nvBaseMem (0x100000 + validatorsOffset .minimal)
        (by unfold Fits; decide) _ _ hnot]
      exact hbase0 j hj
    have hb0 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal)) = 0#8 := by
      have h := hread0 0 (by omega); simpa only [Nat.add_zero] using h
    have hb1 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 1)) = 0#8 := hread0 1 (by omega)
    have hb2 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 2)) = 0#8 := hread0 2 (by omega)
    have hb3 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 3)) = 0#8 := hread0 3 (by omega)
    have hb4 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 4)) = 0#8 := hread0 4 (by omega)
    have hb5 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 5)) = 0#8 := hread0 5 (by omega)
    have hb6 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 6)) = 0#8 := hread0 6 (by omega)
    have hb7 : nvMem.read8 (addr (0x100000 + validatorsCountOffset .minimal + 7)) = 0#8 := hread0 7 (by omega)
    change u64At (fun p => nvMem.read8 p) (0x100000 + validatorsCountOffset .minimal) = 0
    simp only [u64At, readLE, byteAt]
    rw [show 0x100000 + validatorsCountOffset .minimal + 1 + 1 = 0x100000 + validatorsCountOffset .minimal + 2 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 2 + 1 = 0x100000 + validatorsCountOffset .minimal + 3 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 3 + 1 = 0x100000 + validatorsCountOffset .minimal + 4 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 4 + 1 = 0x100000 + validatorsCountOffset .minimal + 5 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 5 + 1 = 0x100000 + validatorsCountOffset .minimal + 6 from rfl,
      show 0x100000 + validatorsCountOffset .minimal + 6 + 1 = 0x100000 + validatorsCountOffset .minimal + 7 from rfl]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    decide
  have hv : ⟨none, .minimal, some .phase0, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .phase0, 1⟩ := ⟨rfl, by decide, rfl, rfl⟩
  refine ⟨e, (fun p => nvMem.read8 p), a, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide,
      by decide, by unfold Fits; decide, by unfold Apart; decide, ?_, by unfold Apart; decide⟩
    · rw [hpart_val]; decide
    · rw [hpart_val]; decide
    · rw [hpart_val, hvcnt_val]; unfold Fits; dsimp only [a]; decide
    · rw [hpart_val, hvcnt_val]; unfold Apart; dsimp only [a]; decide
  · refine ⟨⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, himg⟩⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 96 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, IsValidGenesisState.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, IsValidGenesisState.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400060 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x110000 ≤ p.toNat ∧ p.toNat < 0x110000 + 1928) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by
            rcases hp with h1 | (h2 | h3)
            · left; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x1be8 at h1; omega
            · left; unfold Within at h2; rw [hpart_val, hvcnt_val] at h2; omega
            · right; left; unfold Within configSize at h3; omega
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

end Lantern.Proofs.ARM64.lantern_is_valid_genesis_state

namespace Lantern.ARM64.lantern_is_valid_genesis_state

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsValidGenesisState.Args :=
  Lantern.Proofs.ARM64.lantern_is_valid_genesis_state.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsValidGenesisState.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_valid_genesis_state.stepBound

theorem equal : Lantern.Reference.IsValidGenesisState.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_valid_genesis_state.equal

theorem publicTrace : Lantern.Reference.IsValidGenesisState.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_valid_genesis_state.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsValidGenesisState.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_valid_genesis_state.nonVacuity

end Lantern.ARM64.lantern_is_valid_genesis_state
