import LanternReference.GetBuilderBalanceAfterWithdrawals
import LanternModels.ARM64.lantern_get_builder_balance_after_withdrawalsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal equivalence proof (`spec.Equal`, `spec.PublicTrace`, `nonVacuity`) for
`lantern_get_builder_balance_after_withdrawals` on ARM64 (`Armv8.0-A`, AAPCS64)
across both `gloas` variants (`.mainnet` and `.minimal`, 0-call leaf).
-/
namespace Lantern.Proofs.ARM64.lantern_get_builder_balance_after_withdrawals

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_builder_balance_after_withdrawals
open Lantern.Reference
open Lantern.Reference.GetBuilderBalanceAfterWithdrawals
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBuilderBalanceAfterWithdrawals.spec
abbrev argsList := Lantern.Reference.GetBuilderBalanceAfterWithdrawals.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (match a.preset with | .mainnet => 23 | .minimal => 19) + 10 * withdrawalsCount m a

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

private theorem words0_size : words0.size = 36 := rfl
private theorem words1_size : words1.size = 32 := rfl

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = match p with | .mainnet => 36 | .minimal => 32 := by
  cases p <;> decide

theorem relocs_empty : relocations0 = [] ∧ relocations1 = [] := ⟨rfl, rfl⟩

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

@[reducible] private def iLdrBIdx    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)

-- Mainnet PartRef load (`words0` indices 1..6)
@[reducible] private def imMovzPtr   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc4f8#16 0
@[reducible] private def imMovk      : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x29#16 16
@[reducible] private def imLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc500#16 0
@[reducible] private def imLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal PartRef load (`words1` indices 1..2)
@[reducible] private def inLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x2978#64)
@[reducible] private def inLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 0#5) 0x2980#64)

-- Shared body (`bodyBase p + 0..28`)
@[reducible] private def iAddBase    : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 0#5) (.gpr 5#5) .LSL 0
@[reducible] private def iCmpIdx     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 6#5) .LSL 0
@[reducible] private def iBhsErrIdx  : Arm64.Instr := .bCond .CS 0x64#64
@[reducible] private def iMov60      : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 6#5) 0x60#16 0
@[reducible] private def iMadd       : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 5#5) (.gpr 4#5) (.gpr 6#5) (.gpr 5#5)
@[reducible] private def iOrrFlag    : Arm64.Instr := .logicalImm .W64 .ORR (.gpr 4#5) (.gpr 4#5) 0x0000010000000000#64
@[reducible] private def iLdrWdrCnt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 2#5) 0x10#64)
@[reducible] private def iAddWdrPtr  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 7#5) (.gpr 2#5) 0x18#12 false
@[reducible] private def iMovZeroSum : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 8#5) 0#16 0
@[reducible] private def iCbzLoop    : Arm64.Instr := .cbz .W64 false (.gpr 6#5) 0x28#64
@[reducible] private def iLdrWdrVal  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 7#5) 0x8#64)
@[reducible] private def iCmpVal     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 4#5) .LSL 0
@[reducible] private def iBneNext    : Arm64.Instr := .bCond .NE 0x10#64
@[reducible] private def iLdrWdrAmt  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 7#5) 0x28#64)
@[reducible] private def iAddsSum    : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0
@[reducible] private def iBcsErrOv   : Arm64.Instr := .bCond .CS 0x28#64
@[reducible] private def iAddWdrStep : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 7#5) (.gpr 7#5) 0x30#12 false
@[reducible] private def iSubRem     : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 6#5) (.gpr 6#5) 1#12 false
@[reducible] private def iBLoop      : Arm64.Instr := .b 0xffffffffffffffdc#64
@[reducible] private def iLdrBal     : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 5#5) 0x48#64)
@[reducible] private def iSubsBal    : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) .LSL 0
@[reducible] private def iCselSat    : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 9#5) (.gpr 9#5) .xzr .CS
@[reducible] private def iStrOut     : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 3#5) 0#64)
@[reducible] private def iMov0       : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet        : Arm64.Instr := .ret (.gpr 30#5)
@[reducible] private def iMov4       : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
@[reducible] private def iMov31      : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0x1f#16 0

private def bodyBase : Preset → Nat
  | .mainnet => 7
  | .minimal => 3

@[simp] private def bodyInstr (j : Nat) : Arm64.Instr :=
  match j with
  | 0 => iAddBase
  | 1 => iCmpIdx
  | 2 => iBhsErrIdx
  | 3 => iMov60
  | 4 => iMadd
  | 5 => iOrrFlag
  | 6 => iLdrWdrCnt
  | 7 => iAddWdrPtr
  | 8 => iMovZeroSum
  | 9 => iCbzLoop
  | 10 => iLdrWdrVal
  | 11 => iCmpVal
  | 12 => iBneNext
  | 13 => iLdrWdrAmt
  | 14 => iAddsSum
  | 15 => iBcsErrOv
  | 16 => iAddWdrStep
  | 17 => iSubRem
  | 18 => iBLoop
  | 19 => iLdrBal
  | 20 => iSubsBal
  | 21 => iCselSat
  | 22 => iStrOut
  | 23 => iMov0
  | 24 => iRet
  | 25 => iMov4
  | 26 => iRet
  | 27 => iMov31
  | _ => iRet

private theorem dec_m0 : Arm64.decode words0[0] = some iLdrBIdx  := by decide
private theorem dec_m1 : Arm64.decode words0[1] = some imMovzPtr := by decide
private theorem dec_m2 : Arm64.decode words0[2] = some imMovk    := by decide
private theorem dec_m3 : Arm64.decode words0[3] = some imLdrPtr  := by decide
private theorem dec_m4 : Arm64.decode words0[4] = some imMovzCnt := by decide
private theorem dec_m5 : Arm64.decode words0[5] = some imMovk    := by decide
private theorem dec_m6 : Arm64.decode words0[6] = some imLdrCnt  := by decide

private theorem dec_n0 : Arm64.decode words1[0] = some iLdrBIdx  := by decide
private theorem dec_n1 : Arm64.decode words1[1] = some inLdrPtr  := by decide
private theorem dec_n2 : Arm64.decode words1[2] = some inLdrCnt  := by decide

private theorem dec_body (p : Preset) (j : Nat) (hj : j < 29) :
    Arm64.decode ((presetWords p)[bodyBase p + j]'(by
      cases p <;> simp only [presetWords, bodyBase, words0_size, words1_size] <;> omega)) =
      some (bodyInstr j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
      j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨
      j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
      j = 27 ∨ j = 28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> decide +revert

private theorem fetch_body {base : BitVec 64} {p : Preset} {m : Arm64.Memory}
    (hload : (Arm64.Program.ofWords base (presetWords p).toList).CodeLoaded m)
    {j : Nat} (hj : j < 29) :
    (Arm64.Program.ofWords base (presetWords p).toList).fetchMem m
        (base + BitVec.ofNat 64 (4 * (bodyBase p + j))) =
      some (bodyInstr j) := by
  have hsz : bodyBase p + j < (presetWords p).size := by
    cases p <;> simp only [presetWords, bodyBase, words0_size, words1_size] <;> omega
  rw [fetch_word_at base (presetWords p) m hload ⟨bodyBase p + j, hsz⟩]
  exact dec_body p j hj

private theorem base_add_eq (base x y z : BitVec 64) (h : x + y = z) :
    base + x + y = base + z := by
  subst h; bv_omega

private theorem base_body_step (base : BitVec 64) (p : Preset) (j : Nat) :
    base + BitVec.ofNat 64 (4 * (bodyBase p + j)) + 4#64 =
      base + BitVec.ofNat 64 (4 * (bodyBase p + (j + 1))) := by
  cases p <;> simp only [bodyBase] <;> bv_omega

private theorem base_body_bhs_erridx (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (bodyBase p + 2)) + 0x64#64 =
      base + BitVec.ofNat 64 (4 * (bodyBase p + 27)) := by
  cases p <;> simp only [bodyBase] <;> bv_omega

private theorem base_loop_cbz_tail (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (bodyBase p + 9)) + 0x28#64 =
      base + BitVec.ofNat 64 (4 * (bodyBase p + 19)) := by
  cases p <;> simp only [bodyBase] <;> bv_omega

private theorem base_loop_bne_next (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (bodyBase p + 12)) + 0x10#64 =
      base + BitVec.ofNat 64 (4 * (bodyBase p + 16)) := by
  cases p <;> simp only [bodyBase] <;> bv_omega

private theorem base_loop_bcs_ov (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (bodyBase p + 15)) + 0x28#64 =
      base + BitVec.ofNat 64 (4 * (bodyBase p + 25)) := by
  cases p <;> simp only [bodyBase] <;> bv_omega

private theorem base_loop_back (base : BitVec 64) (p : Preset) :
    base + BitVec.ofNat 64 (4 * (bodyBase p + 18)) + 0xffffffffffffffdc#64 =
      base + BitVec.ofNat 64 (4 * (bodyBase p + 9)) := by
  cases p <;> simp only [bodyBase] <;> bv_omega

/-! ### Bitvector, Arithmetic & CodeLoaded Helpers -/

private theorem project_status (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).status = (f.readReg64 (argReg 0)).toNat := rfl

private theorem project_after (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).after = fun p => f.mem.read8 p := rfl

private theorem project_reads (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).reads = dataBytes e false evs := rfl

private theorem project_writes (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).writes = dataBytes e true evs := rfl

private theorem project_calls (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).calls = calls e evs := rfl

private theorem project_stack (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).stack = stackUse e evs := rfl

private theorem project_steps (e : Env) (f : Arm64.State) (evs : List Event) :
    (project e f evs).steps = evs.length := rfl

private theorem addWithCarry64_sub_sum (x y : BitVec 64) :
    ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65))).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth]; rw [hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h1, hsum, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat = (x - y).toNat
  rw [BitVec.truncate, BitVec.toNat_setWidth, addWithCarry64_sub_sum x y, BitVec.toNat_sub]

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y :=
    addWithCarry64_sub_res x y
  rw [hres]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x - y ≠ 0#64 := fun h => hxy (by bv_omega)
    simp [hxy, hne]

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.msb_eq_decide, addWithCarry64_sub_sum x y]
  by_cases hle : y.toNat ≤ x.toNat
  · simp [hle]; omega
  · simp [hle]; omega

private theorem codeLoaded_write64 {base : BitVec 64} {words : Array (BitVec 32)}
    {mem : Arm64.Memory} {out : Nat}
    (hload : (Arm64.Program.ofWords base words.toList).CodeLoaded mem)
    (hfit_out : Fits out 8)
    (hdisj : ∀ p, Within out 8 p → ¬Within base.toNat (4 * words.size) p)
    (v : BitVec 64) :
    (Arm64.Program.ofWords base words.toList).CodeLoaded (mem.write64 (addr out) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨hal, hfit, hcells⟩ := hload
  have hlen : (Arm64.Program.ofWords base words.toList).code.length = 4 * words.size :=
    ofWords_code_length base words.toList
  have hbase_eq : (Arm64.Program.ofWords base words.toList).base = base := rfl
  have hbfit : base.toNat + 4 * words.size ≤ 2 ^ 64 := by rw [← hlen, ← hbase_eq]; exact hfit
  refine ⟨hal, hfit, fun i hi => ?_⟩
  have hnot : ¬Within out 8 (base + BitVec.ofNat 64 i) := by
    intro hw
    apply hdisj _ hw
    change base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < base.toNat + 4 * words.size
    have hi_lt : i < 4 * words.size := by rw [← hlen]; exact hi
    have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [hadd]; omega
  rcases hcells i hi with ⟨hr, hp, hlf⟩
  exact ⟨(read8_write64_outside mem out hfit_out v _ hnot).trans hr,
    by rw [perm_write64]; exact hp,
    isLazyFree_write64_false mem (addr out) _ v hlf⟩

/-! ### Instruction Step Lemmas -/

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5) (rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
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

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5) (rn rm : BitVec 5) (shift : Nat) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) <<< shift) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX shift)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX shift) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea (s.readReg64 (.gpr rt)) ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false,
    Arm64.State.advancePC]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn : BitVec 5) (imm12 : BitVec 12) :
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
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn : BitVec 5) (imm12 : BitVec 12) :
    let s' := prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - imm12.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsub := addWithCarry64_sub_res (s.readReg64 (.gpr rn)) (imm12.zeroExtend 64)
  have heq : prog.evalInst (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - imm12.zeroExtend 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, ite_true, Arm64.State.readReg, Arm64.State.writeReg]
    rw [hsub]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_add_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn rm : BitVec 5) :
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

private theorem step_adds_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr rn)).toNat + (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
      ite_true, addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, addWithCarry64_false_c _ _, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_subs_xzr (prog : Arm64.Program) (s : Arm64.State)
    (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = decide (s.readReg64 (.gpr rn) = s.readReg64 (.gpr rm)) ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, addWithCarry64_sub_z _ _, addWithCarry64_sub_c _ _, fun _ => rfl⟩

private theorem step_subs_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm) ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm))).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      addWithCarry64_sub_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, addWithCarry64_sub_c _ _, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_madd (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm ra : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s =
      (s.writeReg64 (.gpr rd)
        (s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execDataProc3
    simp [Arm64.State.writeReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_orr_flag (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iOrrFlag s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = (s.readReg64 (.gpr 4#5) ||| 0x0000010000000000#64) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLogicalImm, evalLogical,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_csel_hs_xzr_x9 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iCselSat s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 9#5) = (if s.pstate.c then s.readReg64 (.gpr 9#5) else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst iCselSat s =
      (s.writeReg64 (.gpr 9#5) (if s.pstate.c then s.readReg64 (.gpr 9#5) else 0#64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc iCselSat Arm64.execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg, Arm64.State.readReg]
    by_cases hc : s.pstate.c = true <;> simp [hc, Arm64.State.readReg64]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (hw : Nat) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 hw) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = (imm16.zeroExtend 64) <<< hw ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 hw) s =
      (s.writeReg64 (.gpr rd) ((imm16.zeroExtend 64) <<< hw)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (hw : Nat) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 hw) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< hw)) ||| ((imm16.zeroExtend 64) <<< hw)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 hw) s =
      (s.writeReg64 (.gpr rd)
        ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< hw)) ||| ((imm16.zeroExtend 64) <<< hw))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, Arm64.State.readReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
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

private theorem step_bcond (prog : Arm64.Program) (s : Arm64.State)
    (cond : CondCode) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond cond off) s
    s'.pc = (if ConditionHolds cond s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : ConditionHolds cond s.pstate = true
  · have heq : prog.evalInst (.bCond cond off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc]
    rw [heq]; simp only [hc, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.bCond cond off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc]
    rw [heq]; simp only [hc, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_b (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.b off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.b off) s = s.setPC (s.pc + off) := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (.ret (.gpr 30#5)) s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧
    s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ### Permission & Memory Helpers -/

private theorem addr_add_wrap (x y : Nat) :
    addr x + BitVec.ofNat 64 y = addr (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem canRead8_within {mem : Arm64.Memory} {R : Lantern.Reference.Address → Prop}
    (hperm : ∀ p, R p → mem.canRead p 1 = true)
    {base : Nat} (hwithin : ∀ j < 8, R (addr base + BitVec.ofNat 64 j)) :
    mem.canRead (addr base) 8 = true :=
  canRead8_of_canRead1 mem (addr base) fun j hj => hperm _ (hwithin j hj)

private theorem canWrite8_within {mem : Arm64.Memory} {W : Lantern.Reference.Address → Prop}
    (hperm : ∀ p, W p → mem.canRead p 1 = true ∧ mem.canWrite p 1 = true)
    {base : Nat} (hwithin : ∀ j < 8, W (addr base + BitVec.ofNat 64 j)) :
    mem.canWrite (addr base) 8 = true :=
  canWrite8_of_canWrite1 mem (addr base) fun j hj => (hperm _ (hwithin j hj)).2

private theorem within_state_field {m : Lantern.Reference.Memory} {a : Args}
    (hst : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr (a.state + off) + BitVec.ofNat 64 j) :=
  Or.inl (addr_within_sub hst hoff hj)

private theorem within_builder_bal {m : Lantern.Reference.Memory} {a : Args}
    (hpart : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    (hlt : builderIndexVal m a < buildersCount m a) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) + BitVec.ofNat 64 j) := by
  refine Or.inr (Or.inl ?_)
  have hmul : (builderIndexVal m a + 1) * builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    rw [Nat.mul_comm (builderIndexVal m a + 1) builderMemBytes]
    exact Nat.mul_le_mul_left builderMemBytes hlt
  have h1 : builderIndexVal m a * builderMemBytes + builderBalanceOffset + 8 ≤
      builderMemBytes * buildersCount m a := by
    unfold builderMemBytes builderBalanceOffset at *
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h := addr_within_sub (base := a.state + buildersPartOffset m a)
    (off := builderMemBytes * builderIndexVal m a + builderBalanceOffset)
    (len := builderMemBytes * buildersCount m a) hpart (by
      rw [Nat.mul_comm builderMemBytes (builderIndexVal m a)]; exact h1) hj
  simpa only [builderAddr, Nat.add_assoc] using h

private theorem within_builder_idx {m : Lantern.Reference.Memory} {a : Args}
    (hbi : Fits a.builderIndex 8) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr a.builderIndex + BitVec.ofNat 64 j) := by
  refine Or.inr (Or.inr (Or.inl ?_))
  simpa only [Nat.add_zero] using addr_within_sub (base := a.builderIndex) (off := 0) (len := 8)
    hbi (by omega) hj

private theorem within_wdr_cnt {m : Lantern.Reference.Memory} {a : Args}
    (hw : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  refine Or.inr (Or.inr (Or.inr ?_))
  have hlen : 16 + 8 ≤ withdrawalsBytes m a.withdrawals := by
    unfold withdrawalsBytes; omega
  exact addr_within_sub hw hlen hj

private theorem within_wdr_field {m : Lantern.Reference.Memory} {a : Args}
    (hw : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    {idx : Nat} (hidx : idx < withdrawalsCount m a)
    {foff : Nat} (hfoff : foff + 8 ≤ withdrawalStride) (j : Nat) (hj : j < 8) :
    spec.readable m a (addr (withdrawalAddr a idx + foff) + BitVec.ofNat 64 j) := by
  refine Or.inr (Or.inr (Or.inr ?_))
  have hoff : (24 + idx * withdrawalStride + foff) + 8 ≤ withdrawalsBytes m a.withdrawals := by
    unfold withdrawalsBytes withdrawalStride at *
    have hmul : (idx + 1) * 48 ≤ listCount m a.withdrawals * 48 :=
      Nat.mul_le_mul_right 48 (by simpa [withdrawalsCount] using Nat.succ_le_of_lt hidx)
    omega
  have h := addr_within_sub (base := a.withdrawals) (off := 24 + idx * withdrawalStride + foff)
    (len := withdrawalsBytes m a.withdrawals) hw hoff hj
  simpa only [withdrawalAddr, Nat.add_assoc] using h

private theorem within_out {m : Lantern.Reference.Memory} {a : Args}
    (hout : Fits a.out 8) (j : Nat) (hj : j < 8) :
    spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
  dsimp only [spec, GetBuilderBalanceAfterWithdrawals.spec, writable]
  simpa only [Nat.add_zero] using
    addr_within_sub (base := a.out) (off := 0) (len := 8) hout (by omega) hj

private theorem namedValidatorIndex_bitVec (m : Lantern.Reference.Memory) (a : Args) :
    (BitVec.ofNat 64 (builderIndexVal m a) ||| 0x0000010000000000#64) =
      BitVec.ofNat 64 (namedValidatorIndex m a) := by
  have hbi : builderIndexVal m a < 2 ^ 64 := u64At_lt m a.builderIndex
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hbi,
    Nat.mod_eq_of_lt (by decide : 0x0000010000000000 < 2 ^ 64)]
  unfold namedValidatorIndex builderIndexFlag
  have hpow : 0x0000010000000000 = 2 ^ 40 := by decide
  rw [hpow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.or_lt_two_pow hbi (by decide))]

/-! ### Deterministic Trace Functions -/

def expectedLoopAccesses (m : Lantern.Reference.Memory) (a : Args) (acc rem idx : Nat) :
    List DataAccess :=
  match rem with
  | 0 => []
  | rem' + 1 =>
    let valAcc := ⟨false, addr (withdrawalAddr a idx + 8), 8⟩
    if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
      let amtAcc := ⟨false, addr (withdrawalAddr a idx + 40), 8⟩
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        valAcc :: amtAcc :: expectedLoopAccesses m a sum rem' (idx + 1)
      else
        [valAcc, amtAcc]
    else
      valAcc :: expectedLoopAccesses m a acc rem' (idx + 1)

def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let preIdx : List DataAccess :=
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩]
  if builderIndexVal m a < buildersCount m a then
    let pre := preIdx ++ [⟨false, addr (a.withdrawals + 16), 8⟩]
    let loop := expectedLoopAccesses m a 0 (withdrawalsCount m a) 0
    match expectedWithdrawn m a with
    | .error _ => pre ++ loop
    | .ok _ =>
      pre ++ loop ++
        [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
         ⟨true, addr a.out, 8⟩]
  else
    preIdx

def expectedLoopSteps (m : Lantern.Reference.Memory) (a : Args) (acc rem idx : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 =>
    if withdrawalValidatorIndex m a idx = namedValidatorIndex m a then
      let sum := acc + withdrawalAmount m a idx
      if sum < 2 ^ 64 then
        10 + expectedLoopSteps m a sum rem' (idx + 1)
      else
        7
    else
      7 + expectedLoopSteps m a acc rem' (idx + 1)

def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let preBase := match a.preset with | .mainnet => 16 | .minimal => 12
  if builderIndexVal m a < buildersCount m a then
    let loop := expectedLoopSteps m a 0 (withdrawalsCount m a) 0
    match expectedWithdrawn m a with
    | .error _ => preBase + loop + 2
    | .ok _ => preBase + loop + 7
  else
    match a.preset with | .mainnet => 12 | .minimal => 8

private theorem expectedLoopSteps_bound (m : Lantern.Reference.Memory) (a : Args) :
    ∀ (rem acc idx : Nat), expectedLoopSteps m a acc rem idx ≤ 10 * rem := by
  intro rem
  induction rem with
  | zero => intro acc idx; simp [expectedLoopSteps]
  | succ rem' ih =>
    intro acc idx
    unfold expectedLoopSteps
    split
    · dsimp only; split
      · have := ih (acc + withdrawalAmount m a idx) (idx + 1); omega
      · omega
    · have := ih acc (idx + 1); omega

private theorem expectedSteps_bound (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  have hlb := expectedLoopSteps_bound m a (withdrawalsCount m a) 0 0
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · simp only [hlt, ↓reduceIte]
    cases hw : expectedWithdrawn m a <;> cases a.preset <;> dsimp only <;> omega
  · simp only [hlt, ↓reduceIte]
    cases a.preset <;> dsimp only <;> omega

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {off : Nat}
    (h : ∀ j < 8, m₁ (addr off + BitVec.ofNat 64 j) = m₂ (addr off + BitVec.ofNat 64 j)) :
    u64At m₁ off = u64At m₂ off := by
  have hb : ∀ j < 8, byteAt m₁ (off + j) = byteAt m₂ (off + j) := fun j hj => by
    have haddr : addr off + BitVec.ofNat 64 j = addr (off + j) := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
    simpa [byteAt, haddr] using h j hj
  simp only [u64At, readLE]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem public_inputs_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    builderIndexVal m₁ a = builderIndexVal m₂ a ∧
    buildersPartOffset m₁ a = buildersPartOffset m₂ a ∧
    buildersCount m₁ a = buildersCount m₂ a ∧
    withdrawalsCount m₁ a = withdrawalsCount m₂ a := by
  obtain ⟨_, hfit_st, _, _, _, _, hfit_bi, _, hfit_w, _⟩ := hent1
  have hbi : builderIndexVal m₁ a = builderIndexVal m₂ a :=
    u64At_eq_of_agree fun j hj => hagree _ (within_builder_idx hfit_bi j hj)
  have hbo : buildersPartOffset m₁ a = buildersPartOffset m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hagree _ (within_state_field hfit_st (buildersOffset a.preset)
      (by cases a.preset <;> decide) j hj)
  have hbc : buildersCount m₁ a = buildersCount m₂ a := by
    apply u64At_eq_of_agree; intro j hj
    exact hagree _ (within_state_field hfit_st (buildersCountOffset a.preset)
      (by cases a.preset <;> decide) j hj)
  have hwc : withdrawalsCount m₁ a = withdrawalsCount m₂ a :=
    u64At_eq_of_agree fun j hj => hagree _ (within_wdr_cnt hfit_w j hj)
  exact ⟨hbi, hbo, hbc, hwc⟩

private theorem loop_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hfit_w : Fits a.withdrawals (withdrawalsBytes m₁ a.withdrawals))
    (hbi : builderIndexVal m₁ a = builderIndexVal m₂ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    ∀ (rem acc idx : Nat), idx + rem ≤ withdrawalsCount m₁ a →
      withdrawnSumLoop m₁ a acc rem idx = withdrawnSumLoop m₂ a acc rem idx ∧
      expectedLoopAccesses m₁ a acc rem idx = expectedLoopAccesses m₂ a acc rem idx ∧
      expectedLoopSteps m₁ a acc rem idx = expectedLoopSteps m₂ a acc rem idx := by
  have hni : namedValidatorIndex m₁ a = namedValidatorIndex m₂ a := by
    unfold namedValidatorIndex; rw [hbi]
  intro rem
  induction rem with
  | zero =>
    intro acc idx _
    simp [withdrawnSumLoop, expectedLoopAccesses, expectedLoopSteps]
  | succ rem' ih =>
    intro acc idx hle
    have hidx : idx < withdrawalsCount m₁ a := by omega
    have hwval : withdrawalValidatorIndex m₁ a idx = withdrawalValidatorIndex m₂ a idx :=
      u64At_eq_of_agree fun j hj =>
        hagree _ (within_wdr_field hfit_w hidx (foff := 8) (by decide) j hj)
    have hwamt : withdrawalAmount m₁ a idx = withdrawalAmount m₂ a idx :=
      u64At_eq_of_agree fun j hj =>
        hagree _ (within_wdr_field hfit_w hidx (foff := 40) (by decide) j hj)
    have ih_same := ih acc (idx + 1) (by omega)
    have ih_sum := ih (acc + withdrawalAmount m₁ a idx) (idx + 1) (by omega)
    have hcond : (withdrawalValidatorIndex m₁ a idx = namedValidatorIndex m₁ a) ↔
        (withdrawalValidatorIndex m₂ a idx = namedValidatorIndex m₂ a) := by rw [hwval, hni]
    have hov_iff : (acc + withdrawalAmount m₁ a idx < 2 ^ 64) ↔
        (acc + withdrawalAmount m₂ a idx < 2 ^ 64) := by rw [hwamt]
    by_cases heq : withdrawalValidatorIndex m₁ a idx = namedValidatorIndex m₁ a
    · have heq2 := hcond.mp heq
      by_cases hov : acc + withdrawalAmount m₁ a idx < 2 ^ 64
      · have hov2 := hov_iff.mp hov
        refine ⟨?_, ?_, ?_⟩
        · unfold withdrawnSumLoop; rw [hwval, hni, hwamt]; simp only [heq2, hov2, ↓reduceIte]; rw [← hwamt]; exact ih_sum.1
        · unfold expectedLoopAccesses; rw [hwval, hni, hwamt]; simp only [heq2, hov2, ↓reduceIte]; rw [← hwamt, ih_sum.2.1]
        · unfold expectedLoopSteps; rw [hwval, hni, hwamt]; simp only [heq2, hov2, ↓reduceIte]; rw [← hwamt, ih_sum.2.2]
      · have hov2 : ¬(acc + withdrawalAmount m₂ a idx < 2 ^ 64) := fun h => hov (hov_iff.mpr h)
        refine ⟨?_, ?_, ?_⟩
        · unfold withdrawnSumLoop; rw [hwval, hni, hwamt]; simp only [heq2, hov2, ↓reduceIte]
        · unfold expectedLoopAccesses; rw [hwval, hni, hwamt]; simp only [heq2, hov2, ↓reduceIte]
        · unfold expectedLoopSteps; rw [hwval, hni, hwamt]; simp only [heq2, hov2, ↓reduceIte]
    · have heq2 : withdrawalValidatorIndex m₂ a idx ≠ namedValidatorIndex m₂ a := fun h => heq (hcond.mpr h)
      refine ⟨?_, ?_, ?_⟩
      · unfold withdrawnSumLoop; rw [hwval, hni]; simp only [heq2, ↓reduceIte]; exact ih_same.1
      · unfold expectedLoopAccesses; rw [hwval, hni]; simp only [heq2, ↓reduceIte, ih_same.2.1]
      · unfold expectedLoopSteps; rw [hwval, hni]; simp only [heq2, ↓reduceIte, ih_same.2.2]

private theorem expected_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    expectedAccesses m₁ a = expectedAccesses m₂ a ∧
    expectedSteps m₁ a = expectedSteps m₂ a := by
  obtain ⟨hbi, hbo, hbc, hwc⟩ := public_inputs_agree hent1 hagree
  have hfit_w := hent1.2.2.2.2.2.2.2.2.1
  by_cases hlt : builderIndexVal m₁ a < buildersCount m₁ a
  · have hlt2 : builderIndexVal m₂ a < buildersCount m₂ a := by rwa [← hbi, ← hbc]
    have hl := loop_agree hfit_w hbi hagree (withdrawalsCount m₁ a) 0 0 (Nat.le_of_eq (Nat.zero_add _))
    have hexp : expectedWithdrawn m₁ a = expectedWithdrawn m₂ a := by
      unfold expectedWithdrawn; rw [← hwc]; exact hl.1
    have hba : builderAddr m₁ a (builderIndexVal m₁ a) = builderAddr m₂ a (builderIndexVal m₂ a) := by
      unfold builderAddr; rw [hbo, hbi]
    refine ⟨?_, ?_⟩
    · unfold expectedAccesses
      simp only [hlt, hlt2, ↓reduceIte, ← hwc, hl.2.1, hexp, hba]
    · unfold expectedSteps
      simp only [hlt, hlt2, ↓reduceIte, ← hwc, hl.2.2, hexp]
  · have hlt2 : ¬(builderIndexVal m₂ a < buildersCount m₂ a) := by rwa [← hbi, ← hbc]
    refine ⟨?_, ?_⟩
    · unfold expectedAccesses; simp only [hlt, hlt2, ↓reduceIte]
    · unfold expectedSteps; simp only [hlt, hlt2, ↓reduceIte]

/-! ### Flat Execution Prefix Helper -/

private inductive DPrefix (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Arm64.State → Arm64.State → List Event → Prop
  | nil {s : Arm64.State} : DPrefix prog mkEv s s []
  | step {s t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (running : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some i)
      (nr : isReturn i = false)
      (nc : isCall i = false)
      (rest : DPrefix prog mkEv (prog.evalInst i s) t evs) :
      DPrefix prog mkEv s t (mkEv i s :: evs)

private theorem dprefix_append_dwalk {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s1 s2 t : Arm64.State} {evs1 evs2 : List Event}
    (h1 : DPrefix prog mkEv s1 s2 evs1) (h2 : DWalk prog mkEv 0 s2 t evs2) :
    DWalk prog mkEv 0 s1 t (evs1 ++ evs2) := by
  induction h1 with
  | nil => exact h2
  | step hrun hf nr nc _ ih => exact dwalk_flat_step hrun hf nr nc (ih h2)

/-! ### Tail Simulation (from `bodyBase p + 19` = `cbz` target) -/

private theorem tail_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent_orig : spec.entry m a)
    (hadm_orig : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hp : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htext : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv)
    (hlt : builderIndexVal m a < buildersCount m a)
    {w : Nat} (hw_lt : w < 2 ^ 64)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 19)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hx3 : s.readReg64 (.gpr 3#5) = addr a.out)
    (hx5 : s.readReg64 (.gpr 5#5) = addr (builderAddr m a (builderIndexVal m a)))
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 w)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      (∀ p, f.mem.read8 p = (e.state.mem.write64 (addr a.out)
        (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w))).read8 p) ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
         ⟨true, addr a.out, 8⟩] ∧
      evs.length = 6 ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p ∧
            (e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      Returned e f := by
  have hload := hadm_orig.loaded
  have hmem_m := hadm_orig.memory
  have hrp := hadm_orig.readPerm
  have hwp := hadm_orig.writePerm
  obtain ⟨_, _, _, _, hfit_part, _, _, _, _, _, hfit_out, _⟩ := hent_orig
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hload
  have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := u64At_lt m _
  have hcan_bal : e.state.mem.canRead (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) 8 = true :=
    canRead8_within hrp (within_builder_bal hfit_part hlt)
  have hval_bal : e.state.mem.read64 (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)) =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hbal_lt).symm
  have hea_bal : addr (builderAddr m a (builderIndexVal m a)) + 0x48#64 =
      addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) := by
    rw [show (0x48#64 : BitVec 64) = BitVec.ofNat 64 builderBalanceOffset by rfl]
    exact addr_add_wrap _ _
  have hcan_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_within hwp (within_out hfit_out)
  have hdisj_out : ∀ p, Within a.out 8 p → ¬Within e.base.toNat (4 * (presetWords a.preset).size) p := by
    intro p hw him
    apply hadm_orig.dataApart p hw
    simp only [image, htext]
    exact him
  -- 0: ldr x9, [x5, #0x48]
  have hf0 : e.prog.fetchMem s.mem s.pc = some iLdrBal := by
    rw [hp, hmem, hpc]; simpa using fetch_body hloadp (j := 19) (by omega)
  have hea0 : s.readReg64 (.gpr 5#5) + 0x48#64 =
      addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) := by
    rw [hx5]; exact hea_bal
  have hst0 := step_ldr_off e.prog s 9#5 (by decide) 5#5 0x48#64 _ hea0 (by rw [hmem]; exact hcan_bal)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrBal s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 20)) := by
    rw [hs1, hst0.1, hpc]; exact base_body_step e.base a.preset 19
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
  have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hs1, hst0.2.2.2.2.2.1, hmem]; exact hval_bal
  have hs1_other : ∀ k : BitVec 5, k ≠ 9#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    intro k hk; rw [hs1]; exact hst0.2.2.2.2.2.2 k hk
  -- 1: subs x9, x9, x8
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iSubsBal := by
    rw [hp, hs1_mem, hs1_pc]; simpa using fetch_body hloadp (j := 20) (by omega)
  have hst1 := step_subs_reg e.prog s1 9#5 (by decide) 9#5 8#5
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iSubsBal s1 := ⟨_, rfl⟩
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 21)) := by
    rw [hs2, hst1.1, hs1_pc]; exact base_body_step e.base a.preset 20
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
  have hs2_x9 : s2.readReg64 (.gpr 9#5) =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) - BitVec.ofNat 64 w := by
    rw [hs2, hst1.2.2.2.2.1, hs1_x9, hs1_other 8#5 (by decide), hx8]
  have hs2_c : s2.pstate.c = decide (w ≤ builderBalance m a (builderIndexVal m a)) := by
    rw [hs2, hst1.2.2.2.2.2.1, hs1_other 8#5 (by decide), hs1_x9, hx8,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt hbal_lt]
  have hs2_other : ∀ k : BitVec 5, k ≠ 9#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := by
    intro k hk; rw [hs2]; exact hst1.2.2.2.2.2.2 k hk
  -- 2: csel x9, x9, xzr, hs
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some iCselSat := by
    rw [hp, hs2_mem, hs2_pc]; simpa using fetch_body hloadp (j := 21) (by omega)
  have hst2 := step_csel_hs_xzr_x9 e.prog s2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iCselSat s2 := ⟨_, rfl⟩
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 22)) := by
    rw [hs3, hst2.1, hs2_pc]; exact base_body_step e.base a.preset 21
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
  have hs3_x9 : s3.readReg64 (.gpr 9#5) =
      BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w) := by
    rw [hs3, hst2.2.2.2.2.1, hs2_c, hs2_x9]
    unfold saturatingSubNat
    by_cases hlt_w : w < builderBalance m a (builderIndexVal m a)
    · have hle_w : w ≤ builderBalance m a (builderIndexVal m a) := by omega
      simp only [hle_w, decide_true, ↓reduceIte, hlt_w]
      apply BitVec.eq_of_toNat_eq
      have hbv_le : BitVec.ofNat 64 w ≤ BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
        simp [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hw_lt]; exact hle_w
      rw [BitVec.toNat_sub_of_le hbv_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt (by omega)]
    · by_cases heq_w : w = builderBalance m a (builderIndexVal m a)
      · rw [heq_w]; simp
      · have hnot : ¬(w ≤ builderBalance m a (builderIndexVal m a)) := by omega
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, show ¬(w < builderBalance m a (builderIndexVal m a)) by omega]
  have hs3_other : ∀ k : BitVec 5, k ≠ 9#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := by
    intro k hk; rw [hs3]; exact hst2.2.2.2.2.2 k hk
  -- 3: str x9, [x3]
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some iStrOut := by
    rw [hp, hs3_mem, hs3_pc]; simpa using fetch_body hloadp (j := 22) (by omega)
  have hea3 : s3.readReg64 (.gpr 3#5) + 0#64 = addr a.out := by
    rw [hs3_other 3#5 (by decide), hs2_other 3#5 (by decide), hs1_other 3#5 (by decide), hx3, BitVec.add_zero]
  have hst3 := step_str_off e.prog s3 9#5 3#5 0#64 _ hea3 (by rw [hs3_mem]; exact hcan_out)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iStrOut s3 := ⟨_, rfl⟩
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 23)) := by
    rw [hs4, hst3.1, hs3_pc]; exact base_body_step e.base a.preset 22
  have hs4_mem : s4.mem = e.state.mem.write64 (addr a.out)
      (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w)) := by
    rw [hs4, hst3.2.1, hs3_mem, hs3_x9]
  have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
  have hs4_reg : ∀ k : BitVec 5, s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) := by
    intro k; rw [hs4]; exact hst3.2.2.2.2.2 k
  have hload4 : e.prog.CodeLoaded s4.mem := by
    rw [hp, hs4_mem]; exact codeLoaded_write64 hloadp hfit_out hdisj_out _
  -- 4: mov x0, #0
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some iMov0 := by
    rw [hp, hs4_pc]; simpa using fetch_body (by rw [← hp]; exact hload4) (j := 23) (by omega)
  have hst4 := step_movz e.prog s4 0#5 (by decide) 0#16 0
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iMov0 s4 := ⟨_, rfl⟩
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 24)) := by
    rw [hs5, hst4.1, hs4_pc]; exact base_body_step e.base a.preset 23
  have hs5_mem : s5.mem = s4.mem := by rw [hs5, hst4.2.1]
  have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = 0#64 := by
    rw [hs5, hst4.2.2.2.2.2.1]; decide
  have hs5_other : ∀ k : BitVec 5, k ≠ 0#5 → s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k) := by
    intro k hk; rw [hs5]; exact hst4.2.2.2.2.2.2 k hk
  -- 5: ret
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some iRet := by
    rw [hp, hs5_mem, hs5_pc]; simpa using fetch_body (by rw [← hp]; exact hload4) (j := 24) (by omega)
  have hst5 := step_ret e.prog s5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iRet s5 := ⟨_, rfl⟩
  have hpres_x : ∀ {k : BitVec 5}, k ≠ 0#5 → k ≠ 9#5 →
      s5.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    intro k hk0 hk9
    rw [hs5_other k hk0, hs4_reg, hs3_other k hk9, hs2_other k hk9, hs1_other k hk9]
  let evs := [e.mkEvent iLdrBal s, e.mkEvent iSubsBal s1, e.mkEvent iCselSat s2,
    e.mkEvent iStrOut s3, e.mkEvent iMov0 s4, e.mkEvent iRet s5]
  refine ⟨s6, evs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine dwalk_flat_step hrun hf0 rfl rfl ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run hf1 rfl rfl ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run hf2 rfl rfl ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run hf3 rfl rfl ?_; rw [← hs4]
    refine dwalk_flat_step hs4_run hf4 rfl rfl ?_; rw [← hs5]
    rw [hs6]
    exact DWalk.last hs5_run hf5 rfl (by rw [hst5.2.2.1]; exact hs5_run)
  · change (s6.readReg64 (.gpr 0#5)).toNat = Status.OK
    rw [hs6, hst5.2.2.2.2.2, hs5_x0]; rfl
  · intro p; rw [hs6, hst5.2.1, hs5_mem, hs4_mem]
  · have ha0 : (e.mkEvent iLdrBal s).accesses =
        [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrBal, MemWidth.bytes]
      have hm : evalAddrMode s (.Offset (.gpr 5#5) 0x48#64) =
          (addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), none) := by
        dsimp only [evalAddrMode]; rw [hea0]
      rw [hm]
    have ha1 : (e.mkEvent iSubsBal s1).accesses = [] := by rw [hmk]; rfl
    have ha2 : (e.mkEvent iCselSat s2).accesses = [] := by rw [hmk]; rfl
    have ha3 : (e.mkEvent iStrOut s3).accesses = [⟨true, addr a.out, 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, iStrOut, MemWidth.bytes]
      have hm : evalAddrMode s3 (.Offset (.gpr 3#5) 0#64) = (addr a.out, none) := by
        dsimp only [evalAddrMode]; rw [hea3]
      rw [hm]
    have ha4 : (e.mkEvent iMov0 s4).accesses = [] := by rw [hmk]; rfl
    have ha5 : (e.mkEvent iRet s5).accesses = [] := by rw [hmk]; rfl
    simp only [evs, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, ha3, ha4, ha5, List.nil_append, List.cons_append, List.append_nil]
  · rfl
  · intro p; rw [hs6, hst5.2.1, hs5_mem, hs4_mem]
    exact ⟨perm_write64 e.state.mem (addr a.out) p _, fun hlf => isLazyFree_write64_false e.state.mem (addr a.out) p _ hlf⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hmk]; exact ⟨hsp, rfl⟩
    · rw [hmk]; exact ⟨hs1_sp, rfl⟩
    · rw [hmk]; exact ⟨hs2_sp, rfl⟩
    · rw [hmk]; exact ⟨hs3_sp, rfl⟩
    · rw [hmk]; exact ⟨hs4_sp, rfl⟩
    · rw [hmk]; exact ⟨hs5_sp, rfl⟩
  · have hx30' : s.readReg64 (.gpr 30#5) = ret e := hx30
    have hx18' : s.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18) := hx18
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs6, hst5.1, hpres_x (by decide) (by decide), hx30']
    · rw [hs6, hst5.2.2.2.1]; exact hs5_sp
    · intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      change s6.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [hs6, hst5.2.2.2.2.2]; exact (hpres_x hne0 hne9).trans (hsaved k hk1 hk2)
    · change s6.readReg64 (.gpr 18#5) = _
      rw [hs6, hst5.2.2.2.2.2]
      exact (hpres_x (by decide) (by decide)).trans hx18'

/-! ### Overflow Exit Simulation (from `bodyBase p + 25` = `errOv`) -/

private theorem err_ov_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm_orig : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hp : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 25)))
    (hmem : s.mem = e.state.mem)
    (hsp : s.sp = e.state.sp)
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (argReg 30) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
      (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p ∧
            (e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      Returned e f := by
  have hload := hadm_orig.loaded
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hload
  have hf0 : e.prog.fetchMem s.mem s.pc = some iMov4 := by
    rw [hp, hmem, hpc]; simpa using fetch_body hloadp (j := 25) (by omega)
  have hst0 := step_movz e.prog s 0#5 (by decide) 4#16 0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iMov4 s := ⟨_, rfl⟩
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 26)) := by
    rw [hs1, hst0.1, hpc]; exact base_body_step e.base a.preset 25
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = 4#64 := by rw [hs1, hst0.2.2.2.2.2.1]; decide
  have hs1_other : ∀ k : BitVec 5, k ≠ 0#5 → s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    intro k hk; rw [hs1]; exact hst0.2.2.2.2.2.2 k hk
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some iRet := by
    rw [hp, hs1_mem, hs1_pc]; simpa using fetch_body hloadp (j := 26) (by omega)
  have hst1 := step_ret e.prog s1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iRet s1 := ⟨_, rfl⟩
  let evs := [e.mkEvent iMov4 s, e.mkEvent iRet s1]
  refine ⟨s2, evs, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · refine dwalk_flat_step hrun hf0 rfl rfl ?_; rw [← hs1]
    rw [hs2]
    exact DWalk.last hs1_run hf1 rfl (by rw [hst1.2.2.1]; exact hs1_run)
  · change (s2.readReg64 (.gpr 0#5)).toNat = Status.INVALID_OVERFLOW
    rw [hs2, hst1.2.2.2.2.2, hs1_x0]; rfl
  · intro p; rw [hs2, hst1.2.1, hs1_mem]
  · have ha0 : (e.mkEvent iMov4 s).accesses = [] := by rw [hmk]; rfl
    have ha1 : (e.mkEvent iRet s1).accesses = [] := by rw [hmk]; rfl
    simp only [evs, List.flatMap_cons, List.flatMap_nil, ha0, ha1, List.append_nil]
  · intro p; rw [hs2, hst1.2.1, hs1_mem]; exact ⟨rfl, id⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · rw [hmk]; exact ⟨hsp, rfl⟩
    · rw [hmk]; exact ⟨hs1_sp, rfl⟩
  · have hx30' : s.readReg64 (.gpr 30#5) = ret e := hx30
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs2, hst1.1, hs1_other 30#5 (by decide), hx30']
    · rw [hs2, hst1.2.2.2.1]; exact hs1_sp
    · intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      change s2.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [hs2, hst1.2.2.2.2.2, hs1_other _ hne0]; exact hsaved k hk1 hk2
    · change s2.readReg64 (.gpr 18#5) = _
      rw [hs2, hst1.2.2.2.2.2, hs1_other 18#5 (by decide)]; exact hx18

/-! ### Loop Simulation (from `bodyBase p + 9` = `cbz`) -/

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent_orig : spec.entry m a)
    (hadm_orig : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hp : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htext : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv)
    (hlt : builderIndexVal m a < buildersCount m a) :
    ∀ (rem acc idx : Nat) (s : Arm64.State),
      idx + rem = withdrawalsCount m a →
      acc < 2 ^ 64 →
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 9)) →
      s.mem = e.state.mem →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 3#5) = addr a.out →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (namedValidatorIndex m a) →
      s.readReg64 (.gpr 5#5) = addr (builderAddr m a (builderIndexVal m a)) →
      s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 7#5) = addr (withdrawalAddr a idx) →
      s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (argReg 30) = ret e →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        (∀ w, withdrawnSumLoop m a acc rem idx = .ok w →
          (f.readReg64 (argReg 0)).toNat = Status.OK ∧
          (∀ p, f.mem.read8 p = (e.state.mem.write64 (addr a.out)
            (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w))).read8 p) ∧
          evs.flatMap Event.accesses =
            expectedLoopAccesses m a acc rem idx ++
              [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
               ⟨true, addr a.out, 8⟩] ∧
          evs.length = expectedLoopSteps m a acc rem idx + 7) ∧
        (withdrawnSumLoop m a acc rem idx = .error .overflow →
          (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
          (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
          evs.flatMap Event.accesses = expectedLoopAccesses m a acc rem idx ∧
          evs.length = expectedLoopSteps m a acc rem idx + 2) ∧
        (∀ p, f.mem.perm p = e.state.mem.perm p ∧
              (e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
        Returned e f := by
  have hload := hadm_orig.loaded
  have hmem_m := hadm_orig.memory
  have hrp := hadm_orig.readPerm
  have hfit_w := hent_orig.2.2.2.2.2.2.2.2.1
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hload
  intro rem
  induction rem with
  | zero =>
    intro acc idx s _ hacc_lt hrun hpc hmem hsp hx3 hx4 hx5 hx6 hx7 hx8 hsaved hx18 hx30
    have hf0 : e.prog.fetchMem s.mem s.pc = some iCbzLoop := by
      rw [hp, hmem, hpc]; simpa using fetch_body hloadp (j := 9) (by omega)
    have hst0 := step_cbz e.prog s 6#5 0x28#64
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzLoop s := ⟨_, rfl⟩
    have hz : (s.readReg64 (.gpr 6#5) == 0#64) = true := by
      rw [hx6]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 19)) := by
      rw [hs1, hst0.1, hz]; simp only [reduceIte, hpc]; exact base_loop_cbz_tail e.base a.preset
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]; exact hsp
    have hs1_reg : ∀ k : BitVec 5, s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k; rw [hs1]; exact hst0.2.2.2.2.2 k
    obtain ⟨f, evs_t, hw_t, hst_t, hmem_t, hacc_t, hlen_t, hperm_t, hevs_t, hret_t⟩ :=
      tail_eval e m a hent_orig hadm_orig hp htext hmk hlt hacc_lt s1
        hs1_run hs1_pc hs1_mem hs1_sp
        (by rw [hs1_reg, hx3]) (by rw [hs1_reg, hx5]) (by rw [hs1_reg, hx8])
        (fun k hk1 hk2 => (hs1_reg (BitVec.ofNat 5 k)).trans (hsaved k hk1 hk2))
        (by change s1.readReg64 (.gpr 18#5) = _; rw [hs1_reg 18#5]; exact hx18)
        (by change s1.readReg64 (.gpr 30#5) = _; rw [hs1_reg 30#5]; exact hx30)
    refine ⟨f, e.mkEvent iCbzLoop s :: evs_t, ?_, ?_, ?_, hperm_t, ?_, hret_t⟩
    · refine dwalk_flat_step hrun hf0 rfl rfl ?_; rw [← hs1]; exact hw_t
    · intro w hw
      simp only [withdrawnSumLoop] at hw
      cases hw
      have ha0 : (e.mkEvent iCbzLoop s).accesses = [] := by rw [hmk]; rfl
      refine ⟨hst_t, hmem_t, ?_, ?_⟩
      · simp only [expectedLoopAccesses, List.flatMap_cons, ha0, List.nil_append, hacc_t]
      · simp only [expectedLoopSteps, List.length_cons, hlen_t]
    · intro herr; simp [withdrawnSumLoop] at herr
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · rw [hmk]; exact ⟨hsp, rfl⟩
      · exact hevs_t ev hev
  | succ rem' ih =>
    intro acc idx s hsum hacc_lt hrun hpc hmem hsp hx3 hx4 hx5 hx6 hx7 hx8 hsaved hx18 hx30
    have hidx_lt : idx < withdrawalsCount m a := by omega
    have hrem_lt : rem' + 1 < 2 ^ 64 := by
      have hwc : withdrawalsCount m a < 2 ^ 64 := u64At_lt m _
      omega
    have hea_wval : addr (withdrawalAddr a idx) + 0x8#64 = addr (withdrawalAddr a idx + 8) :=
      addr_add_wrap _ 8
    have hea_wamt : addr (withdrawalAddr a idx) + 0x28#64 = addr (withdrawalAddr a idx + 40) :=
      addr_add_wrap _ 40
    have hea_wnext : addr (withdrawalAddr a idx) + (0x30#12 : BitVec 12).zeroExtend 64 =
        addr (withdrawalAddr a (idx + 1)) := by
      have h30 : (0x30#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 48 := by decide
      rw [h30, addr_add_wrap]
      simp only [withdrawalAddr, withdrawalStride, Nat.succ_mul, Nat.add_assoc]
    have hcan_wval : e.state.mem.canRead (addr (withdrawalAddr a idx + 8)) 8 = true :=
      canRead8_within hrp (within_wdr_field hfit_w hidx_lt (foff := 8) (by decide))
    have hcan_wamt : e.state.mem.canRead (addr (withdrawalAddr a idx + 40)) 8 = true :=
      canRead8_within hrp (within_wdr_field hfit_w hidx_lt (foff := 40) (by decide))
    have hval_wval : e.state.mem.read64 (addr (withdrawalAddr a idx + 8)) =
        BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
    have hval_wamt : e.state.mem.read64 (addr (withdrawalAddr a idx + 40)) =
        BitVec.ofNat 64 (withdrawalAmount m a idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
    -- 9: cbz x6, +0x28 (not taken)
    have hf9 : e.prog.fetchMem s.mem s.pc = some iCbzLoop := by
      rw [hp, hmem, hpc]; simpa using fetch_body hloadp (j := 9) (by omega)
    have hst9 := step_cbz e.prog s 6#5 0x28#64
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iCbzLoop s := ⟨_, rfl⟩
    have hnz : (s.readReg64 (.gpr 6#5) == 0#64) = false := by
      rw [hx6]
      apply Bool.eq_false_iff.mpr
      intro heq
      have h0 : BitVec.ofNat 64 (rem' + 1) = 0#64 := beq_iff_eq.mp heq
      have ht := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
      omega
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 10)) := by
      rw [hs1, hst9.1, hnz]; simp only [Bool.false_eq_true, reduceIte, hpc]; exact base_body_step e.base a.preset 9
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst9.2.1, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1, hst9.2.2.1]; exact hrun
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst9.2.2.2.1]; exact hsp
    have hs1_reg : ∀ k : BitVec 5, s1.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
      intro k; rw [hs1]; exact hst9.2.2.2.2.2 k
    -- 10: ldr x9, [x7, #8]
    have hf10 : e.prog.fetchMem s1.mem s1.pc = some iLdrWdrVal := by
      rw [hp, hs1_mem, hs1_pc]; simpa using fetch_body hloadp (j := 10) (by omega)
    have hea10 : s1.readReg64 (.gpr 7#5) + 0x8#64 = addr (withdrawalAddr a idx + 8) := by
      rw [hs1_reg, hx7]; exact hea_wval
    have hst10 := step_ldr_off e.prog s1 9#5 (by decide) 7#5 0x8#64 _ hea10
      (by rw [hs1_mem]; exact hcan_wval)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iLdrWdrVal s1 := ⟨_, rfl⟩
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 11)) := by
      rw [hs2, hst10.1, hs1_pc]; exact base_body_step e.base a.preset 10
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst10.2.1, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2, hst10.2.2.1]; exact hs1_run
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst10.2.2.2.1]; exact hs1_sp
    have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) := by
      rw [hs2, hst10.2.2.2.2.2.1, hs1_mem]; exact hval_wval
    have hs2_other : ∀ k : BitVec 5, k ≠ 9#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := by
      intro k hk; rw [hs2]; exact hst10.2.2.2.2.2.2 k hk
    -- 11: cmp x9, x4
    have hf11 : e.prog.fetchMem s2.mem s2.pc = some iCmpVal := by
      rw [hp, hs2_mem, hs2_pc]; simpa using fetch_body hloadp (j := 11) (by omega)
    have hst11 := step_subs_xzr e.prog s2 9#5 4#5
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iCmpVal s2 := ⟨_, rfl⟩
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 12)) := by
      rw [hs3, hst11.1, hs2_pc]; exact base_body_step e.base a.preset 11
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst11.2.1, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3, hst11.2.2.1]; exact hs2_run
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst11.2.2.2.1]; exact hs2_sp
    have hs3_reg : ∀ k : BitVec 5, s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := by
      intro k; rw [hs3]; exact hst11.2.2.2.2.2.2 k
    have hs3_z : s3.pstate.z =
        decide (withdrawalValidatorIndex m a idx = namedValidatorIndex m a) := by
      rw [hs3, hst11.2.2.2.2.1, hs2_x9, hs2_other 4#5 (by decide), hs1_reg, hx4]
      by_cases heq : withdrawalValidatorIndex m a idx = namedValidatorIndex m a
      · simp [heq]
      · have h1 : withdrawalValidatorIndex m a idx < 2 ^ 64 := u64At_lt m _
        have h2 : namedValidatorIndex m a < 2 ^ 64 := by
          unfold namedValidatorIndex builderIndexFlag
          exact Nat.or_lt_two_pow (u64At_lt m _) (by decide)
        have hne : BitVec.ofNat 64 (withdrawalValidatorIndex m a idx) ≠
            BitVec.ofNat 64 (namedValidatorIndex m a) := by
          intro he
          have ht := congrArg BitVec.toNat he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
          exact heq ht
        simp [heq, hne]
    -- 12: b.ne +0x10
    have hf12 : e.prog.fetchMem s3.mem s3.pc = some iBneNext := by
      rw [hp, hs3_mem, hs3_pc]; simpa using fetch_body hloadp (j := 12) (by omega)
    have hst12 := step_bcond e.prog s3 .NE 0x10#64
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iBneNext s3 := ⟨_, rfl⟩
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst12.2.1, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4, hst12.2.2.1]; exact hs3_run
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst12.2.2.2.1]; exact hs3_sp
    have hs4_reg : ∀ k : BitVec 5, s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) := by
      intro k; rw [hs4]; exact hst12.2.2.2.2.2 k
    -- Common continuation from word `bodyBase + 16` (`add x7, x7, #0x30`, `sub x6, x6, #1`, `b loop`)
    have hnext_cont : ∀ (sN : Arm64.State) (acc' : Nat),
        acc' < 2 ^ 64 →
        sN.status = .Running →
        sN.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 16)) →
        sN.mem = e.state.mem →
        sN.sp = e.state.sp →
        sN.readReg64 (.gpr 3#5) = addr a.out →
        sN.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (namedValidatorIndex m a) →
        sN.readReg64 (.gpr 5#5) = addr (builderAddr m a (builderIndexVal m a)) →
        sN.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (rem' + 1) →
        sN.readReg64 (.gpr 7#5) = addr (withdrawalAddr a idx) →
        sN.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc' →
        (∀ k, 19 ≤ k → k ≤ 29 → sN.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
        sN.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
        sN.readReg64 (argReg 30) = ret e →
        ∃ f evs_n,
          DWalk e.prog e.mkEvent 0 sN f evs_n ∧
          (∀ w, withdrawnSumLoop m a acc' rem' (idx + 1) = .ok w →
            (f.readReg64 (argReg 0)).toNat = Status.OK ∧
            (∀ p, f.mem.read8 p = (e.state.mem.write64 (addr a.out)
              (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w))).read8 p) ∧
            evs_n.flatMap Event.accesses =
              expectedLoopAccesses m a acc' rem' (idx + 1) ++
                [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
                 ⟨true, addr a.out, 8⟩] ∧
            evs_n.length = expectedLoopSteps m a acc' rem' (idx + 1) + 7 + 3) ∧
          (withdrawnSumLoop m a acc' rem' (idx + 1) = .error .overflow →
            (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
            (∀ p, f.mem.read8 p = e.state.mem.read8 p) ∧
            evs_n.flatMap Event.accesses = expectedLoopAccesses m a acc' rem' (idx + 1) ∧
            evs_n.length = expectedLoopSteps m a acc' rem' (idx + 1) + 2 + 3) ∧
          (∀ p, f.mem.perm p = e.state.mem.perm p ∧
                (e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
          (∀ ev ∈ evs_n, ev.low = e.state.sp ∧ ev.target = none) ∧
          Returned e f := by
      intro sN acc' hacc'_lt hN_run hN_pc hN_mem hN_sp hN_x3 hN_x4 hN_x5 hN_x6 hN_x7 hN_x8
        hN_saved hN_x18 hN_x30
      -- 16: add x7, x7, #0x30
      have hf16 : e.prog.fetchMem sN.mem sN.pc = some iAddWdrStep := by
        rw [hp, hN_mem, hN_pc]; simpa using fetch_body hloadp (j := 16) (by omega)
      have hst16 := step_add_imm e.prog sN 7#5 (by decide) 7#5 0x30#12
      obtain ⟨s17, hs17⟩ : ∃ s17, s17 = e.prog.evalInst iAddWdrStep sN := ⟨_, rfl⟩
      have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 17)) := by
        rw [hs17, hst16.1, hN_pc]; exact base_body_step e.base a.preset 16
      have hs17_mem : s17.mem = e.state.mem := by rw [hs17, hst16.2.1, hN_mem]
      have hs17_run : s17.status = .Running := by rw [hs17, hst16.2.2.1]; exact hN_run
      have hs17_sp : s17.sp = e.state.sp := by rw [hs17, hst16.2.2.2.1]; exact hN_sp
      have hs17_x7 : s17.readReg64 (.gpr 7#5) = addr (withdrawalAddr a (idx + 1)) := by
        rw [hs17, hst16.2.2.2.2.2.1, hN_x7]; exact hea_wnext
      have hs17_other : ∀ k : BitVec 5, k ≠ 7#5 → s17.readReg64 (.gpr k) = sN.readReg64 (.gpr k) := by
        intro k hk; rw [hs17]; exact hst16.2.2.2.2.2.2 k hk
      -- 17: sub x6, x6, #1
      have hf17 : e.prog.fetchMem s17.mem s17.pc = some iSubRem := by
        rw [hp, hs17_mem, hs17_pc]; simpa using fetch_body hloadp (j := 17) (by omega)
      have hst17 := step_sub_imm e.prog s17 6#5 (by decide) 6#5 1#12
      obtain ⟨s18, hs18⟩ : ∃ s18, s18 = e.prog.evalInst iSubRem s17 := ⟨_, rfl⟩
      have hs18_pc : s18.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 18)) := by
        rw [hs18, hst17.1, hs17_pc]; exact base_body_step e.base a.preset 17
      have hs18_mem : s18.mem = e.state.mem := by rw [hs18, hst17.2.1, hs17_mem]
      have hs18_run : s18.status = .Running := by rw [hs18, hst17.2.2.1]; exact hs17_run
      have hs18_sp : s18.sp = e.state.sp := by rw [hs18, hst17.2.2.2.1]; exact hs17_sp
      have hs18_x6 : s18.readReg64 (.gpr 6#5) = BitVec.ofNat 64 rem' := by
        rw [hs18, hst17.2.2.2.2.2.1, hs17_other 6#5 (by decide), hN_x6]
        apply BitVec.eq_of_toNat_eq
        have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
        have hbv_le : 1#64 ≤ BitVec.ofNat 64 (rem' + 1) := by
          simp [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
        rw [h1, BitVec.toNat_sub_of_le hbv_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt,
          show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
        omega
      have hs18_other : ∀ k : BitVec 5, k ≠ 6#5 → s18.readReg64 (.gpr k) = s17.readReg64 (.gpr k) := by
        intro k hk; rw [hs18]; exact hst17.2.2.2.2.2.2 k hk
      -- 18: b loop
      have hf18 : e.prog.fetchMem s18.mem s18.pc = some iBLoop := by
        rw [hp, hs18_mem, hs18_pc]; simpa using fetch_body hloadp (j := 18) (by omega)
      have hst18 := step_b e.prog s18 0xffffffffffffffdc#64
      obtain ⟨s19, hs19⟩ : ∃ s19, s19 = e.prog.evalInst iBLoop s18 := ⟨_, rfl⟩
      have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 9)) := by
        rw [hs19, hst18.1, hs18_pc]; exact base_loop_back e.base a.preset
      have hs19_mem : s19.mem = e.state.mem := by rw [hs19, hst18.2.1, hs18_mem]
      have hs19_run : s19.status = .Running := by rw [hs19, hst18.2.2.1]; exact hs18_run
      have hs19_sp : s19.sp = e.state.sp := by rw [hs19, hst18.2.2.2.1]; exact hs18_sp
      have hs19_reg : ∀ k : BitVec 5, s19.readReg64 (.gpr k) = s18.readReg64 (.gpr k) := by
        intro k; rw [hs19]; exact hst18.2.2.2.2.2 k
      have hpres19 : ∀ {k : BitVec 5}, k ≠ 6#5 → k ≠ 7#5 →
          s19.readReg64 (.gpr k) = sN.readReg64 (.gpr k) := by
        intro k hk6 hk7
        rw [hs19_reg, hs18_other k hk6, hs17_other k hk7]
      obtain ⟨f, evs_ih, hw_ih, hok_ih, hov_ih, hperm_ih, hevs_ih, hret_ih⟩ :=
        ih acc' (idx + 1) s19 (by omega) hacc'_lt hs19_run hs19_pc hs19_mem hs19_sp
          (by rw [hpres19 (by decide) (by decide), hN_x3])
          (by rw [hpres19 (by decide) (by decide), hN_x4])
          (by rw [hpres19 (by decide) (by decide), hN_x5])
          (by rw [hs19_reg, hs18_x6])
          (by rw [hs19_reg, hs18_other 7#5 (by decide), hs17_x7])
          (by rw [hpres19 (by decide) (by decide), hN_x8])
          (fun k hk1 hk2 => by
            have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
              intro h; have := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
            have hne7 : BitVec.ofNat 5 k ≠ 7#5 := by
              intro h; have := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
            exact (hpres19 hne6 hne7).trans (hN_saved k hk1 hk2))
          (by change s19.readReg64 (.gpr 18#5) = _; rw [hpres19 (by decide) (by decide)]; exact hN_x18)
          (by change s19.readReg64 (.gpr 30#5) = _; rw [hpres19 (by decide) (by decide)]; exact hN_x30)
      let evs_n := e.mkEvent iAddWdrStep sN :: e.mkEvent iSubRem s17 :: e.mkEvent iBLoop s18 :: evs_ih
      refine ⟨f, evs_n, ?_, ?_, ?_, hperm_ih, ?_, hret_ih⟩
      · refine dwalk_flat_step hN_run hf16 rfl rfl ?_; rw [← hs17]
        refine dwalk_flat_step hs17_run hf17 rfl rfl ?_; rw [← hs18]
        refine dwalk_flat_step hs18_run hf18 rfl rfl ?_; rw [← hs19]
        exact hw_ih
      · intro w hw
        obtain ⟨h1, h2, h3, h4⟩ := hok_ih w hw
        have ha16 : (e.mkEvent iAddWdrStep sN).accesses = [] := by rw [hmk]; rfl
        have ha17 : (e.mkEvent iSubRem s17).accesses = [] := by rw [hmk]; rfl
        have ha18 : (e.mkEvent iBLoop s18).accesses = [] := by rw [hmk]; rfl
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs_n, List.flatMap_cons, ha16, ha17, ha18, List.nil_append, h3]
        · simp only [evs_n, List.length_cons, h4]
      · intro herr
        obtain ⟨h1, h2, h3, h4⟩ := hov_ih herr
        have ha16 : (e.mkEvent iAddWdrStep sN).accesses = [] := by rw [hmk]; rfl
        have ha17 : (e.mkEvent iSubRem s17).accesses = [] := by rw [hmk]; rfl
        have ha18 : (e.mkEvent iBLoop s18).accesses = [] := by rw [hmk]; rfl
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs_n, List.flatMap_cons, ha16, ha17, ha18, List.nil_append, h3]
        · simp only [evs_n, List.length_cons, h4]
      · intro ev hev
        simp only [evs_n, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev
        · rw [hmk]; exact ⟨hN_sp, rfl⟩
        · rw [hmk]; exact ⟨hs17_sp, rfl⟩
        · rw [hmk]; exact ⟨hs18_sp, rfl⟩
        · exact hevs_ih ev hev
    -- Branch on validator_index equality
    by_cases heq : withdrawalValidatorIndex m a idx = namedValidatorIndex m a
    · have hcond : ConditionHolds .NE s3.pstate = false := by
        simp [ConditionHolds, hs3_z, heq]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 13)) := by
        rw [hs4, hst12.1, hcond]; simp only [Bool.false_eq_true, reduceIte, hs3_pc]; exact base_body_step e.base a.preset 12
      -- 13: ldr x9, [x7, #0x28]
      have hf13 : e.prog.fetchMem s4.mem s4.pc = some iLdrWdrAmt := by
        rw [hp, hs4_mem, hs4_pc]; simpa using fetch_body hloadp (j := 13) (by omega)
      have hea13 : s4.readReg64 (.gpr 7#5) + 0x28#64 = addr (withdrawalAddr a idx + 40) := by
        rw [hs4_reg, hs3_reg, hs2_other 7#5 (by decide), hs1_reg, hx7]; exact hea_wamt
      have hst13 := step_ldr_off e.prog s4 9#5 (by decide) 7#5 0x28#64 _ hea13
        (by rw [hs4_mem]; exact hcan_wamt)
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iLdrWdrAmt s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 14)) := by
        rw [hs5, hst13.1, hs4_pc]; exact base_body_step e.base a.preset 13
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst13.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst13.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst13.2.2.2.1]; exact hs4_sp
      have hs5_x9 : s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs5, hst13.2.2.2.2.2.1, hs4_mem]; exact hval_wamt
      have hs5_other : ∀ k : BitVec 5, k ≠ 9#5 → s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k) := by
        intro k hk; rw [hs5]; exact hst13.2.2.2.2.2.2 k hk
      -- 14: adds x8, x8, x9
      have hf14 : e.prog.fetchMem s5.mem s5.pc = some iAddsSum := by
        rw [hp, hs5_mem, hs5_pc]; simpa using fetch_body hloadp (j := 14) (by omega)
      have hst14 := step_adds_reg e.prog s5 8#5 (by decide) 8#5 9#5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iAddsSum s5 := ⟨_, rfl⟩
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 15)) := by
        rw [hs6, hst14.1, hs5_pc]; exact base_body_step e.base a.preset 14
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst14.2.1, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6, hst14.2.2.1]; exact hs5_run
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst14.2.2.2.1]; exact hs5_sp
      have hs6_other : ∀ k : BitVec 5, k ≠ 8#5 → s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := by
        intro k hk; rw [hs6]; exact hst14.2.2.2.2.2.2 k hk
      have hs6_x8 : s6.readReg64 (.gpr 8#5) =
          BitVec.ofNat 64 acc + BitVec.ofNat 64 (withdrawalAmount m a idx) := by
        rw [hs6, hst14.2.2.2.2.1, hs5_other 8#5 (by decide), hs4_reg, hs3_reg,
          hs2_other 8#5 (by decide), hs1_reg, hx8, hs5_x9]
      have hs6_c : s6.pstate.c = decide (2 ^ 64 ≤ acc + withdrawalAmount m a idx) := by
        rw [hs6, hst14.2.2.2.2.2.1, hs5_other 8#5 (by decide), hs4_reg, hs3_reg,
          hs2_other 8#5 (by decide), hs1_reg, hx8, hs5_x9]
        have hwamt_lt : withdrawalAmount m a idx < 2 ^ 64 := u64At_lt m _
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hwamt_lt]
      -- 15: b.hs +0x28
      have hf15 : e.prog.fetchMem s6.mem s6.pc = some iBcsErrOv := by
        rw [hp, hs6_mem, hs6_pc]; simpa using fetch_body hloadp (j := 15) (by omega)
      have hst15 := step_bcond e.prog s6 .CS 0x28#64
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iBcsErrOv s6 := ⟨_, rfl⟩
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7, hst15.2.1, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7, hst15.2.2.1]; exact hs6_run
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7, hst15.2.2.2.1]; exact hs6_sp
      have hs7_reg : ∀ k : BitVec 5, s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) := by
        intro k; rw [hs7]; exact hst15.2.2.2.2.2 k
      have hpres7 : ∀ {k : BitVec 5}, k ≠ 8#5 → k ≠ 9#5 →
          s7.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
        intro k hk8 hk9
        rw [hs7_reg, hs6_other k hk8, hs5_other k hk9, hs4_reg, hs3_reg, hs2_other k hk9, hs1_reg]
      have ha9 : (e.mkEvent iCbzLoop s).accesses = [] := by rw [hmk]; rfl
      have ha10 : (e.mkEvent iLdrWdrVal s1).accesses = [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrWdrVal, MemWidth.bytes]
        have hm : evalAddrMode s1 (.Offset (.gpr 7#5) 0x8#64) = (addr (withdrawalAddr a idx + 8), none) := by
          dsimp only [evalAddrMode]; rw [hea10]
        rw [hm]
      have ha11 : (e.mkEvent iCmpVal s2).accesses = [] := by rw [hmk]; rfl
      have ha12 : (e.mkEvent iBneNext s3).accesses = [] := by rw [hmk]; rfl
      have ha13 : (e.mkEvent iLdrWdrAmt s4).accesses = [⟨false, addr (withdrawalAddr a idx + 40), 8⟩] := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrWdrAmt, MemWidth.bytes]
        have hm : evalAddrMode s4 (.Offset (.gpr 7#5) 0x28#64) = (addr (withdrawalAddr a idx + 40), none) := by
          dsimp only [evalAddrMode]; rw [hea13]
        rw [hm]
      have ha14 : (e.mkEvent iAddsSum s5).accesses = [] := by rw [hmk]; rfl
      have ha15 : (e.mkEvent iBcsErrOv s6).accesses = [] := by rw [hmk]; rfl
      by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
      · have hcond_ov : ConditionHolds .CS s6.pstate = false := by
          simp [ConditionHolds, hs6_c, show ¬(2 ^ 64 ≤ acc + withdrawalAmount m a idx) by omega]
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 16)) := by
          rw [hs7, hst15.1, hcond_ov]; simp only [Bool.false_eq_true, reduceIte, hs6_pc]; exact base_body_step e.base a.preset 15
        have hs7_x8 : s7.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (acc + withdrawalAmount m a idx) := by
          rw [hs7_reg, hs6_x8, BitVec.ofNat_add]
        obtain ⟨f, evs_n, hw_n, hok_n, hov_n, hperm_n, hevs_n, hret_n⟩ :=
          hnext_cont s7 (acc + withdrawalAmount m a idx) hov hs7_run hs7_pc hs7_mem hs7_sp
            (by rw [hpres7 (by decide) (by decide), hx3])
            (by rw [hpres7 (by decide) (by decide), hx4])
            (by rw [hpres7 (by decide) (by decide), hx5])
            (by rw [hpres7 (by decide) (by decide), hx6])
            (by rw [hpres7 (by decide) (by decide), hx7])
            hs7_x8
            (fun k hk1 hk2 => by
              have hne8 : BitVec.ofNat 5 k ≠ 8#5 := by
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
              have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
              exact (hpres7 hne8 hne9).trans (hsaved k hk1 hk2))
            (by change s7.readReg64 (.gpr 18#5) = _; rw [hpres7 (by decide) (by decide)]; exact hx18)
            (by change s7.readReg64 (.gpr 30#5) = _; rw [hpres7 (by decide) (by decide)]; exact hx30)
        let evs := e.mkEvent iCbzLoop s :: e.mkEvent iLdrWdrVal s1 :: e.mkEvent iCmpVal s2 ::
          e.mkEvent iBneNext s3 :: e.mkEvent iLdrWdrAmt s4 :: e.mkEvent iAddsSum s5 ::
          e.mkEvent iBcsErrOv s6 :: evs_n
        refine ⟨f, evs, ?_, ?_, ?_, hperm_n, ?_, hret_n⟩
        · refine dwalk_flat_step hrun hf9 rfl rfl ?_; rw [← hs1]
          refine dwalk_flat_step hs1_run hf10 rfl rfl ?_; rw [← hs2]
          refine dwalk_flat_step hs2_run hf11 rfl rfl ?_; rw [← hs3]
          refine dwalk_flat_step hs3_run hf12 rfl rfl ?_; rw [← hs4]
          refine dwalk_flat_step hs4_run hf13 rfl rfl ?_; rw [← hs5]
          refine dwalk_flat_step hs5_run hf14 rfl rfl ?_; rw [← hs6]
          refine dwalk_flat_step hs6_run hf15 rfl rfl ?_; rw [← hs7]
          exact hw_n
        · intro w hw
          simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at hw
          obtain ⟨h1, h2, h3, h4⟩ := hok_n w hw
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte, List.flatMap_cons,
              ha9, ha10, ha11, ha12, ha13, ha14, ha15, List.nil_append, List.cons_append, h3]
          · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, h4]; omega
        · intro herr
          simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at herr
          obtain ⟨h1, h2, h3, h4⟩ := hov_n herr
          refine ⟨h1, h2, ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte, List.flatMap_cons,
              ha9, ha10, ha11, ha12, ha13, ha14, ha15, List.nil_append, List.cons_append, h3]
          · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, h4]; omega
        · intro ev hev
          simp only [evs, List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
          · rw [hmk]; exact ⟨hsp, rfl⟩
          · rw [hmk]; exact ⟨hs1_sp, rfl⟩
          · rw [hmk]; exact ⟨hs2_sp, rfl⟩
          · rw [hmk]; exact ⟨hs3_sp, rfl⟩
          · rw [hmk]; exact ⟨hs4_sp, rfl⟩
          · rw [hmk]; exact ⟨hs5_sp, rfl⟩
          · rw [hmk]; exact ⟨hs6_sp, rfl⟩
          · exact hevs_n ev hev
      · -- Overflow branch (`hov` false): jump to `errOv` (`bodyBase + 25`)
        have hcond_ov : ConditionHolds .CS s6.pstate = true := by
          simp [ConditionHolds, hs6_c, show 2 ^ 64 ≤ acc + withdrawalAmount m a idx by omega]
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 25)) := by
          rw [hs7, hst15.1, hcond_ov]; simp only [reduceIte, hs6_pc]; exact base_loop_bcs_ov e.base a.preset
        obtain ⟨f, evs_e, hw_e, hst_e, hmem_e, hacc_e, hlen_e, hperm_e, hevs_e, hret_e⟩ :=
          err_ov_eval e m a hadm_orig hp hmk s7 hs7_run hs7_pc hs7_mem hs7_sp
            (fun k hk1 hk2 => by
              have hne8 : BitVec.ofNat 5 k ≠ 8#5 := by
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
              have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
                intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
              exact (hpres7 hne8 hne9).trans (hsaved k hk1 hk2))
            (by change s7.readReg64 (.gpr 18#5) = _; rw [hpres7 (by decide) (by decide)]; exact hx18)
            (by change s7.readReg64 (.gpr 30#5) = _; rw [hpres7 (by decide) (by decide)]; exact hx30)
        let evs := e.mkEvent iCbzLoop s :: e.mkEvent iLdrWdrVal s1 :: e.mkEvent iCmpVal s2 ::
          e.mkEvent iBneNext s3 :: e.mkEvent iLdrWdrAmt s4 :: e.mkEvent iAddsSum s5 ::
          e.mkEvent iBcsErrOv s6 :: evs_e
        refine ⟨f, evs, ?_, ?_, ?_, hperm_e, ?_, hret_e⟩
        · refine dwalk_flat_step hrun hf9 rfl rfl ?_; rw [← hs1]
          refine dwalk_flat_step hs1_run hf10 rfl rfl ?_; rw [← hs2]
          refine dwalk_flat_step hs2_run hf11 rfl rfl ?_; rw [← hs3]
          refine dwalk_flat_step hs3_run hf12 rfl rfl ?_; rw [← hs4]
          refine dwalk_flat_step hs4_run hf13 rfl rfl ?_; rw [← hs5]
          refine dwalk_flat_step hs5_run hf14 rfl rfl ?_; rw [← hs6]
          refine dwalk_flat_step hs6_run hf15 rfl rfl ?_; rw [← hs7]
          exact hw_e
        · intro w hw
          simp only [withdrawnSumLoop, heq, hov, ↓reduceIte] at hw
          cases hw
        · intro _
          refine ⟨hst_e, hmem_e, ?_, ?_⟩
          · simp only [evs, expectedLoopAccesses, heq, hov, ↓reduceIte, List.flatMap_cons,
              ha9, ha10, ha11, ha12, ha13, ha14, ha15, List.nil_append, List.cons_append, hacc_e, List.append_nil]
          · simp only [evs, expectedLoopSteps, heq, hov, ↓reduceIte, List.length_cons, hlen_e]
        · intro ev hev
          simp only [evs, List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
          · rw [hmk]; exact ⟨hsp, rfl⟩
          · rw [hmk]; exact ⟨hs1_sp, rfl⟩
          · rw [hmk]; exact ⟨hs2_sp, rfl⟩
          · rw [hmk]; exact ⟨hs3_sp, rfl⟩
          · rw [hmk]; exact ⟨hs4_sp, rfl⟩
          · rw [hmk]; exact ⟨hs5_sp, rfl⟩
          · rw [hmk]; exact ⟨hs6_sp, rfl⟩
          · exact hevs_e ev hev
    · -- Non-matching validator (`heq` false): `b.ne` jumps to `bodyBase + 16`
      have hcond : ConditionHolds .NE s3.pstate = true := by
        simp [ConditionHolds, hs3_z, heq]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 16)) := by
        rw [hs4, hst12.1, hcond]; simp only [reduceIte, hs3_pc]; exact base_loop_bne_next e.base a.preset
      have hpres4 : ∀ {k : BitVec 5}, k ≠ 9#5 → s4.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
        intro k hk9
        rw [hs4_reg, hs3_reg, hs2_other k hk9, hs1_reg]
      obtain ⟨f, evs_n, hw_n, hok_n, hov_n, hperm_n, hevs_n, hret_n⟩ :=
        hnext_cont s4 acc hacc_lt hs4_run hs4_pc hs4_mem hs4_sp
          (by rw [hpres4 (by decide), hx3])
          (by rw [hpres4 (by decide), hx4])
          (by rw [hpres4 (by decide), hx5])
          (by rw [hpres4 (by decide), hx6])
          (by rw [hpres4 (by decide), hx7])
          (by rw [hpres4 (by decide), hx8])
          (fun k hk1 hk2 => by
            have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
              intro h; have := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
            exact (hpres4 hne9).trans (hsaved k hk1 hk2))
          (by change s4.readReg64 (.gpr 18#5) = _; rw [hpres4 (by decide)]; exact hx18)
          (by change s4.readReg64 (.gpr 30#5) = _; rw [hpres4 (by decide)]; exact hx30)
      have ha9 : (e.mkEvent iCbzLoop s).accesses = [] := by rw [hmk]; rfl
      have ha10 : (e.mkEvent iLdrWdrVal s1).accesses = [⟨false, addr (withdrawalAddr a idx + 8), 8⟩] := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrWdrVal, MemWidth.bytes]
        have hm : evalAddrMode s1 (.Offset (.gpr 7#5) 0x8#64) = (addr (withdrawalAddr a idx + 8), none) := by
          dsimp only [evalAddrMode]; rw [hea10]
        rw [hm]
      have ha11 : (e.mkEvent iCmpVal s2).accesses = [] := by rw [hmk]; rfl
      have ha12 : (e.mkEvent iBneNext s3).accesses = [] := by rw [hmk]; rfl
      let evs := e.mkEvent iCbzLoop s :: e.mkEvent iLdrWdrVal s1 ::
        e.mkEvent iCmpVal s2 :: e.mkEvent iBneNext s3 :: evs_n
      refine ⟨f, evs, ?_, ?_, ?_, hperm_n, ?_, hret_n⟩
      · refine dwalk_flat_step hrun hf9 rfl rfl ?_; rw [← hs1]
        refine dwalk_flat_step hs1_run hf10 rfl rfl ?_; rw [← hs2]
        refine dwalk_flat_step hs2_run hf11 rfl rfl ?_; rw [← hs3]
        refine dwalk_flat_step hs3_run hf12 rfl rfl ?_; rw [← hs4]
        exact hw_n
      · intro w hw
        simp only [withdrawnSumLoop, heq, ↓reduceIte] at hw
        obtain ⟨h1, h2, h3, h4⟩ := hok_n w hw
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs, expectedLoopAccesses, heq, ↓reduceIte, List.flatMap_cons,
            ha9, ha10, ha11, ha12, List.nil_append, List.cons_append, h3]
        · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
      · intro herr
        simp only [withdrawnSumLoop, heq, ↓reduceIte] at herr
        obtain ⟨h1, h2, h3, h4⟩ := hov_n herr
        refine ⟨h1, h2, ?_, ?_⟩
        · simp only [evs, expectedLoopAccesses, heq, ↓reduceIte, List.flatMap_cons,
            ha9, ha10, ha11, ha12, List.nil_append, List.cons_append, h3]
        · simp only [evs, expectedLoopSteps, heq, ↓reduceIte, List.length_cons, h4]; omega
      · intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | hev
        · rw [hmk]; exact ⟨hsp, rfl⟩
        · rw [hmk]; exact ⟨hs1_sp, rfl⟩
        · rw [hmk]; exact ⟨hs2_sp, rfl⟩
        · rw [hmk]; exact ⟨hs3_sp, rfl⟩
        · exact hevs_n ev hev

/-! ### Top-Level Simulation (`eval_fn`) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : machine.admissible e m a) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Returned e f := by
  obtain ⟨⟨_, hbase⟩, ⟨v, hv, hvp, himg⟩⟩ := hadm
  have hvw : variantWords v = presetWords a.preset := variantWords_eq_presetWords hv hvp
  have hp : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList := by
    rw [himg.1, hvw]
  have htext : e.textBytes = 4 * (presetWords a.preset).size := by
    rw [himg.2.1, hvw]
  have hmk : e.mkEvent = mkEv := himg.2.2.1
  have heo : e.entryOffset = 0 := himg.2.2.2
  have hload := hbase.loaded
  have hmem_m := hbase.memory
  have hrp := hbase.readPerm
  have hrun : e.state.status = .Running := hbase.running
  have hpc0 : e.state.pc = e.base := by
    simpa [heo] using hbase.pc
  have hloadp : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hload
  have hargs := hbase.argRegs
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.state :=
    hargs 0 (by dsimp [argsList, GetBuilderBalanceAfterWithdrawals.argsList]; omega)
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.builderIndex :=
    hargs 1 (by dsimp [argsList, GetBuilderBalanceAfterWithdrawals.argsList]; omega)
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.withdrawals :=
    hargs 2 (by dsimp [argsList, GetBuilderBalanceAfterWithdrawals.argsList]; omega)
  have hx3 : e.state.readReg64 (.gpr 3#5) = addr a.out :=
    hargs 3 (by dsimp [argsList, GetBuilderBalanceAfterWithdrawals.argsList]; omega)
  have hent_orig := hent
  obtain ⟨_, hfit_st, _, _, hfit_part, _, hfit_bi, _, hfit_w, _, hfit_out, _⟩ := hent
  have hbo_off_lt : buildersOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hbc_off_lt : buildersCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hcan_bi : e.state.mem.canRead (addr a.builderIndex) 8 = true :=
    canRead8_within hrp (within_builder_idx hfit_bi)
  have hcan_bo : e.state.mem.canRead (addr (a.state + buildersOffset a.preset)) 8 = true :=
    canRead8_within hrp (within_state_field hfit_st _ hbo_off_lt)
  have hcan_bc : e.state.mem.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true :=
    canRead8_within hrp (within_state_field hfit_st _ hbc_off_lt)
  have hcan_wc : e.state.mem.canRead (addr (a.withdrawals + 16)) 8 = true :=
    canRead8_within hrp (within_wdr_cnt hfit_w)
  have hval_bi : e.state.mem.read64 (addr a.builderIndex) = BitVec.ofNat 64 (builderIndexVal m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hval_bo : e.state.mem.read64 (addr (a.state + buildersOffset a.preset)) =
      BitVec.ofNat 64 (buildersPartOffset m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hval_bc : e.state.mem.read64 (addr (a.state + buildersCountOffset a.preset)) =
      BitVec.ofNat 64 (buildersCount m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hval_wc : e.state.mem.read64 (addr (a.withdrawals + 16)) =
      BitVec.ofNat 64 (withdrawalsCount m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_m, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (u64At_lt m _)).symm
  have hea_bo : addr a.state + BitVec.ofNat 64 (buildersOffset a.preset) =
      addr (a.state + buildersOffset a.preset) := by
    apply addr_add_nat; unfold Fits at hfit_st; omega
  have hea_bc : addr a.state + BitVec.ofNat 64 (buildersCountOffset a.preset) =
      addr (a.state + buildersCountOffset a.preset) := by
    apply addr_add_nat; unfold Fits at hfit_st; omega
  have hea_wc : addr a.withdrawals + 0x10#64 = addr (a.withdrawals + 16) :=
    addr_add_wrap _ 16
  have hea_w0 : addr a.withdrawals + (0x18#12 : BitVec 12).zeroExtend 64 =
      addr (withdrawalAddr a 0) := by
    have h18 : (0x18#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 24 := by decide
    rw [h18, addr_add_wrap]
    simp [withdrawalAddr, withdrawalStride]
  -- Prefix reaching `bodyBase a.preset` (`add x5, x0, x5`)
  have hprefix : ∃ sB evs_pre,
      DPrefix e.prog e.mkEvent e.state sB evs_pre ∧
      sB.status = .Running ∧
      sB.pc = e.base + BitVec.ofNat 64 (4 * bodyBase a.preset) ∧
      sB.mem = e.state.mem ∧
      sB.sp = e.state.sp ∧
      sB.readReg64 (.gpr 0#5) = addr a.state ∧
      sB.readReg64 (.gpr 2#5) = addr a.withdrawals ∧
      sB.readReg64 (.gpr 3#5) = addr a.out ∧
      sB.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (builderIndexVal m a) ∧
      sB.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (buildersPartOffset m a) ∧
      sB.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (buildersCount m a) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → sB.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sB.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      sB.readReg64 (argReg 30) = ret e ∧
      evs_pre.flatMap Event.accesses =
        [⟨false, addr a.builderIndex, 8⟩,
         ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
         ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] ∧
      evs_pre.length = bodyBase a.preset ∧
      (∀ ev ∈ evs_pre, ev.low = e.state.sp ∧ ev.target = none) := by
    cases hpr : a.preset
    · -- Mainnet: 7 words (0..6)
      have hsz0 : (presetWords .mainnet).size = 36 := words0_size
      have hloadm : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := by
        simpa [presetWords, hpr] using hloadp
      -- 0: ldr x4, [x1]
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrBIdx := by
        rw [hp, hpr, hpc0]; simpa [presetWords] using (fetch_word_at e.base words0 e.state.mem hloadm ⟨0, by decide⟩).trans dec_m0
      have hea0 : e.state.readReg64 (.gpr 1#5) + 0#64 = addr a.builderIndex := by rw [hx1, BitVec.add_zero]
      have hst0 := step_ldr_off e.prog e.state 4#5 (by decide) 1#5 0#64 _ hea0 hcan_bi
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrBIdx e.state := ⟨_, rfl⟩
      have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1, hst0.1, hpc0]
      have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1]
      have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
      have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]
      have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
        rw [hs1, hst0.2.2.2.2.2.1]; exact hval_bi
      have hs1_other : ∀ k : BitVec 5, k ≠ 4#5 → s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
        intro k hk; rw [hs1]; exact hst0.2.2.2.2.2.2 k hk
      -- 1: movz x16, #0xc4f8
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some imMovzPtr := by
        rw [hp, hpr, hs1_mem, hs1_pc]; simpa [presetWords] using (fetch_word_at e.base words0 e.state.mem hloadm ⟨1, by decide⟩).trans dec_m1
      have hst1 := step_movz e.prog s1 16#5 (by decide) 0xc4f8#16 0
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst imMovzPtr s1 := ⟨_, rfl⟩
      have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2, hst1.1, hs1_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
      have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
      have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
      have hs2_x16 : s2.readReg64 (.gpr 16#5) = 0xc4f8#64 := by rw [hs2, hst1.2.2.2.2.2.1]; decide
      have hs2_other : ∀ k : BitVec 5, k ≠ 16#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := by
        intro k hk; rw [hs2]; exact hst1.2.2.2.2.2.2 k hk
      -- 2: movk x16, #0x29, lsl #16
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some imMovk := by
        rw [hp, hpr, hs2_mem, hs2_pc]; simpa [presetWords] using (fetch_word_at e.base words0 e.state.mem hloadm ⟨2, by decide⟩).trans dec_m2
      have hst2 := step_movk e.prog s2 16#5 (by decide) 0x29#16 16
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imMovk s2 := ⟨_, rfl⟩
      have hs3_pc : s3.pc = e.base + 0x0c#64 := by rw [hs3, hst2.1, hs2_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
      have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
      have hs3_x16 : s3.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersOffset .mainnet) := by
        rw [hs3, hst2.2.2.2.2.2.1, hs2_x16]; decide
      have hs3_other : ∀ k : BitVec 5, k ≠ 16#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := by
        intro k hk; rw [hs3]; exact hst2.2.2.2.2.2.2 k hk
      -- 3: ldr x5, [x0, x16]
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some imLdrPtr := by
        rw [hp, hpr, hs3_mem, hs3_pc]; simpa [presetWords] using (fetch_word_at e.base words0 e.state.mem hloadm ⟨3, by decide⟩).trans dec_m3
      have hea3 : s3.readReg64 (.gpr 0#5) + (s3.readReg64 (.gpr 16#5) <<< 0) =
          addr (a.state + buildersOffset a.preset) := by
        rw [hs3_other 0#5 (by decide), hs2_other 0#5 (by decide), hs1_other 0#5 (by decide),
          hx0, hs3_x16, BitVec.shiftLeft_zero, hpr]
        simpa [hpr] using hea_bo
      have hst3 := step_ldr_reg e.prog s3 5#5 (by decide) 0#5 16#5 0 _ hea3
        (by rw [hs3_mem]; exact hcan_bo)
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imLdrPtr s3 := ⟨_, rfl⟩
      have hs4_pc : s4.pc = e.base + 0x10#64 := by rw [hs4, hst3.1, hs3_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4, hst3.2.1, hs3_mem]
      have hs4_run : s4.status = .Running := by rw [hs4, hst3.2.2.1]; exact hs3_run
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4, hst3.2.2.2.1]; exact hs3_sp
      have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
        rw [hs4, hst3.2.2.2.2.2.1, hs3_mem]; exact hval_bo
      have hs4_other : ∀ k : BitVec 5, k ≠ 5#5 → s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) := by
        intro k hk; rw [hs4]; exact hst3.2.2.2.2.2.2 k hk
      -- 4: movz x16, #0xc500
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some imMovzCnt := by
        rw [hp, hpr, hs4_mem, hs4_pc]; simpa [presetWords] using (fetch_word_at e.base words0 e.state.mem hloadm ⟨4, by decide⟩).trans dec_m4
      have hst4 := step_movz e.prog s4 16#5 (by decide) 0xc500#16 0
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imMovzCnt s4 := ⟨_, rfl⟩
      have hs5_pc : s5.pc = e.base + 0x14#64 := by rw [hs5, hst4.1, hs4_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5, hst4.2.1, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5, hst4.2.2.1]; exact hs4_run
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5, hst4.2.2.2.1]; exact hs4_sp
      have hs5_x16 : s5.readReg64 (.gpr 16#5) = 0xc500#64 := by rw [hs5, hst4.2.2.2.2.2.1]; decide
      have hs5_other : ∀ k : BitVec 5, k ≠ 16#5 → s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k) := by
        intro k hk; rw [hs5]; exact hst4.2.2.2.2.2.2 k hk
      -- 5: movk x16, #0x29, lsl #16
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some imMovk := by
        rw [hp, hpr, hs5_mem, hs5_pc]; simpa [presetWords] using (fetch_word_at e.base words0 e.state.mem hloadm ⟨5, by decide⟩).trans dec_m5
      have hst5 := step_movk e.prog s5 16#5 (by decide) 0x29#16 16
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imMovk s5 := ⟨_, rfl⟩
      have hs6_pc : s6.pc = e.base + 0x18#64 := by rw [hs6, hst5.1, hs5_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6, hst5.2.1, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6, hst5.2.2.1]; exact hs5_run
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6, hst5.2.2.2.1]; exact hs5_sp
      have hs6_x16 : s6.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersCountOffset .mainnet) := by
        rw [hs6, hst5.2.2.2.2.2.1, hs5_x16]; decide
      have hs6_other : ∀ k : BitVec 5, k ≠ 16#5 → s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) := by
        intro k hk; rw [hs6]; exact hst5.2.2.2.2.2.2 k hk
      -- 6: ldr x6, [x0, x16]
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some imLdrCnt := by
        rw [hp, hpr, hs6_mem, hs6_pc]; simpa [presetWords] using (fetch_word_at e.base words0 e.state.mem hloadm ⟨6, by decide⟩).trans dec_m6
      have hea6 : s6.readReg64 (.gpr 0#5) + (s6.readReg64 (.gpr 16#5) <<< 0) =
          addr (a.state + buildersCountOffset a.preset) := by
        rw [hs6_other 0#5 (by decide), hs5_other 0#5 (by decide), hs4_other 0#5 (by decide),
          hs3_other 0#5 (by decide), hs2_other 0#5 (by decide), hs1_other 0#5 (by decide),
          hx0, hs6_x16, BitVec.shiftLeft_zero, hpr]
        simpa [hpr] using hea_bc
      have hst6 := step_ldr_reg e.prog s6 6#5 (by decide) 0#5 16#5 0 _ hea6
        (by rw [hs6_mem]; exact hcan_bc)
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst imLdrCnt s6 := ⟨_, rfl⟩
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * bodyBase a.preset) := by
        rw [hs7, hst6.1, hs6_pc, hpr]; dsimp only [bodyBase]; bv_omega
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7, hst6.2.1, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7, hst6.2.2.1]; exact hs6_run
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7, hst6.2.2.2.1]; exact hs6_sp
      have hs7_x6 : s7.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs7, hst6.2.2.2.2.2.1, hs6_mem]; exact hval_bc
      have hs7_other : ∀ k : BitVec 5, k ≠ 6#5 → s7.readReg64 (.gpr k) = s6.readReg64 (.gpr k) := by
        intro k hk; rw [hs7]; exact hst6.2.2.2.2.2.2 k hk
      have hpres7 : ∀ {k : BitVec 5}, k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 → k ≠ 16#5 →
          s7.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
        intro k hk4 hk5 hk6 hk16
        rw [hs7_other k hk6, hs6_other k hk16, hs5_other k hk16, hs4_other k hk5,
          hs3_other k hk16, hs2_other k hk16, hs1_other k hk4]
      let evs_m := [e.mkEvent iLdrBIdx e.state, e.mkEvent imMovzPtr s1, e.mkEvent imMovk s2,
        e.mkEvent imLdrPtr s3, e.mkEvent imMovzCnt s4, e.mkEvent imMovk s5, e.mkEvent imLdrCnt s6]
      refine ⟨s7, evs_m, ?_, hs7_run, by rw [← hpr]; exact hs7_pc, hs7_mem, hs7_sp,
        by rw [hpres7 (by decide) (by decide) (by decide) (by decide), hx0],
        by rw [hpres7 (by decide) (by decide) (by decide) (by decide), hx2],
        by rw [hpres7 (by decide) (by decide) (by decide) (by decide), hx3],
        ?_, ?_, hs7_x6, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine DPrefix.step hrun hf0 rfl rfl ?_; rw [← hs1]
        refine DPrefix.step hs1_run hf1 rfl rfl ?_; rw [← hs2]
        refine DPrefix.step hs2_run hf2 rfl rfl ?_; rw [← hs3]
        refine DPrefix.step hs3_run hf3 rfl rfl ?_; rw [← hs4]
        refine DPrefix.step hs4_run hf4 rfl rfl ?_; rw [← hs5]
        refine DPrefix.step hs5_run hf5 rfl rfl ?_; rw [← hs6]
        refine DPrefix.step hs6_run hf6 rfl rfl ?_; rw [← hs7]
        exact DPrefix.nil
      · rw [hs7_other 4#5 (by decide), hs6_other 4#5 (by decide), hs5_other 4#5 (by decide),
          hs4_other 4#5 (by decide), hs3_other 4#5 (by decide), hs2_other 4#5 (by decide), hs1_x4]
      · rw [hs7_other 5#5 (by decide), hs6_other 5#5 (by decide), hs5_other 5#5 (by decide), hs4_x5]
      · intro k hk1 hk2
        have hne : ∀ (t : Nat), t < 19 → (BitVec.ofNat 5 k) ≠ BitVec.ofNat 5 t := by
          intro t ht h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        change s7.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
        exact hpres7 (hne 4 (by omega)) (hne 5 (by omega)) (hne 6 (by omega)) (hne 16 (by omega))
      · change s7.readReg64 (.gpr 18#5) = _
        exact hpres7 (by decide) (by decide) (by decide) (by decide)
      · change s7.readReg64 (.gpr 30#5) = _
        exact hpres7 (by decide) (by decide) (by decide) (by decide)
      · have ha0 : (e.mkEvent iLdrBIdx e.state).accesses = [⟨false, addr a.builderIndex, 8⟩] := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrBIdx, MemWidth.bytes]
          have hm : evalAddrMode e.state (.Offset (.gpr 1#5) 0#64) = (addr a.builderIndex, none) := by
            dsimp only [evalAddrMode]; rw [hea0]
          rw [hm]
        have ha1 : (e.mkEvent imMovzPtr s1).accesses = [] := by rw [hmk]; rfl
        have ha2 : (e.mkEvent imMovk s2).accesses = [] := by rw [hmk]; rfl
        have ha3 : (e.mkEvent imLdrPtr s3).accesses = [⟨false, addr (a.state + buildersOffset a.preset), 8⟩] := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, imLdrPtr, MemWidth.bytes]
          have hm : evalAddrMode s3 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
              (addr (a.state + buildersOffset a.preset), none) := by
            dsimp only [evalAddrMode, extendVal]; rw [hea3]
          rw [hm]
        have ha4 : (e.mkEvent imMovzCnt s4).accesses = [] := by rw [hmk]; rfl
        have ha5 : (e.mkEvent imMovk s5).accesses = [] := by rw [hmk]; rfl
        have ha6 : (e.mkEvent imLdrCnt s6).accesses = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, imLdrCnt, MemWidth.bytes]
          have hm : evalAddrMode s6 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
              (addr (a.state + buildersCountOffset a.preset), none) := by
            dsimp only [evalAddrMode, extendVal]; rw [hea6]
          rw [hm]
        simp only [evs_m, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, ha3, ha4, ha5, ha6, List.nil_append, List.cons_append, List.append_nil, hpr]
      · rfl
      · intro ev hev
        simp only [evs_m, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hmk]; exact ⟨rfl, rfl⟩
        · rw [hmk]; exact ⟨hs1_sp, rfl⟩
        · rw [hmk]; exact ⟨hs2_sp, rfl⟩
        · rw [hmk]; exact ⟨hs3_sp, rfl⟩
        · rw [hmk]; exact ⟨hs4_sp, rfl⟩
        · rw [hmk]; exact ⟨hs5_sp, rfl⟩
        · rw [hmk]; exact ⟨hs6_sp, rfl⟩
    · -- Minimal: 3 words (0..2)
      have hsz1 : (presetWords .minimal).size = 32 := words1_size
      have hloadn : (Arm64.Program.ofWords e.base words1.toList).CodeLoaded e.state.mem := by
        simpa [presetWords, hpr] using hloadp
      -- 0: ldr x4, [x1]
      have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrBIdx := by
        rw [hp, hpr, hpc0]; simpa [presetWords] using (fetch_word_at e.base words1 e.state.mem hloadn ⟨0, by decide⟩).trans dec_n0
      have hea0 : e.state.readReg64 (.gpr 1#5) + 0#64 = addr a.builderIndex := by rw [hx1, BitVec.add_zero]
      have hst0 := step_ldr_off e.prog e.state 4#5 (by decide) 1#5 0#64 _ hea0 hcan_bi
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrBIdx e.state := ⟨_, rfl⟩
      have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1, hst0.1, hpc0]
      have hs1_mem : s1.mem = e.state.mem := by rw [hs1, hst0.2.1]
      have hs1_run : s1.status = .Running := by rw [hs1, hst0.2.2.1]; exact hrun
      have hs1_sp : s1.sp = e.state.sp := by rw [hs1, hst0.2.2.2.1]
      have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
        rw [hs1, hst0.2.2.2.2.2.1]; exact hval_bi
      have hs1_other : ∀ k : BitVec 5, k ≠ 4#5 → s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
        intro k hk; rw [hs1]; exact hst0.2.2.2.2.2.2 k hk
      -- 1: ldr x5, [x0, #0x2978]
      have hf1 : e.prog.fetchMem s1.mem s1.pc = some inLdrPtr := by
        rw [hp, hpr, hs1_mem, hs1_pc]; simpa [presetWords] using (fetch_word_at e.base words1 e.state.mem hloadn ⟨1, by decide⟩).trans dec_n1
      have hea1 : s1.readReg64 (.gpr 0#5) + 0x2978#64 = addr (a.state + buildersOffset a.preset) := by
        rw [hs1_other 0#5 (by decide), hx0, hpr]
        simpa [hpr, buildersOffset] using hea_bo
      have hst1 := step_ldr_off e.prog s1 5#5 (by decide) 0#5 0x2978#64 _ hea1
        (by rw [hs1_mem]; exact hcan_bo)
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst inLdrPtr s1 := ⟨_, rfl⟩
      have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2, hst1.1, hs1_pc]; exact base_add_eq e.base _ _ _ rfl
      have hs2_mem : s2.mem = e.state.mem := by rw [hs2, hst1.2.1, hs1_mem]
      have hs2_run : s2.status = .Running := by rw [hs2, hst1.2.2.1]; exact hs1_run
      have hs2_sp : s2.sp = e.state.sp := by rw [hs2, hst1.2.2.2.1]; exact hs1_sp
      have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
        rw [hs2, hst1.2.2.2.2.2.1, hs1_mem]; exact hval_bo
      have hs2_other : ∀ k : BitVec 5, k ≠ 5#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) := by
        intro k hk; rw [hs2]; exact hst1.2.2.2.2.2.2 k hk
      -- 2: ldr x6, [x0, #0x2980]
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some inLdrCnt := by
        rw [hp, hpr, hs2_mem, hs2_pc]; simpa [presetWords] using (fetch_word_at e.base words1 e.state.mem hloadn ⟨2, by decide⟩).trans dec_n2
      have hea2 : s2.readReg64 (.gpr 0#5) + 0x2980#64 = addr (a.state + buildersCountOffset a.preset) := by
        rw [hs2_other 0#5 (by decide), hs1_other 0#5 (by decide), hx0, hpr]
        simpa [hpr, buildersCountOffset, buildersOffset] using hea_bc
      have hst2 := step_ldr_off e.prog s2 6#5 (by decide) 0#5 0x2980#64 _ hea2
        (by rw [hs2_mem]; exact hcan_bc)
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst inLdrCnt s2 := ⟨_, rfl⟩
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * bodyBase a.preset) := by
        rw [hs3, hst2.1, hs2_pc, hpr]; dsimp only [bodyBase]; bv_omega
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3, hst2.2.1, hs2_mem]
      have hs3_run : s3.status = .Running := by rw [hs3, hst2.2.2.1]; exact hs2_run
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3, hst2.2.2.2.1]; exact hs2_sp
      have hs3_x6 : s3.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (buildersCount m a) := by
        rw [hs3, hst2.2.2.2.2.2.1, hs2_mem]; exact hval_bc
      have hs3_other : ∀ k : BitVec 5, k ≠ 6#5 → s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) := by
        intro k hk; rw [hs3]; exact hst2.2.2.2.2.2.2 k hk
      have hpres3 : ∀ {k : BitVec 5}, k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 →
          s3.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
        intro k hk4 hk5 hk6
        rw [hs3_other k hk6, hs2_other k hk5, hs1_other k hk4]
      let evs_n := [e.mkEvent iLdrBIdx e.state, e.mkEvent inLdrPtr s1, e.mkEvent inLdrCnt s2]
      refine ⟨s3, evs_n, ?_, hs3_run, by rw [← hpr]; exact hs3_pc, hs3_mem, hs3_sp,
        by rw [hpres3 (by decide) (by decide) (by decide), hx0],
        by rw [hpres3 (by decide) (by decide) (by decide), hx2],
        by rw [hpres3 (by decide) (by decide) (by decide), hx3],
        ?_, ?_, hs3_x6, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine DPrefix.step hrun hf0 rfl rfl ?_; rw [← hs1]
        refine DPrefix.step hs1_run hf1 rfl rfl ?_; rw [← hs2]
        refine DPrefix.step hs2_run hf2 rfl rfl ?_; rw [← hs3]
        exact DPrefix.nil
      · rw [hs3_other 4#5 (by decide), hs2_other 4#5 (by decide), hs1_x4]
      · rw [hs3_other 5#5 (by decide), hs2_x5]
      · intro k hk1 hk2
        have hne : ∀ (t : Nat), t < 19 → (BitVec.ofNat 5 k) ≠ BitVec.ofNat 5 t := by
          intro t ht h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
        change s3.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
        exact hpres3 (hne 4 (by omega)) (hne 5 (by omega)) (hne 6 (by omega))
      · change s3.readReg64 (.gpr 18#5) = _
        exact hpres3 (by decide) (by decide) (by decide)
      · change s3.readReg64 (.gpr 30#5) = _
        exact hpres3 (by decide) (by decide) (by decide)
      · have ha0 : (e.mkEvent iLdrBIdx e.state).accesses = [⟨false, addr a.builderIndex, 8⟩] := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrBIdx, MemWidth.bytes]
          have hm : evalAddrMode e.state (.Offset (.gpr 1#5) 0#64) = (addr a.builderIndex, none) := by
            dsimp only [evalAddrMode]; rw [hea0]
          rw [hm]
        have ha1 : (e.mkEvent inLdrPtr s1).accesses = [⟨false, addr (a.state + buildersOffset a.preset), 8⟩] := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, inLdrPtr, MemWidth.bytes]
          have hm : evalAddrMode s1 (.Offset (.gpr 0#5) 0x2978#64) =
              (addr (a.state + buildersOffset a.preset), none) := by
            dsimp only [evalAddrMode]; rw [hea1]
          rw [hm]
        have ha2 : (e.mkEvent inLdrCnt s2).accesses = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
          rw [hmk]; dsimp only [mkEv, dataAccesses, inLdrCnt, MemWidth.bytes]
          have hm : evalAddrMode s2 (.Offset (.gpr 0#5) 0x2980#64) =
              (addr (a.state + buildersCountOffset a.preset), none) := by
            dsimp only [evalAddrMode]; rw [hea2]
          rw [hm]
        simp only [evs_n, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, List.nil_append, List.cons_append, List.append_nil, hpr]
      · rfl
      · intro ev hev
        simp only [evs_n, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl
        · rw [hmk]; exact ⟨rfl, rfl⟩
        · rw [hmk]; exact ⟨hs1_sp, rfl⟩
        · rw [hmk]; exact ⟨hs2_sp, rfl⟩
  obtain ⟨sB, evs_pre, hw_pre, hB_run, hB_pc, hB_mem, hB_sp, hB_x0, hB_x2, hB_x3,
      hB_x4, hB_x5, hB_x6, hB_saved, hB_x18, hB_x30, hB_acc, hB_len, hB_evs⟩ := hprefix
  -- Body 0: add x5, x0, x5
  have hfB0 : e.prog.fetchMem sB.mem sB.pc = some iAddBase := by
    rw [hp, hB_mem, hB_pc]; simpa using fetch_body hloadp (j := 0) (by omega)
  have hstB0 := step_add_reg e.prog sB 5#5 (by decide) 0#5 5#5
  obtain ⟨sB1, hsB1⟩ : ∃ sB1, sB1 = e.prog.evalInst iAddBase sB := ⟨_, rfl⟩
  have hsB1_pc : sB1.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 1)) := by
    rw [hsB1, hstB0.1, hB_pc]; exact base_body_step e.base a.preset 0
  have hsB1_mem : sB1.mem = e.state.mem := by rw [hsB1, hstB0.2.1, hB_mem]
  have hsB1_run : sB1.status = .Running := by rw [hsB1, hstB0.2.2.1]; exact hB_run
  have hsB1_sp : sB1.sp = e.state.sp := by rw [hsB1, hstB0.2.2.2.1]; exact hB_sp
  have hsB1_x5 : sB1.readReg64 (.gpr 5#5) = addr (a.state + buildersPartOffset m a) := by
    rw [hsB1, hstB0.2.2.2.2.2.1, hB_x0, hB_x5]
    exact addr_add_wrap a.state (buildersPartOffset m a)
  have hsB1_other : ∀ k : BitVec 5, k ≠ 5#5 → sB1.readReg64 (.gpr k) = sB.readReg64 (.gpr k) := by
    intro k hk; rw [hsB1]; exact hstB0.2.2.2.2.2.2 k hk
  -- Body 1: cmp x4, x6
  have hfB1 : e.prog.fetchMem sB1.mem sB1.pc = some iCmpIdx := by
    rw [hp, hsB1_mem, hsB1_pc]; simpa using fetch_body hloadp (j := 1) (by omega)
  have hstB1 := step_subs_xzr e.prog sB1 4#5 6#5
  obtain ⟨sB2, hsB2⟩ : ∃ sB2, sB2 = e.prog.evalInst iCmpIdx sB1 := ⟨_, rfl⟩
  have hsB2_pc : sB2.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 2)) := by
    rw [hsB2, hstB1.1, hsB1_pc]; exact base_body_step e.base a.preset 1
  have hsB2_mem : sB2.mem = e.state.mem := by rw [hsB2, hstB1.2.1, hsB1_mem]
  have hsB2_run : sB2.status = .Running := by rw [hsB2, hstB1.2.2.1]; exact hsB1_run
  have hsB2_sp : sB2.sp = e.state.sp := by rw [hsB2, hstB1.2.2.2.1]; exact hsB1_sp
  have hsB2_reg : ∀ k : BitVec 5, sB2.readReg64 (.gpr k) = sB1.readReg64 (.gpr k) := by
    intro k; rw [hsB2]; exact hstB1.2.2.2.2.2.2 k
  have hsB2_c : sB2.pstate.c = decide (buildersCount m a ≤ builderIndexVal m a) := by
    rw [hsB2, hstB1.2.2.2.2.2.1, hsB1_other 6#5 (by decide), hsB1_other 4#5 (by decide), hB_x6, hB_x4]
    have hbc_lt : buildersCount m a < 2 ^ 64 := u64At_lt m _
    have hbi_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbc_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbi_lt]
  -- Body 2: b.hs +0x64
  have hfB2 : e.prog.fetchMem sB2.mem sB2.pc = some iBhsErrIdx := by
    rw [hp, hsB2_mem, hsB2_pc]; simpa using fetch_body hloadp (j := 2) (by omega)
  have hstB2 := step_bcond e.prog sB2 .CS 0x64#64
  obtain ⟨sB3, hsB3⟩ : ∃ sB3, sB3 = e.prog.evalInst iBhsErrIdx sB2 := ⟨_, rfl⟩
  have hsB3_mem : sB3.mem = e.state.mem := by rw [hsB3, hstB2.2.1, hsB2_mem]
  have hsB3_run : sB3.status = .Running := by rw [hsB3, hstB2.2.2.1]; exact hsB2_run
  have hsB3_sp : sB3.sp = e.state.sp := by rw [hsB3, hstB2.2.2.2.1]; exact hsB2_sp
  have hsB3_reg : ∀ k : BitVec 5, sB3.readReg64 (.gpr k) = sB2.readReg64 (.gpr k) := by
    intro k; rw [hsB3]; exact hstB2.2.2.2.2.2 k
  have haB0 : (e.mkEvent iAddBase sB).accesses = [] := by rw [hmk]; rfl
  have haB1 : (e.mkEvent iCmpIdx sB1).accesses = [] := by rw [hmk]; rfl
  have haB2 : (e.mkEvent iBhsErrIdx sB2).accesses = [] := by rw [hmk]; rfl
  by_cases hlt : builderIndexVal m a < buildersCount m a
  · have hcond_idx : ConditionHolds .CS sB2.pstate = false := by
      simp [ConditionHolds, hsB2_c, show ¬(buildersCount m a ≤ builderIndexVal m a) by omega]
    have hsB3_pc : sB3.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 3)) := by
      rw [hsB3, hstB2.1, hcond_idx]; simp only [Bool.false_eq_true, reduceIte, hsB2_pc]; exact base_body_step e.base a.preset 2
    -- Body 3: mov x6, #0x60
    have hfB3 : e.prog.fetchMem sB3.mem sB3.pc = some iMov60 := by
      rw [hp, hsB3_mem, hsB3_pc]; simpa using fetch_body hloadp (j := 3) (by omega)
    have hstB3 := step_movz e.prog sB3 6#5 (by decide) 0x60#16 0
    obtain ⟨sB4, hsB4⟩ : ∃ sB4, sB4 = e.prog.evalInst iMov60 sB3 := ⟨_, rfl⟩
    have hsB4_pc : sB4.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 4)) := by
      rw [hsB4, hstB3.1, hsB3_pc]; exact base_body_step e.base a.preset 3
    have hsB4_mem : sB4.mem = e.state.mem := by rw [hsB4, hstB3.2.1, hsB3_mem]
    have hsB4_run : sB4.status = .Running := by rw [hsB4, hstB3.2.2.1]; exact hsB3_run
    have hsB4_sp : sB4.sp = e.state.sp := by rw [hsB4, hstB3.2.2.2.1]; exact hsB3_sp
    have hsB4_x6 : sB4.readReg64 (.gpr 6#5) = 0x60#64 := by rw [hsB4, hstB3.2.2.2.2.2.1]; decide
    have hsB4_other : ∀ k : BitVec 5, k ≠ 6#5 → sB4.readReg64 (.gpr k) = sB3.readReg64 (.gpr k) := by
      intro k hk; rw [hsB4]; exact hstB3.2.2.2.2.2.2 k hk
    -- Body 4: madd x5, x4, x6, x5
    have hfB4 : e.prog.fetchMem sB4.mem sB4.pc = some iMadd := by
      rw [hp, hsB4_mem, hsB4_pc]; simpa using fetch_body hloadp (j := 4) (by omega)
    have hstB4 := step_madd e.prog sB4 5#5 4#5 6#5 5#5 (by decide)
    obtain ⟨sB5, hsB5⟩ : ∃ sB5, sB5 = e.prog.evalInst iMadd sB4 := ⟨_, rfl⟩
    have hsB5_pc : sB5.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 5)) := by
      rw [hsB5, hstB4.1, hsB4_pc]; exact base_body_step e.base a.preset 4
    have hsB5_mem : sB5.mem = e.state.mem := by rw [hsB5, hstB4.2.1, hsB4_mem]
    have hsB5_run : sB5.status = .Running := by rw [hsB5, hstB4.2.2.1]; exact hsB4_run
    have hsB5_sp : sB5.sp = e.state.sp := by rw [hsB5, hstB4.2.2.2.1]; exact hsB4_sp
    have hsB5_x5 : sB5.readReg64 (.gpr 5#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hsB5, hstB4.2.2.2.2.1,
        hsB4_other 5#5 (by decide), hsB3_reg, hsB2_reg, hsB1_x5,
        hsB4_other 4#5 (by decide), hsB3_reg, hsB2_reg, hsB1_other 4#5 (by decide), hB_x4,
        hsB4_x6]
      rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 builderMemBytes by rfl]
      have h1 : BitVec.ofNat 64 (builderIndexVal m a) * BitVec.ofNat 64 builderMemBytes =
          BitVec.ofNat 64 (builderIndexVal m a * builderMemBytes) := (BitVec.ofNat_mul _ _).symm
      rw [h1, ← BitVec.ofNat_add]
      unfold builderAddr addr; rw [Nat.mul_comm (builderIndexVal m a) builderMemBytes]
    have hsB5_other : ∀ k : BitVec 5, k ≠ 5#5 → sB5.readReg64 (.gpr k) = sB4.readReg64 (.gpr k) := by
      intro k hk; rw [hsB5]; exact hstB4.2.2.2.2.2 k hk
    -- Body 5: orr x4, x4, #0x10000000000
    have hfB5 : e.prog.fetchMem sB5.mem sB5.pc = some iOrrFlag := by
      rw [hp, hsB5_mem, hsB5_pc]; simpa using fetch_body hloadp (j := 5) (by omega)
    have hstB5 := step_orr_flag e.prog sB5
    obtain ⟨sB6, hsB6⟩ : ∃ sB6, sB6 = e.prog.evalInst iOrrFlag sB5 := ⟨_, rfl⟩
    have hsB6_pc : sB6.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 6)) := by
      rw [hsB6, hstB5.1, hsB5_pc]; exact base_body_step e.base a.preset 5
    have hsB6_mem : sB6.mem = e.state.mem := by rw [hsB6, hstB5.2.1, hsB5_mem]
    have hsB6_run : sB6.status = .Running := by rw [hsB6, hstB5.2.2.1]; exact hsB5_run
    have hsB6_sp : sB6.sp = e.state.sp := by rw [hsB6, hstB5.2.2.2.1]; exact hsB5_sp
    have hsB6_x4 : sB6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (namedValidatorIndex m a) := by
      rw [hsB6, hstB5.2.2.2.2.1, hsB5_other 4#5 (by decide), hsB4_other 4#5 (by decide),
        hsB3_reg, hsB2_reg, hsB1_other 4#5 (by decide), hB_x4]
      exact namedValidatorIndex_bitVec m a
    have hsB6_other : ∀ k : BitVec 5, k ≠ 4#5 → sB6.readReg64 (.gpr k) = sB5.readReg64 (.gpr k) := by
      intro k hk; rw [hsB6]; exact hstB5.2.2.2.2.2 k hk
    -- Body 6: ldr x6, [x2, #0x10]
    have hfB6 : e.prog.fetchMem sB6.mem sB6.pc = some iLdrWdrCnt := by
      rw [hp, hsB6_mem, hsB6_pc]; simpa using fetch_body hloadp (j := 6) (by omega)
    have heaB6 : sB6.readReg64 (.gpr 2#5) + 0x10#64 = addr (a.withdrawals + 16) := by
      rw [hsB6_other 2#5 (by decide), hsB5_other 2#5 (by decide), hsB4_other 2#5 (by decide),
        hsB3_reg, hsB2_reg, hsB1_other 2#5 (by decide), hB_x2]; exact hea_wc
    have hstB6 := step_ldr_off e.prog sB6 6#5 (by decide) 2#5 0x10#64 _ heaB6
      (by rw [hsB6_mem]; exact hcan_wc)
    obtain ⟨sB7, hsB7⟩ : ∃ sB7, sB7 = e.prog.evalInst iLdrWdrCnt sB6 := ⟨_, rfl⟩
    have hsB7_pc : sB7.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 7)) := by
      rw [hsB7, hstB6.1, hsB6_pc]; exact base_body_step e.base a.preset 6
    have hsB7_mem : sB7.mem = e.state.mem := by rw [hsB7, hstB6.2.1, hsB6_mem]
    have hsB7_run : sB7.status = .Running := by rw [hsB7, hstB6.2.2.1]; exact hsB6_run
    have hsB7_sp : sB7.sp = e.state.sp := by rw [hsB7, hstB6.2.2.2.1]; exact hsB6_sp
    have hsB7_x6 : sB7.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (withdrawalsCount m a) := by
      rw [hsB7, hstB6.2.2.2.2.2.1, hsB6_mem]; exact hval_wc
    have hsB7_other : ∀ k : BitVec 5, k ≠ 6#5 → sB7.readReg64 (.gpr k) = sB6.readReg64 (.gpr k) := by
      intro k hk; rw [hsB7]; exact hstB6.2.2.2.2.2.2 k hk
    -- Body 7: add x7, x2, #0x18
    have hfB7 : e.prog.fetchMem sB7.mem sB7.pc = some iAddWdrPtr := by
      rw [hp, hsB7_mem, hsB7_pc]; simpa using fetch_body hloadp (j := 7) (by omega)
    have hstB7 := step_add_imm e.prog sB7 7#5 (by decide) 2#5 0x18#12
    obtain ⟨sB8, hsB8⟩ : ∃ sB8, sB8 = e.prog.evalInst iAddWdrPtr sB7 := ⟨_, rfl⟩
    have hsB8_pc : sB8.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 8)) := by
      rw [hsB8, hstB7.1, hsB7_pc]; exact base_body_step e.base a.preset 7
    have hsB8_mem : sB8.mem = e.state.mem := by rw [hsB8, hstB7.2.1, hsB7_mem]
    have hsB8_run : sB8.status = .Running := by rw [hsB8, hstB7.2.2.1]; exact hsB7_run
    have hsB8_sp : sB8.sp = e.state.sp := by rw [hsB8, hstB7.2.2.2.1]; exact hsB7_sp
    have hsB8_x7 : sB8.readReg64 (.gpr 7#5) = addr (withdrawalAddr a 0) := by
      rw [hsB8, hstB7.2.2.2.2.2.1,
        hsB7_other 2#5 (by decide), hsB6_other 2#5 (by decide), hsB5_other 2#5 (by decide),
        hsB4_other 2#5 (by decide), hsB3_reg, hsB2_reg, hsB1_other 2#5 (by decide), hB_x2]
      exact hea_w0
    have hsB8_other : ∀ k : BitVec 5, k ≠ 7#5 → sB8.readReg64 (.gpr k) = sB7.readReg64 (.gpr k) := by
      intro k hk; rw [hsB8]; exact hstB7.2.2.2.2.2.2 k hk
    -- Body 8: mov x8, #0
    have hfB8 : e.prog.fetchMem sB8.mem sB8.pc = some iMovZeroSum := by
      rw [hp, hsB8_mem, hsB8_pc]; simpa using fetch_body hloadp (j := 8) (by omega)
    have hstB8 := step_movz e.prog sB8 8#5 (by decide) 0#16 0
    obtain ⟨sB9, hsB9⟩ : ∃ sB9, sB9 = e.prog.evalInst iMovZeroSum sB8 := ⟨_, rfl⟩
    have hsB9_pc : sB9.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 9)) := by
      rw [hsB9, hstB8.1, hsB8_pc]; exact base_body_step e.base a.preset 8
    have hsB9_mem : sB9.mem = e.state.mem := by rw [hsB9, hstB8.2.1, hsB8_mem]
    have hsB9_run : sB9.status = .Running := by rw [hsB9, hstB8.2.2.1]; exact hsB8_run
    have hsB9_sp : sB9.sp = e.state.sp := by rw [hsB9, hstB8.2.2.2.1]; exact hsB8_sp
    have hsB9_x8 : sB9.readReg64 (.gpr 8#5) = BitVec.ofNat 64 0 := by
      rw [hsB9, hstB8.2.2.2.2.2.1]; decide
    have hsB9_other : ∀ k : BitVec 5, k ≠ 8#5 → sB9.readReg64 (.gpr k) = sB8.readReg64 (.gpr k) := by
      intro k hk; rw [hsB9]; exact hstB8.2.2.2.2.2.2 k hk
    have hpres9 : ∀ {k : BitVec 5}, k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 → k ≠ 7#5 → k ≠ 8#5 →
        sB9.readReg64 (.gpr k) = sB.readReg64 (.gpr k) := by
      intro k hk4 hk5 hk6 hk7 hk8
      rw [hsB9_other k hk8, hsB8_other k hk7, hsB7_other k hk6, hsB6_other k hk4,
        hsB5_other k hk5, hsB4_other k hk6, hsB3_reg, hsB2_reg, hsB1_other k hk5]
    obtain ⟨f, evs_l, hw_l, hok_l, hov_l, hperm_l, hevs_l, hret_l⟩ :=
      loop_eval e m a hent_orig hbase hp htext hmk hlt (withdrawalsCount m a) 0 0 sB9
        (Nat.zero_add _) (by decide) hsB9_run hsB9_pc hsB9_mem hsB9_sp
        (by rw [hpres9 (by decide) (by decide) (by decide) (by decide) (by decide), hB_x3])
        (by rw [hsB9_other 4#5 (by decide), hsB8_other 4#5 (by decide), hsB7_other 4#5 (by decide), hsB6_x4])
        (by rw [hsB9_other 5#5 (by decide), hsB8_other 5#5 (by decide), hsB7_other 5#5 (by decide),
          hsB6_other 5#5 (by decide), hsB5_x5])
        (by rw [hsB9_other 6#5 (by decide), hsB8_other 6#5 (by decide), hsB7_x6])
        (by rw [hsB9_other 7#5 (by decide), hsB8_x7])
        hsB9_x8
        (fun k hk1 hk2 => by
          have hne : ∀ (t : Nat), t < 19 → (BitVec.ofNat 5 k) ≠ BitVec.ofNat 5 t := by
            intro t ht h; have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at this
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          exact (hpres9 (hne 4 (by omega)) (hne 5 (by omega)) (hne 6 (by omega))
            (hne 7 (by omega)) (hne 8 (by omega))).trans (hB_saved k hk1 hk2))
        (by change sB9.readReg64 (.gpr 18#5) = _; rw [hpres9 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hB_x18)
        (by change sB9.readReg64 (.gpr 30#5) = _; rw [hpres9 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hB_x30)
    let evs_mid := [e.mkEvent iAddBase sB, e.mkEvent iCmpIdx sB1, e.mkEvent iBhsErrIdx sB2,
      e.mkEvent iMov60 sB3, e.mkEvent iMadd sB4, e.mkEvent iOrrFlag sB5,
      e.mkEvent iLdrWdrCnt sB6, e.mkEvent iAddWdrPtr sB7, e.mkEvent iMovZeroSum sB8]
    let evs := evs_pre ++ evs_mid ++ evs_l
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
      have hw_mid : DWalk e.prog e.mkEvent 0 sB f (evs_mid ++ evs_l) := by
        dsimp only [evs_mid, List.cons_append, List.nil_append]
        refine dwalk_flat_step hB_run hfB0 rfl rfl ?_; rw [← hsB1]
        refine dwalk_flat_step hsB1_run hfB1 rfl rfl ?_; rw [← hsB2]
        refine dwalk_flat_step hsB2_run hfB2 rfl rfl ?_; rw [← hsB3]
        refine dwalk_flat_step hsB3_run hfB3 rfl rfl ?_; rw [← hsB4]
        refine dwalk_flat_step hsB4_run hfB4 rfl rfl ?_; rw [← hsB5]
        refine dwalk_flat_step hsB5_run hfB5 rfl rfl ?_; rw [← hsB6]
        refine dwalk_flat_step hsB6_run hfB6 rfl rfl ?_; rw [← hsB7]
        refine dwalk_flat_step hsB7_run hfB7 rfl rfl ?_; rw [← hsB8]
        refine dwalk_flat_step hsB8_run hfB8 rfl rfl ?_; rw [← hsB9]
        exact hw_l
      simpa [evs, List.append_assoc] using dprefix_append_dwalk hw_pre hw_mid
    have haB3 : (e.mkEvent iMov60 sB3).accesses = [] := by rw [hmk]; rfl
    have haB4 : (e.mkEvent iMadd sB4).accesses = [] := by rw [hmk]; rfl
    have haB5 : (e.mkEvent iOrrFlag sB5).accesses = [] := by rw [hmk]; rfl
    have haB6 : (e.mkEvent iLdrWdrCnt sB6).accesses = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, iLdrWdrCnt, MemWidth.bytes]
      have hm : evalAddrMode sB6 (.Offset (.gpr 2#5) 0x10#64) = (addr (a.withdrawals + 16), none) := by
        dsimp only [evalAddrMode]; rw [heaB6]
      rw [hm]
    have haB7 : (e.mkEvent iAddWdrPtr sB7).accesses = [] := by rw [hmk]; rfl
    have haB8 : (e.mkEvent iMovZeroSum sB8).accesses = [] := by rw [hmk]; rfl
    have hmid_acc : evs_mid.flatMap Event.accesses = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
      simp only [evs_mid, List.flatMap_cons, List.flatMap_nil,
        haB0, haB1, haB2, haB3, haB4, haB5, haB6, haB7, haB8, List.nil_append, List.append_nil]
    have hevs_all : ∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none := by
      intro ev hev
      simp only [evs, List.mem_append] at hev
      rcases hev with (hev | hev) | hev
      · exact hB_evs ev hev
      · simp only [evs_mid, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hmk]; exact ⟨hB_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB1_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB2_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB3_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB4_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB5_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB6_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB7_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB8_sp, rfl⟩
      · exact hevs_l ev hev
    have hcalls : calls e evs = [] := calls_eq_nil_of_all e evs (fun ev hev => (hevs_all ev hev).2)
    have hstack : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs (fun ev hev => (hevs_all ev hev).1)
    have hreads_loop : ∀ (rem acc idx : Nat), idx + rem ≤ withdrawalsCount m a →
        ∀ da ∈ expectedLoopAccesses m a acc rem idx,
          da.write = false ∧ ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
      intro rem
      induction rem with
      | zero => intro acc idx _ da hda; simp [expectedLoopAccesses] at hda
      | succ rem' ih =>
        intro acc idx hle da hda
        unfold expectedLoopAccesses at hda
        split at hda
        · dsimp only at hda; split at hda
          · simp only [List.mem_cons] at hda
            rcases hda with rfl | rfl | hda
            · exact ⟨rfl, fun p hp => by
                dsimp only [DataAccess.addresses] at hp
                rw [List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
                rw [List.mem_range] at hj
                exact within_wdr_field hfit_w (by omega) (foff := 8) (by decide) j hj⟩
            · exact ⟨rfl, fun p hp => by
                dsimp only [DataAccess.addresses] at hp
                rw [List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
                rw [List.mem_range] at hj
                exact within_wdr_field hfit_w (by omega) (foff := 40) (by decide) j hj⟩
            · exact ih _ _ (by omega) da hda
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
            rcases hda with rfl | rfl
            · exact ⟨rfl, fun p hp => by
                dsimp only [DataAccess.addresses] at hp
                rw [List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
                rw [List.mem_range] at hj
                exact within_wdr_field hfit_w (by omega) (foff := 8) (by decide) j hj⟩
            · exact ⟨rfl, fun p hp => by
                dsimp only [DataAccess.addresses] at hp
                rw [List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
                rw [List.mem_range] at hj
                exact within_wdr_field hfit_w (by omega) (foff := 40) (by decide) j hj⟩
        · simp only [List.mem_cons] at hda
          rcases hda with rfl | hda
          · exact ⟨rfl, fun p hp => by
              dsimp only [DataAccess.addresses] at hp
              rw [List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
              rw [List.mem_range] at hj
              exact within_wdr_field hfit_w (by omega) (foff := 8) (by decide) j hj⟩
          · exact ih _ _ (by omega) da hda
    have hexp_acc : evs.flatMap Event.accesses = expectedAccesses m a := by
      rw [show evs = evs_pre ++ evs_mid ++ evs_l from rfl, List.flatMap_append, List.flatMap_append,
        hB_acc, hmid_acc]
      unfold expectedAccesses expectedWithdrawn
      simp only [hlt, ↓reduceIte]
      cases hw : withdrawnSumLoop m a 0 (withdrawalsCount m a) 0 with
      | error err =>
        obtain rfl := withdrawnSumLoop_error_eq hw
        obtain ⟨_, _, hacc, _⟩ := hov_l hw
        rw [hacc, List.append_assoc]
      | ok w =>
        obtain ⟨_, _, hacc, _⟩ := hok_l w hw
        rw [hacc]; simp only [List.append_assoc]
    have hexp_len : evs.length = expectedSteps m a := by
      have hmid_len : evs_mid.length = 9 := rfl
      have hpre_len : (evs_pre ++ evs_mid).length = match a.preset with | .mainnet => 16 | .minimal => 12 := by
        rw [List.length_append, hB_len, hmid_len]
        cases a.preset <;> rfl
      rw [show evs = evs_pre ++ evs_mid ++ evs_l from rfl, List.length_append, hpre_len]
      unfold expectedSteps expectedWithdrawn
      simp only [hlt, ↓reduceIte]
      cases hw : withdrawnSumLoop m a 0 (withdrawalsCount m a) 0 with
      | error err =>
        obtain rfl := withdrawnSumLoop_error_eq hw
        obtain ⟨_, _, _, hlen⟩ := hov_l hw; rw [hlen]
        cases a.preset <;> dsimp only <;> omega
      | ok w =>
        obtain ⟨_, _, _, hlen⟩ := hok_l w hw; rw [hlen]
        cases a.preset <;> dsimp only <;> omega
    have hmem_reads : ∀ da ∈ expectedAccesses m a, da.write = false →
        ∀ p ∈ DataAccess.addresses da, spec.readable m a p := by
      intro da hda hwf p hp_da
      unfold expectedAccesses at hda
      simp only [hlt, ↓reduceIte] at hda
      have hpre_ok : ∀ x ∈ ([⟨false, addr a.builderIndex, 8⟩,
          ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
          ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
          ⟨false, addr (a.withdrawals + 16), 8⟩] : List DataAccess),
          ∀ q ∈ DataAccess.addresses x, spec.readable m a q := by
        intro x hx q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
        · dsimp only [DataAccess.addresses] at hq
          rw [List.mem_map] at hq; rcases hq with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
          first
          | exact within_builder_idx hfit_bi j hj
          | exact within_state_field hfit_st _ hbo_off_lt j hj
          | exact within_state_field hfit_st _ hbc_off_lt j hj
          | exact within_wdr_cnt hfit_w j hj
      cases hw : expectedWithdrawn m a with
      | error _ =>
        rw [hw, List.mem_append] at hda
        rcases hda with hda | hda
        · exact hpre_ok da (by simpa [List.append_assoc] using hda) p hp_da
        · exact (hreads_loop _ 0 0 (Nat.le_of_eq (Nat.zero_add _)) da hda).2 p hp_da
      | ok w =>
        rw [hw, List.mem_append, List.mem_append] at hda
        rcases hda with (hda | hda) | hda
        · exact hpre_ok da (by simpa [List.append_assoc] using hda) p hp_da
        · exact (hreads_loop _ 0 0 (Nat.le_of_eq (Nat.zero_add _)) da hda).2 p hp_da
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
          rcases hda with rfl | rfl
          · dsimp only [DataAccess.addresses] at hp_da
            rw [List.mem_map] at hp_da; rcases hp_da with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            exact within_builder_bal hfit_part hlt j hj
          · cases hwf
    have hmem_writes : ∀ da ∈ expectedAccesses m a, da.write = true →
        ∀ p ∈ DataAccess.addresses da, spec.writable m a p := by
      intro da hda hwt p hp_da
      unfold expectedAccesses at hda
      simp only [hlt, ↓reduceIte] at hda
      have hpre_f : ∀ x ∈ ([⟨false, addr a.builderIndex, 8⟩,
          ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
          ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
          ⟨false, addr (a.withdrawals + 16), 8⟩] : List DataAccess),
          x.write = false := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> rfl
      cases hw : expectedWithdrawn m a with
      | error _ =>
        rw [hw, List.mem_append] at hda
        rcases hda with hda | hda
        · rw [hpre_f da (by simpa [List.append_assoc] using hda)] at hwt; cases hwt
        · rw [(hreads_loop _ 0 0 (Nat.le_of_eq (Nat.zero_add _)) da hda).1] at hwt; cases hwt
      | ok w =>
        rw [hw, List.mem_append, List.mem_append] at hda
        rcases hda with (hda | hda) | hda
        · rw [hpre_f da (by simpa [List.append_assoc] using hda)] at hwt; cases hwt
        · rw [(hreads_loop _ 0 0 (Nat.le_of_eq (Nat.zero_add _)) da hda).1] at hwt; cases hwt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
          rcases hda with rfl | rfl
          · cases hwt
          · dsimp only [DataAccess.addresses] at hp_da
            rw [List.mem_map] at hp_da; rcases hp_da with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            exact within_out hfit_out j hj
    have hres : spec.result m a (project e f evs).status (project e f evs).after := by
      apply spec_result_of_cases (fun hge => absurd hlt (Nat.not_lt_of_le hge))
      · intro _ herr
        obtain ⟨hst, hmem_f, _, _⟩ := hov_l herr
        rw [project_status, project_after]
        exact ⟨hst, fun _ _ => (hmem_f _).trans (hmem_m _)⟩
      · intro w _ hw
        obtain ⟨hst, hmem_f, _, _⟩ := hok_l w hw
        have hsat_lt : saturatingSubNat (builderBalance m a (builderIndexVal m a)) w < 2 ^ 64 := by
          have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := u64At_lt m _
          unfold saturatingSubNat; split <;> omega
        rw [project_status, project_after]
        refine ⟨hst, hsat_lt, ?_⟩
        have hu_eq : u64At (fun p => f.mem.read8 p) a.out =
            u64At (fun p => (e.state.mem.write64 (addr a.out)
              (BitVec.ofNat 64 (saturatingSubNat (builderBalance m a (builderIndexVal m a)) w))).read8 p) a.out := by
          apply u64At_eq_of_agree; intro j _; exact hmem_f _
        rw [hu_eq, readLE_write64 e.state.mem a.out _ hfit_out,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsat_lt]
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := hres
        writes := fun p hp => by
          simp only [project, dataBytes, hexp_acc, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
          exact Or.inl (hmem_writes da hda_mem hda_w p hp_da)
        reads := fun p hp => by
          simp only [project, dataBytes, hexp_acc, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, hp_da⟩
          exact Or.inl (hmem_reads da hda_mem hda_w p hp_da)
        unchanged := fun p hnw _ _ => by
          dsimp only [project]
          cases hw : expectedWithdrawn m a with
          | error err =>
            obtain rfl := withdrawnSumLoop_error_eq hw
            obtain ⟨_, hmem_f, _, _⟩ := hov_l hw
            exact (hmem_f p).trans (hmem_m p)
          | ok w =>
            obtain ⟨_, hmem_f, _, _⟩ := hok_l w hw
            rw [hmem_f p, read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hmem_m p]
        rollback := fun hnz p _ => by
          dsimp only [project]
          cases hw : expectedWithdrawn m a with
          | error err =>
            obtain rfl := withdrawnSumLoop_error_eq hw
            obtain ⟨_, hmem_f, _, _⟩ := hov_l hw
            exact (hmem_f p).trans (hmem_m p)
          | ok w =>
            have hst := (hok_l w hw).1
            change (f.readReg64 (argReg 0)).toNat = Status.OK at hst
            simp only [project] at hnz
            exact absurd hst hnz
        noFailedEffects := fun _ => by simp [project]
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetBuilderBalanceAfterWithdrawals.spec]
        stack := by simp [project, hstack, spec, GetBuilderBalanceAfterWithdrawals.spec]
        steps := by rw [project_steps, hexp_len]; exact expectedSteps_bound m a }
    exact ⟨f, evs, hwalk, hguar, hexp_acc, hexp_len, fun ev hev => (hevs_all ev hev).2, hret_l⟩
  · -- Invalid builder index branch (`buildersCount ≤ builderIndexVal`): jump to `bodyBase + 27`
    have hge : buildersCount m a ≤ builderIndexVal m a := Nat.le_of_not_lt hlt
    have hcond_idx : ConditionHolds .CS sB2.pstate = true := by
      simp [ConditionHolds, hsB2_c, hge]
    have hsB3_pc : sB3.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 27)) := by
      rw [hsB3, hstB2.1, hcond_idx]; simp only [reduceIte, hsB2_pc]; exact base_body_bhs_erridx e.base a.preset
    -- Body 27: mov x0, #0x1f
    have hf27 : e.prog.fetchMem sB3.mem sB3.pc = some iMov31 := by
      rw [hp, hsB3_mem, hsB3_pc]; simpa using fetch_body hloadp (j := 27) (by omega)
    have hst27 := step_movz e.prog sB3 0#5 (by decide) 0x1f#16 0
    obtain ⟨sB4, hsB4⟩ : ∃ sB4, sB4 = e.prog.evalInst iMov31 sB3 := ⟨_, rfl⟩
    have hsB4_pc : sB4.pc = e.base + BitVec.ofNat 64 (4 * (bodyBase a.preset + 28)) := by
      rw [hsB4, hst27.1, hsB3_pc]; exact base_body_step e.base a.preset 27
    have hsB4_mem : sB4.mem = e.state.mem := by rw [hsB4, hst27.2.1, hsB3_mem]
    have hsB4_run : sB4.status = .Running := by rw [hsB4, hst27.2.2.1]; exact hsB3_run
    have hsB4_sp : sB4.sp = e.state.sp := by rw [hsB4, hst27.2.2.2.1]; exact hsB3_sp
    have hsB4_x0 : sB4.readReg64 (.gpr 0#5) = 0x1f#64 := by rw [hsB4, hst27.2.2.2.2.2.1]; decide
    have hsB4_other : ∀ k : BitVec 5, k ≠ 0#5 → sB4.readReg64 (.gpr k) = sB3.readReg64 (.gpr k) := by
      intro k hk; rw [hsB4]; exact hst27.2.2.2.2.2.2 k hk
    -- Body 28: ret
    have hf28 : e.prog.fetchMem sB4.mem sB4.pc = some iRet := by
      rw [hp, hsB4_mem, hsB4_pc]; simpa using fetch_body hloadp (j := 28) (by omega)
    have hst28 := step_ret e.prog sB4
    obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst iRet sB4 := ⟨_, rfl⟩
    have hpres_f : ∀ {k : BitVec 5}, k ≠ 0#5 → k ≠ 5#5 →
        sB4.readReg64 (.gpr k) = sB.readReg64 (.gpr k) := by
      intro k hk0 hk5
      rw [hsB4_other k hk0, hsB3_reg, hsB2_reg, hsB1_other k hk5]
    let evs_tail := [e.mkEvent iAddBase sB, e.mkEvent iCmpIdx sB1, e.mkEvent iBhsErrIdx sB2,
      e.mkEvent iMov31 sB3, e.mkEvent iRet sB4]
    let evs := evs_pre ++ evs_tail
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
      have hw_tail : DWalk e.prog e.mkEvent 0 sB f evs_tail := by
        dsimp only [evs_tail]
        refine dwalk_flat_step hB_run hfB0 rfl rfl ?_; rw [← hsB1]
        refine dwalk_flat_step hsB1_run hfB1 rfl rfl ?_; rw [← hsB2]
        refine dwalk_flat_step hsB2_run hfB2 rfl rfl ?_; rw [← hsB3]
        refine dwalk_flat_step hsB3_run hf27 rfl rfl ?_; rw [← hsB4]
        rw [hf_eq]
        exact DWalk.last hsB4_run hf28 rfl (by rw [hst28.2.2.1]; exact hsB4_run)
      exact dprefix_append_dwalk hw_pre hw_tail
    have ha27 : (e.mkEvent iMov31 sB3).accesses = [] := by rw [hmk]; rfl
    have ha28 : (e.mkEvent iRet sB4).accesses = [] := by rw [hmk]; rfl
    have htail_acc : evs_tail.flatMap Event.accesses = [] := by
      simp only [evs_tail, List.flatMap_cons, List.flatMap_nil,
        haB0, haB1, haB2, ha27, ha28, List.append_nil]
    have hexp_acc : evs.flatMap Event.accesses = expectedAccesses m a := by
      rw [show evs = evs_pre ++ evs_tail from rfl, List.flatMap_append, hB_acc, htail_acc, List.append_nil]
      unfold expectedAccesses; simp only [hlt, ↓reduceIte]
    have hexp_len : evs.length = expectedSteps m a := by
      have htl : evs_tail.length = 5 := rfl
      rw [show evs = evs_pre ++ evs_tail from rfl, List.length_append, hB_len, htl]
      unfold expectedSteps; simp only [hlt, ↓reduceIte]
      cases a.preset <;> rfl
    have hevs_all : ∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none := by
      intro ev hev
      simp only [evs, List.mem_append] at hev
      rcases hev with hev | hev
      · exact hB_evs ev hev
      · simp only [evs_tail, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl
        · rw [hmk]; exact ⟨hB_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB1_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB2_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB3_sp, rfl⟩
        · rw [hmk]; exact ⟨hsB4_sp, rfl⟩
    have hcalls : calls e evs = [] := calls_eq_nil_of_all e evs (fun ev hev => (hevs_all ev hev).2)
    have hstack : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs (fun ev hev => (hevs_all ev hev).1)
    have hret : Returned e f := by
      have hB_x30' : sB.readReg64 (.gpr 30#5) = ret e := hB_x30
      have hB_x18' : sB.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18) := hB_x18
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_eq, hst28.1, hpres_f (by decide) (by decide), hB_x30']
      · rw [hf_eq, hst28.2.2.2.1]; exact hsB4_sp
      · intro k hk1 hk2
        have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
        rw [hf_eq, hst28.2.2.2.2.2]; exact (hpres_f hne0 hne5).trans (hB_saved k hk1 hk2)
      · change f.readReg64 (.gpr 18#5) = _
        rw [hf_eq, hst28.2.2.2.2.2]; exact (hpres_f (by decide) (by decide)).trans hB_x18'
    have hres : spec.result m a (project e f evs).status (project e f evs).after := by
      refine (spec_result_invalid_idx hge).mpr ?_
      dsimp only [project]
      rw [show argReg 0 = .gpr 0#5 from rfl, hf_eq, hst28.2.2.2.2.2 0#5, hsB4_x0, hst28.2.1, hsB4_mem]
      exact ⟨rfl, fun _ _ => hmem_m _⟩
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := hres
        writes := fun p hp => by
          simp only [project, dataBytes, hexp_acc, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, hda_w⟩, _⟩
          unfold expectedAccesses at hda_mem
          simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hda_mem
          rcases hda_mem with rfl | rfl | rfl <;> cases hda_w
        reads := fun p hp => by
          simp only [project, dataBytes, hexp_acc, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hp
          rcases hp with ⟨hp1, _, _⟩
          simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp1
          rcases hp1 with ⟨da, ⟨hda_mem, _⟩, hp_da⟩
          unfold expectedAccesses at hda_mem
          simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hda_mem
          rcases hda_mem with rfl | rfl | rfl <;>
          · dsimp only [DataAccess.addresses] at hp_da
            rw [List.mem_map] at hp_da; rcases hp_da with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            refine Or.inl ?_
            first
            | exact within_builder_idx hfit_bi j hj
            | exact within_state_field hfit_st _ hbo_off_lt j hj
            | exact within_state_field hfit_st _ hbc_off_lt j hj
        unchanged := fun p _ _ _ => by
          dsimp only [project]; rw [hf_eq, hst28.2.1, hsB4_mem, hmem_m]
        rollback := fun _ p _ => by
          dsimp only [project]; rw [hf_eq, hst28.2.1, hsB4_mem, hmem_m]
        noFailedEffects := fun _ => by simp [project]
        calls := by simp [project, hcalls]
        effects := by simp [project, spec, GetBuilderBalanceAfterWithdrawals.spec]
        stack := by simp [project, hstack, spec, GetBuilderBalanceAfterWithdrawals.spec]
        steps := by rw [project_steps, hexp_len]; exact expectedSteps_bound m a }
    exact ⟨f, evs, hwalk, hguar, hexp_acc, hexp_len, fun ev hev => (hevs_all ev hev).2, hret⟩

/-! ### Top-Level Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨f, evs, hwalk, hguar, _, _, _, hret⟩ := eval_fn e m a hent hfix ⟨⟨hfix, hadm⟩, hvm⟩
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem dataBytes_eq_of_eq (e₁ e₂ : Env) (hpub : SamePublic e₁ e₂)
    (write : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses) :
    dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
  obtain ⟨hb, ht, _, hsb, _, hsp, _⟩ := hpub
  have hpred : (fun p => !decide (Contract.stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (Contract.stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    simp only [Contract.stack, image, hb, ht, hsp, hsb]
  simp only [dataBytes, hacc, hpred]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hvm1⟩
    ⟨⟨hfix2, hadm2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  rcases hex1 with ⟨evs1, hw1, hproj1⟩
  rcases hex2 with ⟨evs2, hw2, hproj2⟩
  obtain ⟨f1', evs1', hw1', hguar1, hacc1, hlen1, hcalls1, _⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 ⟨⟨hfix1, hadm1⟩, hvm1⟩
  obtain ⟨f2', evs2', hw2', hguar2, hacc2, hlen2, hcalls2, _⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 ⟨⟨hfix2, hadm2⟩, hvm2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
  rw [hproj1, hproj2]
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hr =>
    hnonsec p hr (by simp [spec, GetBuilderBalanceAfterWithdrawals.spec])
  obtain ⟨hacc_eq, hlen_eq⟩ := expected_agree hent1 hagree
  have hacc12 : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hacc_eq]
  have hlen12 : evs1.length = evs2.length := by
    rw [hlen1, hlen2, hlen_eq]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc12
  · dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc12
  · dsimp only [project]; rw [calls_eq_nil_of_all e₁ evs1 hcalls1, calls_eq_nil_of_all e₂ evs2 hcalls2]
  · dsimp only [project]; exact hlen12

/-! ### Non-Vacuity Witness -/

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
         (0x210000 ≤ p.toNat ∧ p.toNat < 0x210018) ∨
         (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem : Arm64.Memory :=
  nvBaseMem.write64 (addr (0x100000 + buildersOffset .minimal)) 0x2988#64

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x210000, 0x300000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    ((((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.builderIndex)).write
      2#5 (addr a.withdrawals)).write 3#5 (addr a.out)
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
      textBytes := 128
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : nvProg.CodeLoaded nvCodeMem :=
    mkCodeMem_codeLoaded base (presetWords .minimal) (by decide) (by decide)
  have hBaseLoad : nvProg.CodeLoaded nvBaseMem := by
    rw [Arm64.Program.CodeLoaded] at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : nvProg.code.length = 128 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi128 : i < 128 := by rwa [hlen] at hi
    have hbase_nat : base.toNat = 0x400000 := rfl
    have hlo : 0x400000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat := by
      change 0x400000 ≤ (base + BitVec.ofNat 64 i).toNat
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hhi : (nvProg.base + BitVec.ofNat 64 i).toNat < 0x400080 := by
      change (base + BitVec.ofNat 64 i).toNat < 0x400080
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hnot : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x102988) ∨
        (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200008) ∨
        (0x210000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
          (nvProg.base + BitVec.ofNat 64 i).toNat < 0x210018) ∨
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
  have hLoaded : nvProg.CodeLoaded nvMem := by
    have hws : (presetWords .minimal).size = 32 := by decide
    have hdisj : ∀ p, Within (0x100000 + buildersOffset .minimal) 8 p →
        ¬Within base.toNat (4 * (presetWords .minimal).size) p := by
      intro p hp hw
      simp only [Within, buildersOffset, hws] at hp hw
      have hb : base.toNat = 0x400000 := rfl
      omega
    exact codeLoaded_write64 (out := 0x100000 + buildersOffset .minimal)
      hBaseLoad (by unfold Fits buildersOffset; decide) hdisj 0x2988#64
  have hpart_val : buildersPartOffset (fun p => nvMem.read8 p) a = 0x2988 := by
    unfold buildersPartOffset
    dsimp only [nvMem]
    rw [readLE_write64 _ _ _ (by unfold Fits buildersOffset; decide), BitVec.toNat_ofNat]
  have hzero : ∀ off, (0x100000 ≤ off ∧ off + 8 ≤ 0x102988 ∧
      (off + 8 ≤ 0x100000 + buildersOffset .minimal ∨ 0x100000 + buildersOffset .minimal + 8 ≤ off)) ∨
      (0x210000 ≤ off ∧ off + 8 ≤ 0x210018) →
      u64At (fun p => nvMem.read8 p) off = 0 := by
    intro off hrange
    have heq : u64At (fun p => nvMem.read8 p) off = u64At (fun p => nvBaseMem.read8 p) off := by
      apply u64At_eq_of_agree; intro j hj
      apply read8_write64_outside _ (0x100000 + buildersOffset .minimal)
        (by unfold Fits buildersOffset; decide)
      intro hw
      simp only [Within, buildersOffset] at hw
      have hadd : (addr off + BitVec.ofNat 64 j).toNat = off + j := by
        rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hadd] at hw
      simp only [buildersOffset] at hrange
      rcases hrange with ⟨_, _, hdisj⟩ | ⟨_, _⟩ <;> omega
    have hbase0 : u64At (fun p => nvBaseMem.read8 p) off = 0 := by
      have hb : ∀ j < 8, nvBaseMem.read8 (addr (off + j)) = 0#8 := fun j hj => by
        have hmem : (0x100000 ≤ (addr (off + j)).toNat ∧ (addr (off + j)).toNat < 0x102988) ∨
            (0x200000 ≤ (addr (off + j)).toNat ∧ (addr (off + j)).toNat < 0x200008) ∨
            (0x210000 ≤ (addr (off + j)).toNat ∧ (addr (off + j)).toNat < 0x210018) ∨
            (0x300000 ≤ (addr (off + j)).toNat ∧ (addr (off + j)).toNat < 0x300008) := by
          have ha : (addr (off + j)).toNat = off + j := by
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [ha]
          rcases hrange with ⟨h1, h2, _⟩ | ⟨h1, h2⟩
          · left; omega
          · right; right; left; omega
        have hcell : nvBaseMem.cells (addr (off + j)) = some (some Perm.rw, 0#8) := by
          dsimp only [nvBaseMem]; simp only [hmem, ite_true]
        simp [Arm64.Memory.read8, hcell]
      simp only [u64At, readLE, byteAt]
      have hb0 := hb 0 (by omega); have hb1 := hb 1 (by omega)
      have hb2 := hb 2 (by omega); have hb3 := hb 3 (by omega)
      have hb4 := hb 4 (by omega); have hb5 := hb 5 (by omega)
      have hb6 := hb 6 (by omega); have hb7 := hb 7 (by omega)
      simp only [Nat.add_zero] at hb0
      simp only [Nat.add_assoc, Nat.reduceAdd, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
      decide
    rw [heq, hbase0]
  have hcnt_val : buildersCount (fun p => nvMem.read8 p) a = 0 := by
    unfold buildersCount
    exact hzero (0x100000 + buildersCountOffset .minimal)
      (Or.inl ⟨by unfold buildersCountOffset buildersOffset; decide,
              by unfold buildersCountOffset buildersOffset; decide,
              Or.inr (by unfold buildersCountOffset buildersOffset; decide)⟩)
  have hwc_val : withdrawalsCount (fun p => nvMem.read8 p) a = 0 := by
    unfold withdrawalsCount listCount
    exact hzero (0x210000 + 16) (Or.inr ⟨by decide, by decide⟩)
  have hwb_val : withdrawalsBytes (fun p => nvMem.read8 p) a.withdrawals = 24 := by
    unfold withdrawalsBytes; change 24 + withdrawalsCount (fun p => nvMem.read8 p) a * 48 = 24
    rw [hwc_val]
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, himg⟩⟩
  · refine ⟨by decide, by unfold Fits beaconStateMinBytes buildersCountOffset buildersOffset; decide,
      ?_, ?_, ?_, by decide, by unfold Fits; decide, by decide, ?_,
      by decide, by unfold Fits; decide,
      by unfold Apart a beaconStateMinBytes buildersCountOffset buildersOffset; decide, ?_,
      by unfold Apart a; decide, ?_⟩
    · rw [hpart_val]
    · rw [hpart_val]; unfold beaconStateMinBytes buildersCountOffset buildersOffset; decide
    · rw [hpart_val, hcnt_val]; unfold Fits a; decide
    · rw [hwb_val]; unfold Fits a; decide
    · rw [hpart_val, hcnt_val]; unfold Apart a builderMemBytes; decide
    · rw [hwb_val]; unfold Apart a; decide
  · refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 128 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi4 : i < 4 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, GetBuilderBalanceAfterWithdrawals.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, GetBuilderBalanceAfterWithdrawals.argsList, a] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400080 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
              (0x210000 ≤ p.toNat ∧ p.toNat < 0x210018) ∨
              (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by
            rcases hp with h1 | h2 | h3 | h4
            · change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal at h1
              left; unfold beaconStateMinBytes buildersCountOffset buildersOffset at h1; omega
            · unfold Within at h2; rw [hpart_val, hcnt_val] at h2; omega
            · right; left; change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at h3; omega
            · right; right; left
              change 0x210000 ≤ p.toNat ∧ p.toNat < 0x210000 + withdrawalsBytes (fun p => nvMem.read8 p) a.withdrawals at h4
              rw [hwb_val] at h4; omega
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, e, s, nvMem]
          rw [perm_write64, isLazyFree_write64_false]
          · simp [Arm64.Memory.perm, hcell]; decide
          · simp [Arm64.Memory.isLazyFree, hcell]; rfl
        writePerm := fun p hp => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hp
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [nvBaseMem]; simp [hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, e, s, nvMem]
          rw [perm_write64, isLazyFree_write64_false]
          · simp [Arm64.Memory.perm, hcell]; decide
          · simp [Arm64.Memory.isLazyFree, hcell]; rfl }

end Lantern.Proofs.ARM64.lantern_get_builder_balance_after_withdrawals

namespace Lantern.ARM64.lantern_get_builder_balance_after_withdrawals

abbrev machine := Lantern.Proofs.ARM64.lantern_get_builder_balance_after_withdrawals.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_get_builder_balance_after_withdrawals.stepBound
abbrev equal := Lantern.Proofs.ARM64.lantern_get_builder_balance_after_withdrawals.equal
abbrev publicTrace := Lantern.Proofs.ARM64.lantern_get_builder_balance_after_withdrawals.publicTrace
abbrev nonVacuity := Lantern.Proofs.ARM64.lantern_get_builder_balance_after_withdrawals.nonVacuity

end Lantern.ARM64.lantern_get_builder_balance_after_withdrawals
