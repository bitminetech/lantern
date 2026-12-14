import LanternReference.InitiateBuilderExit
import LanternModels.ARM64.lantern_initiate_builder_exitImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_initiate_builder_exit` (`fork` object, 30/26 words, presets `mainnet` and `minimal`,
fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_initiate_builder_exit

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_initiate_builder_exit
open Lantern.Reference
open Lantern.Reference.InitiateBuilderExit
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.InitiateBuilderExit.spec
abbrev argsList := Lantern.Reference.InitiateBuilderExit.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 23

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
    (presetWords p).size = match p with | .mainnet => 30 | .minimal => 26 := by
  cases p <;> decide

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

@[reducible] private def iStrResZero : Arm64.Instr := .str .X64 .xzr (.Offset (.gpr 3#5) 0#64)
@[reducible] private def iMovX4X2    : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 2#5) .LSL 0
@[reducible] private def iLdrIdx     : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def iAddBase    : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
@[reducible] private def iCmpIdx     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 10#5) .LSL 0
@[reducible] private def iBhsFail    : Arm64.Instr := .bCond .CS 0x3c#64
@[reducible] private def iMov60      : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 0x60#16 0
@[reducible] private def iMadd       : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 1#5) (.gpr 10#5) (.gpr 9#5)
@[reducible] private def iLdrSlot    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x30#64)
@[reducible] private def iLsr (immr : Nat) : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 10#5) (.gpr 10#5) immr 63
@[reducible] private def iLdrDelay   : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 4#5) 0x520#64)
@[reducible] private def iAdds       : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) .LSL 0
@[reducible] private def iBhsOv      : Arm64.Instr := .bCond .CS 0x10#64
@[reducible] private def iStrWe      : Arm64.Instr := .str .X64 (.gpr 10#5) (.Offset (.gpr 9#5) 0x58#64)
@[reducible] private def iMovRet0    : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iRet        : Arm64.Instr := .ret (.gpr 30#5)
@[reducible] private def iMovErr (imm : BitVec 16) : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) imm 0
@[reducible] private def iStrResX9   : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 3#5) 0#64)

-- Mainnet-only instructions
@[reducible] private def imMovzPtr   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc4f8#16 0
@[reducible] private def imMovk      : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def imLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc500#16 0
@[reducible] private def imLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal-only instructions
@[reducible] private def inLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x2978#64)
@[reducible] private def inLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x2980#64)

private def tailBase : Preset → Nat
  | .mainnet => 19
  | .minimal => 15

-- Mainnet decodes (0..18)
private theorem dec_m0  : Arm64.decode words0[0]  = some iStrResZero := by decide
private theorem dec_m1  : Arm64.decode words0[1]  = some iMovX4X2    := by decide
private theorem dec_m2  : Arm64.decode words0[2]  = some iLdrIdx     := by decide
private theorem dec_m3  : Arm64.decode words0[3]  = some imMovzPtr   := by decide
private theorem dec_m4  : Arm64.decode words0[4]  = some imMovk      := by decide
private theorem dec_m5  : Arm64.decode words0[5]  = some imLdrPtr    := by decide
private theorem dec_m6  : Arm64.decode words0[6]  = some imMovzCnt   := by decide
private theorem dec_m7  : Arm64.decode words0[7]  = some imMovk      := by decide
private theorem dec_m8  : Arm64.decode words0[8]  = some imLdrCnt    := by decide
private theorem dec_m9  : Arm64.decode words0[9]  = some iAddBase    := by decide
private theorem dec_m10 : Arm64.decode words0[10] = some iCmpIdx     := by decide
private theorem dec_m11 : Arm64.decode words0[11] = some iBhsFail    := by decide
private theorem dec_m12 : Arm64.decode words0[12] = some iMov60      := by decide
private theorem dec_m13 : Arm64.decode words0[13] = some iMadd       := by decide
private theorem dec_m14 : Arm64.decode words0[14] = some iLdrSlot    := by decide
private theorem dec_m15 : Arm64.decode words0[15] = some (iLsr 5)    := by decide
private theorem dec_m16 : Arm64.decode words0[16] = some iLdrDelay   := by decide
private theorem dec_m17 : Arm64.decode words0[17] = some iAdds       := by decide
private theorem dec_m18 : Arm64.decode words0[18] = some iBhsOv      := by decide

-- Minimal decodes (0..14)
private theorem dec_n0  : Arm64.decode words1[0]  = some iStrResZero := by decide
private theorem dec_n1  : Arm64.decode words1[1]  = some iMovX4X2    := by decide
private theorem dec_n2  : Arm64.decode words1[2]  = some iLdrIdx     := by decide
private theorem dec_n3  : Arm64.decode words1[3]  = some inLdrPtr    := by decide
private theorem dec_n4  : Arm64.decode words1[4]  = some inLdrCnt    := by decide
private theorem dec_n5  : Arm64.decode words1[5]  = some iAddBase    := by decide
private theorem dec_n6  : Arm64.decode words1[6]  = some iCmpIdx     := by decide
private theorem dec_n7  : Arm64.decode words1[7]  = some iBhsFail    := by decide
private theorem dec_n8  : Arm64.decode words1[8]  = some iMov60      := by decide
private theorem dec_n9  : Arm64.decode words1[9]  = some iMadd       := by decide
private theorem dec_n10 : Arm64.decode words1[10] = some iLdrSlot    := by decide
private theorem dec_n11 : Arm64.decode words1[11] = some (iLsr 3)    := by decide
private theorem dec_n12 : Arm64.decode words1[12] = some iLdrDelay   := by decide
private theorem dec_n13 : Arm64.decode words1[13] = some iAdds       := by decide
private theorem dec_n14 : Arm64.decode words1[14] = some iBhsOv      := by decide

-- Shared tail decodes (tailBase p + 0..10)
private theorem dec_t0 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 0]'(by cases p <;> decide)) = some iStrWe          := by cases p <;> decide
private theorem dec_t1 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 1]'(by cases p <;> decide)) = some iMovRet0        := by cases p <;> decide
private theorem dec_t2 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 2]'(by cases p <;> decide)) = some iRet            := by cases p <;> decide
private theorem dec_t3 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 3]'(by cases p <;> decide)) = some (iMovErr 4#16)  := by cases p <;> decide
private theorem dec_t4 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 4]'(by cases p <;> decide)) = some iStrResX9       := by cases p <;> decide
private theorem dec_t5 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 5]'(by cases p <;> decide)) = some iMovRet0        := by cases p <;> decide
private theorem dec_t6 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 6]'(by cases p <;> decide)) = some iRet            := by cases p <;> decide
private theorem dec_t7 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 7]'(by cases p <;> decide)) = some (iMovErr 31#16) := by cases p <;> decide
private theorem dec_t8 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 8]'(by cases p <;> decide)) = some iStrResX9       := by cases p <;> decide
private theorem dec_t9 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 9]'(by cases p <;> decide)) = some iMovRet0        := by cases p <;> decide
private theorem dec_t10 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 10]'(by cases p <;> decide)) = some iRet          := by cases p <;> decide

/-! ### Bitvector, Memory & Spec Helpers -/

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

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1

private theorem pc_jump (base : BitVec 64) (k off : Nat) :
    base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * off) =
      base + BitVec.ofNat 64 (4 * (k + off)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem read64_eq_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (InitiateBuilderExit.u64At_lt m a)]

private theorem u64At_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m1 (addr a + BitVec.ofNat 64 j) = m2 (addr a + BitVec.ofNat 64 j)) :
    u64At m1 a = u64At m2 a := by
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m1 (addr (a + off) + BitVec.ofNat 64 j) = m2 (addr (a + off) + BitVec.ofNat 64 j)) →
      readLE m1 (a + off) n = readLE m2 (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 : byteAt m1 (a + off) = byteAt m2 (a + off) := by
        have hb := hsub 0 (by omega)
        simp only [BitVec.add_zero] at hb
        exact congrArg UInt8.ofBitVec hb
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hk := hsub (j + 1) (by omega)
        have ha1 : addr (a + off) + BitVec.ofNat 64 (j + 1) =
            addr (a + (off + 1)) + BitVec.ofNat 64 j := by
          simp only [addr, Lantern.Reference.addr]
          rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
          bv_omega
        rwa [← ha1])
      have hrest' : readLE m1 (a + off + 1) n = readLE m2 (a + off + 1) n := by
        simpa only [Nat.add_assoc] using hrest
      unfold readLE
      rw [h0, hrest']
  exact hle 8 (Nat.le_refl 8) 0 (by simpa only [Nat.add_zero] using h)

private theorem state_slot_offset_fits (p : Preset) :
    stateSlotOffset + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem config_delay_offset_fits :
    configMinBuilderWithdrawabilityDelayOffset + 8 ≤ CONFIG_SIZE := by
  decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) :=
  addr_within_sub hfit hoff hj

private theorem within_config_field (a : Args) (hfit : Fits a.config CONFIG_SIZE)
    (j : Nat) (hj : j < 8) :
    Within a.config CONFIG_SIZE
      (addr (a.config + configMinBuilderWithdrawabilityDelayOffset) + BitVec.ofNat 64 j) :=
  addr_within_sub hfit config_delay_offset_fits hj

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  unfold Within addr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
  omega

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

private theorem canRead8_of_within (m : Arm64.Memory) (base n off : Nat)
    (hfit : Fits base n) (hoff : off + 8 ≤ n)
    (hr : ∀ p, Within base n p → m.canRead p 1 = true) :
    m.canRead (addr (base + off)) 8 = true :=
  canRead8_of_canRead1 m (addr (base + off)) fun _ hj => hr _ (addr_within_sub hfit hoff hj)

private theorem canRead8_write64_of_within (m : Arm64.Memory) (outA base n off : Nat)
    (v : BitVec 64) (hfit : Fits base n) (hoff : off + 8 ≤ n)
    (hr : ∀ p, Within base n p → m.canRead p 1 = true) :
    (m.write64 (addr outA) v).canRead (addr (base + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro _ hj
  have h1 := hr _ (addr_within_sub hfit hoff hj)
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_eq_true, Bool.and_true, Bool.not_eq_true'] at h1 ⊢
  refine ⟨?_, ?_⟩
  · rw [perm_write64]; exact h1.1
  · rw [isLazyFree_write64_false _ _ _ _ h1.2]

private theorem canWrite8_write64_of_within_gen (m : Arm64.Memory) (outA target : Nat) (v : BitVec 64)
    (hw : ∀ p, Within target 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (hfit_t : Fits target 8) :
    (m.write64 (addr outA) v).canWrite (addr target) 8 = true := by
  apply canWrite8_of_canWrite1
  intro _ hj
  have h1 := (hw _ (addr_within_sub hfit_t (off := 0) (by omega) hj)).2
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at h1 ⊢
  rw [perm_write64]
  exact h1

private theorem canWrite8_write64_of_within (m : Arm64.Memory) (outA : Nat) (v : BitVec 64)
    (hw : ∀ p, Within outA 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (hfit_out : Fits outA 8) :
    (m.write64 (addr outA) v).canWrite (addr outA) 8 = true := by
  apply canWrite8_of_canWrite1
  intro _ hj
  have h1 := (hw _ (addr_within_sub hfit_out (off := 0) (by omega) hj)).2
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at h1 ⊢
  rw [perm_write64]
  exact h1

private theorem read64_write64_apart (m : Arm64.Memory) (outA base n off : Nat) (v : BitVec 64)
    (hfit_out : Fits outA 8) (hfit : Fits base n) (hoff : off + 8 ≤ n)
    (hapart : Apart outA 8 base n) :
    (m.write64 (addr outA) v).read64 (addr (base + off)) = m.read64 (addr (base + off)) := by
  have hbyte : ∀ j < 8,
      (m.write64 (addr outA) v).read8 (addr (base + off) + BitVec.ofNat 64 j) =
        m.read8 (addr (base + off) + BitVec.ofNat 64 j) := by
    intro j hj
    have hw := addr_within_sub hfit hoff hj
    have hnw : ¬Within outA 8 (addr (base + off) + BitVec.ofNat 64 j) := by
      intro hout
      unfold Within at hw hout
      rcases hapart with h | h <;> omega
    exact read8_write64_outside m outA hfit_out v _ hnw
  simp only [Arm64.Memory.read64]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hbyte 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hbyte 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hbyte 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hbyte 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hbyte 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hbyte 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hbyte 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hbyte 7 (by omega)]

private theorem fetch_at (e : Env) (p : Preset) (mem : Arm64.Memory)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords p).toList)
    (hload : e.prog.CodeLoaded mem)
    (k : Nat) (hk : k < (presetWords p).size) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) = Arm64.decode (presetWords p)[k] := by
  rw [himg] at hload ⊢
  exact fetch_word_at e.base (presetWords p) mem hload ⟨k, hk⟩

private theorem mkEv_noncall_acc (e : Env) (hmk : e.mkEvent = mkEv) (i : Arm64.Instr) (s : Arm64.State) :
    e.mkEvent i s = ⟨s.pc, s.sp, dataAccesses i s, none⟩ := by
  rw [hmk]; simp [mkEv, callTarget]

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      2 ^ 64 + x.toNat - y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hny65, hx65]
    have h1 : ((1#65 : BitVec 65)).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hsum]
  by_cases h : y.toNat ≤ x.toNat
  · have : 2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat := by omega
    simp [h, this]
  · have : ¬(2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat) := by omega
    simp [h, this]

private theorem dwalk_step_nc {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (rest : DWalk prog mkEv 0 (prog.evalInst i s) f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, hnc, hnr]
  exact .step hrun hf (fun h => by simp [hnr] at h) (by rw [hd]; exact rest)

private theorem dwalk_last_eq (prog : Arm64.Program)
    (mkEv : Arm64.Instr → Arm64.State → Event)
    {s f : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true)
    (hrun' : f.status = .Running)
    (hf : f = prog.evalInst i s) :
    DWalk prog mkEv 0 s f [mkEv i s] := by
  subst hf
  exact .last hrun hfetch hret hrun'

private theorem calls_append (e : Env) (l1 l2 : List Event) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  simp [calls, List.filterMap_append]

private theorem dataBytes_append (e : Env) (w : Bool) (l1 l2 : List Event) :
    dataBytes e w (l1 ++ l2) = dataBytes e w l1 ++ dataBytes e w l2 := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem stackUse_append (e : Env) (l1 l2 : List Event)
    (h1 : stackUse e l1 = 0) : stackUse e (l1 ++ l2) = stackUse e l2 := by
  simp only [stackUse, List.map_append, List.foldl_append]
  change (List.map (fun ev => (e.state.sp - ev.low).toNat) l2).foldl max (stackUse e l1) = _
  rw [h1]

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

private theorem step_mov_orr (prog : Arm64.Program) (s : Arm64.State)
    (rd rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rm))).advancePC := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.writeReg, Arm64.State.readReg,
      Arm64.State.readReg64]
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

private theorem step_adds (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr rn)).toNat + (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rd)
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm) <<< 0) false).1).readReg64 (.gpr rd) = _
    rw [writeReg64_readReg64_same _ _ hrd, BitVec.shiftLeft_zero, addWithCarry64_false_res]
  · change (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm) <<< 0) false).2.c = _
    rw [BitVec.shiftLeft_zero, addWithCarry64_false_c]
  · intro k hk
    change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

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

private theorem step_madd (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm ra : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s =
      (s.writeReg64 (.gpr rd)
        (s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execDataProc3
    simp [Arm64.State.writeReg]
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

private theorem step_str_xzr (prog : Arm64.Program) (s : Arm64.State)
    (rn : BitVec 5) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + 0#64 = ea)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 .xzr (.Offset (.gpr rn) 0#64)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea 0#64 ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) 0#64) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, Arm64.State.readReg64, Bool.not_true, Bool.false_eq_true, ite_false,
    Arm64.State.advancePC, Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, trivial, fun _ => trivial⟩

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iRet s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem ret_tail_exec (e : Env) (words : Array (BitVec 32)) (idx : Nat)
    (hidx_lt : idx + 1 < words.size)
    (hdec0 : Arm64.decode (words[idx]'(by omega)) = some iMovRet0)
    (hdec1 : Arm64.decode (words[idx + 1]'hidx_lt) = some iRet)
    (hProg : e.prog = Arm64.Program.ofWords e.base words.toList)
    (hMkEv : e.mkEvent = mkEv)
    (sMid : Arm64.State)
    (hMidRun : sMid.status = .Running)
    (hMidPc : sMid.pc = e.base + BitVec.ofNat 64 (4 * idx))
    (hMidSp : sMid.sp = e.state.sp)
    (hMidX30 : sMid.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hMidOther : ∀ k, 18 ≤ k → k ≤ 29 → sMid.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hLoadedMid : (Arm64.Program.ofWords e.base words.toList).CodeLoaded sMid.mem) :
    ∃ tailEvs f,
      DWalk e.prog e.mkEvent 0 sMid f tailEvs ∧
      tailEvs.length = 2 ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      f.mem = sMid.mem ∧
      Returned e f ∧
      (∀ ev ∈ tailEvs, ev.low = e.state.sp) ∧
      dataBytes e false tailEvs = [] ∧
      dataBytes e true tailEvs = [] ∧
      calls e tailEvs = [] := by
  have f0 : e.prog.fetchMem sMid.mem sMid.pc = some iMovRet0 := by
    rw [hMidPc, hProg, fetch_word_at e.base words sMid.mem hLoadedMid ⟨idx, by omega⟩]
    exact hdec0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iMovRet0 sMid := ⟨_, rfl⟩
  have hst0 := step_movz e.prog sMid 0#5 (by decide) 0#16
  rw [← hs1] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, _, hs1_x0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1_pc0, hMidPc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have hs1_run : s1.status = .Running := hs1_run0.trans hMidRun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp0.trans hMidSp
  have f1 : e.prog.fetchMem s1.mem s1.pc = some iRet := by
    rw [hs1_mem, hs1_pc, hProg, fetch_word_at e.base words sMid.mem hLoadedMid ⟨idx + 1, hidx_lt⟩]
    exact hdec1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iRet s1 := ⟨_, rfl⟩
  have hst1 := step_ret e.prog s1
  rw [← hs2] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_regs⟩ := hst1
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e := by
    rw [hs1_regs 30#5 (by decide)]; exact hMidX30
  have hs2_pc : s2.pc = ret e := hs2_pc0.trans hs1_x30
  have hs2_mem : s2.mem = sMid.mem := hs2_mem0.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
  have hs2_x0 : s2.readReg64 (argReg 0) = 0#64 := by
    rw [show argReg 0 = .gpr 0#5 from rfl, hs2_regs 0#5]; exact hs1_x0
  have hWalk : DWalk e.prog e.mkEvent 0 sMid s2 [e.mkEvent iMovRet0 sMid, e.mkEvent iRet s1] := by
    refine dwalk_flat_step hMidRun f0 (by simp [isReturn]) (by simp [isCall]) ?_
    rw [← hs1]
    exact dwalk_last_eq e.prog e.mkEvent hs1_run f1 rfl hs2_run hs2
  let ev0 := e.mkEvent iMovRet0 sMid
  let ev1 := e.mkEvent iRet s1
  have hev0 : ev0 = ⟨sMid.pc, e.state.sp, [], none⟩ := by
    simp [ev0, hMkEv, mkEv, dataAccesses, callTarget, hMidSp]
  have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    simp [ev1, hMkEv, mkEv, dataAccesses, callTarget, hs1_sp]
  refine ⟨[ev0, ev1], s2, hWalk, rfl, hs2_x0, hs2_mem, ⟨hs2_pc, hs2_sp, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, show (0#5 : BitVec 5).toNat = 0 from rfl,
        Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    dsimp only [argReg] at hMidOther ⊢
    rw [hs2_regs (BitVec.ofNat 5 k), hs1_regs (BitVec.ofNat 5 k) hk0]
    exact hMidOther k (by omega) hk2
  · dsimp only [argReg] at hMidOther ⊢
    rw [hs2_regs 18#5, hs1_regs 18#5 (by decide)]
    exact hMidOther 18 (by omega) (by omega)
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · rw [hev0]
    · rw [hev1]
  · simp [dataBytes, hev0, hev1]
  · simp [dataBytes, hev0, hev1]
  · exact calls_eq_nil_of_all e _ fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl
      · rw [hev0]
      · rw [hev1]

private theorem guarantees_stack_of_eq {e : Env} {f : Arm64.State} {evs : List Event}
    (h : stackUse e evs = 0) : (project e f evs).stack ≤ 0 := by
  change stackUse e evs ≤ 0; rw [h]; exact Nat.zero_le _

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

/-! ### Prefix Execution & Main Evaluation -/

set_option maxHeartbeats 800000 in
private theorem prefix_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hMkEv : e.mkEvent = mkEv) (hOff : e.entryOffset = 0) :
    ∃ preEvs sMid,
      (∀ evsRest f, DWalk e.prog e.mkEvent 0 sMid f evsRest → DWalk e.prog e.mkEvent 0 e.state f (preEvs ++ evsRest)) ∧
      sMid.status = .Running ∧
      sMid.sp = e.state.sp ∧
      sMid.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) ∧
      (∀ k, 18 ≤ k → k ≤ 29 → sMid.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sMid.readReg64 (.gpr 0#5) = addr a.state ∧
      sMid.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) ∧
      sMid.readReg64 (.gpr 3#5) = addr a.result ∧
      sMid.readReg64 (.gpr 4#5) = addr a.config ∧
      sMid.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) ∧
      sMid.pstate.c = decide (buildersCount m a ≤ builderIndexVal m a) ∧
      sMid.mem = e.state.mem.write64 (addr a.result) 0#64 ∧
      sMid.pc = (if buildersCount m a ≤ builderIndexVal m a then
          e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 7))
        else e.base + BitVec.ofNat 64 (4 * (match a.preset with | .mainnet => 12 | .minimal => 8))) ∧
      preEvs.length = (match a.preset with | .mainnet => 12 | .minimal => 8) ∧
      (∀ ev ∈ preEvs, ev.low = e.state.sp) ∧
      dataBytes e false preEvs =
        (((List.range 8).map fun j => addr a.builderIndex + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + buildersOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j)).filter
          (pubFilter e) ∧
      dataBytes e true preEvs =
        ((List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e preEvs = [] := by
  rcases hent with ⟨_hal_st, hfit_st, _hal_part, hle_part, hfit_part, _hal_idx, hfit_idx,
    _hal_cfg, hfit_cfg, _hal_res, hfit_res, hap_res_st, hap_res_part, hap_res_idx,
    hap_res_cfg, _⟩
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hadm.loaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hadm.argRegs 0 (by simp [argsList, InitiateBuilderExit.argsList])
    simpa [argsList, InitiateBuilderExit.argsList, argReg] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.builderIndex := by
    have h := hadm.argRegs 1 (by simp [argsList, InitiateBuilderExit.argsList])
    simpa [argsList, InitiateBuilderExit.argsList, argReg] using h
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.config := by
    have h := hadm.argRegs 2 (by simp [argsList, InitiateBuilderExit.argsList])
    simpa [argsList, InitiateBuilderExit.argsList, argReg] using h
  have hX3 : e.state.readReg64 (.gpr 3#5) = addr a.result := by
    have h := hadm.argRegs 3 (by simp [argsList, InitiateBuilderExit.argsList])
    simpa [argsList, InitiateBuilderExit.argsList, argReg] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hOff]
  have hRun0 : e.state.status = .Running := hadm.running
  have hCanW_res : e.state.mem.canWrite (addr a.result) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem _ fun j hj =>
      (hadm.writePerm _ (Or.inl (within_of_add hfit_res hj))).2
  -- Step 0: str xzr, [x3]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some iStrResZero := by
    rw [hPc0, show (0 : Nat) = 4 * 0 from rfl, fetch_at e a.preset e.state.mem hProg (hProg ▸ hLoaded) 0
      (by rw [presetWords_size]; cases a.preset <;> decide)]
    cases a.preset with
      | mainnet => exact dec_m0
      | minimal => exact dec_n0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iStrResZero e.state := ⟨_, rfl⟩
  have hst0 := step_str_xzr e.prog e.state 3#5 (addr a.result) (by rw [hX3, BitVec.add_zero]) hCanW_res
  rw [← hs1] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, _, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hPc0, BitVec.add_assoc]; rfl
  have hs1_run : s1.status = .Running := hs1_run0.trans hRun0
  have hLoad1 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s1.mem := by
    rw [hs1_mem]
    apply @codeLoaded_write64_outside _ e.base _ e.textBytes hLoaded rfl
      (by rw [ofWords_code_length, Array.length_toList, ← hText]) a.result 0#64 hfit_res fun p hp himg => ?_
    exact hadm.dataApart p (Or.inl hp) himg
  -- Step 1: mov x4, x2
  have f1 : e.prog.fetchMem s1.mem s1.pc = some iMovX4X2 := by
    rw [hs1_pc, fetch_at e a.preset s1.mem hProg (hProg ▸ hLoad1) 1
      (by rw [presetWords_size]; cases a.preset <;> decide)]
    cases a.preset with
      | mainnet => exact dec_m1
      | minimal => exact dec_n1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iMovX4X2 s1 := ⟨_, rfl⟩
  have hst1 := step_mov_orr e.prog s1 4#5 2#5 (by decide)
  rw [← hs2] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x4, hs2_regs⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc]; exact pc_step e.base 1
  have hs2_mem : s2.mem = s1.mem := hs2_mem0
  have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp0
  have hCanR_idx : s2.mem.canRead (addr a.builderIndex) 8 = true := by
    rw [hs2_mem, hs1_mem]
    exact canRead8_write64_of_within e.state.mem a.result a.builderIndex 8 0 0#64 hfit_idx (by omega)
      fun p hp => hadm.readPerm p (Or.inr (Or.inr (Or.inl hp)))
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.builderIndex := by
    rw [hs2_regs 1#5 (by decide), hs1_regs 1#5, hX1]
  have hs2_x4' : s2.readReg64 (.gpr 4#5) = addr a.config := by
    rw [hs2_x4, hs1_regs 2#5, hX2]
  -- Step 2: ldr x1, [x1]
  have f2 : e.prog.fetchMem s2.mem s2.pc = some iLdrIdx := by
    rw [hs2_pc, hs2_mem, fetch_at e a.preset s1.mem hProg (hProg ▸ hLoad1) 2
      (by rw [presetWords_size]; cases a.preset <;> decide)]
    cases a.preset with
      | mainnet => exact dec_m2
      | minimal => exact dec_n2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst iLdrIdx s2 := ⟨_, rfl⟩
  have hst2 := step_ldr_off e.prog s2 1#5 1#5 (by decide) 0#64 (addr a.builderIndex)
    (by rw [hs2_x1, BitVec.add_zero]) hCanR_idx
  rw [← hs3] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x1_raw, hs3_regs⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc]; exact pc_step e.base 2
  have hs3_mem : s3.mem = s1.mem := hs3_mem0.trans hs2_mem
  have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
  have hs3_sp : s3.sp = e.state.sp := hs3_sp0.trans hs2_sp
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hs3_x1_raw, hs2_mem, hs1_mem]
    have hap_idx := read64_write64_apart e.state.mem a.result a.builderIndex 8 0 0#64 hfit_res hfit_idx (by omega) hap_res_idx
    rw [Nat.add_zero] at hap_idx; rw [hap_idx]
    exact read64_eq_u64At e.state.mem m hadm.memory a.builderIndex
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs3_regs 0#5 (by decide), hs2_regs 0#5 (by decide), hs1_regs 0#5, hX0]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr a.result := by
    rw [hs3_regs 3#5 (by decide), hs2_regs 3#5 (by decide), hs1_regs 3#5, hX3]
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = addr a.config := by
    rw [hs3_regs 4#5 (by decide), hs2_x4']
  have hCanR_off : s3.mem.canRead (addr (a.state + buildersOffset a.preset)) 8 = true := by
    rw [hs3_mem, hs1_mem]
    exact canRead8_write64_of_within e.state.mem a.result a.state (beaconStateMinBytes a.preset)
      (buildersOffset a.preset) 0#64 hfit_st (builders_offset_fits a.preset)
      fun p hp => hadm.readPerm p (Or.inl hp)
  have hCanR_cnt : s3.mem.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true := by
    rw [hs3_mem, hs1_mem]
    exact canRead8_write64_of_within e.state.mem a.result a.state (beaconStateMinBytes a.preset)
      (buildersCountOffset a.preset) 0#64 hfit_st (builders_count_offset_fits a.preset)
      fun p hp => hadm.readPerm p (Or.inl hp)
  have hEv0 : e.mkEvent iStrResZero e.state =
      ⟨e.state.pc, e.state.sp, [⟨true, addr a.result, 8⟩], none⟩ := by
    rw [mkEv_noncall_acc e hMkEv]
    simp [dataAccesses, evalAddrMode, hX3]
  have hEv1 : e.mkEvent iMovX4X2 s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs1_sp0]
  have hEv2 : e.mkEvent iLdrIdx s2 =
      ⟨s2.pc, e.state.sp, [⟨false, addr a.builderIndex, 8⟩], none⟩ := by
    rw [mkEv_noncall_acc e hMkEv]
    simp [dataAccesses, evalAddrMode, hs2_sp, hs2_x1]
  -- Split by preset for loading buildersPartOffset (x9) and buildersCount (x10),
  -- then add x9, x0, x9; cmp x1, x10; b.hs fail
  rcases hpreset : a.preset with _ | _
  · -- Mainnet (words 3..11)
    have hboff_ea : s3.readReg64 (.gpr 0#5) + (0xc4f8#64 ||| (0x0029#64 <<< 16)) =
        addr (a.state + buildersOffset .mainnet) := by
      rw [hs3_x0, show (0xc4f8#64 : BitVec 64) ||| (0x0029#64 <<< 16) = BitVec.ofNat 64 (buildersOffset .mainnet) from by decide]
      exact addr_add_nat _ _ (by unfold Fits at hfit_st; have := builders_offset_fits .mainnet; rw [hpreset] at hfit_st; omega)
    have hbcnt_ea : s3.readReg64 (.gpr 0#5) + (0xc500#64 ||| (0x0029#64 <<< 16)) =
        addr (a.state + buildersCountOffset .mainnet) := by
      rw [hs3_x0, show (0xc500#64 : BitVec 64) ||| (0x0029#64 <<< 16) = BitVec.ofNat 64 (buildersCountOffset .mainnet) from by decide]
      exact addr_add_nat _ _ (by unfold Fits at hfit_st; have := builders_count_offset_fits .mainnet; rw [hpreset] at hfit_st; omega)
    -- Word 3: movz x16, #0xc4f8
    have f3 : e.prog.fetchMem s3.mem s3.pc = some imMovzPtr := by
      rw [hs3_pc, hs3_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 3 (by rw [presetWords_size]; decide)]
      exact dec_m3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imMovzPtr s3 := ⟨_, rfl⟩
    have hst3 := step_movz e.prog s3 16#5 (by decide) 0xc4f8#16
    rw [← hs4] at hst3
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_x16, hs4_regs⟩ := hst3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc0, hs3_pc]; exact pc_step e.base 3
    have hs4_mem : s4.mem = s1.mem := hs4_mem0.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
    -- Word 4: movk x16, #0x29, lsl #16
    have f4 : e.prog.fetchMem s4.mem s4.pc = some imMovk := by
      rw [hs4_pc, hs4_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 4 (by rw [presetWords_size]; decide)]
      exact dec_m4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imMovk s4 := ⟨_, rfl⟩
    have hst4 := step_movk16 e.prog s4 16#5 (by decide) 0x0029#16
    rw [← hs5] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x16_raw, hs5_regs⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc0, hs4_pc]; exact pc_step e.base 4
    have hs5_mem : s5.mem = s1.mem := hs5_mem0.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp := hs5_sp0.trans hs4_sp
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersOffset .mainnet) := by
      rw [hs5_x16_raw, hs4_x16]; decide
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs5_regs 0#5 (by decide), hs4_regs 0#5 (by decide), hs3_x0]
    -- Word 5: ldr x9, [x0, x16]
    have f5 : e.prog.fetchMem s5.mem s5.pc = some imLdrPtr := by
      rw [hs5_pc, hs5_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 5 (by rw [presetWords_size]; decide)]
      exact dec_m5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imLdrPtr s5 := ⟨_, rfl⟩
    have h5_ea : s5.readReg64 (.gpr 0#5) + s5.readReg64 (.gpr 16#5) = addr (a.state + buildersOffset .mainnet) := by
      rw [hs5_x0, hs5_x16]
      exact addr_add_nat _ _ (by unfold Fits at hfit_st; have := builders_offset_fits .mainnet; rw [hpreset] at hfit_st; omega)
    have hst5 := step_ldr_reg e.prog s5 9#5 0#5 16#5 (by decide) (addr (a.state + buildersOffset .mainnet))
      h5_ea (by rw [hs5_mem, ← hs3_mem]; simpa [hpreset] using hCanR_off)
    rw [← hs6] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_x9_raw, hs6_regs⟩ := hst5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc0, hs5_pc]; exact pc_step e.base 5
    have hs6_mem : s6.mem = s1.mem := hs6_mem0.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
    have hs6_x9 : s6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs6_x9_raw, hs5_mem, hs1_mem, ← hpreset]
      rw [read64_write64_apart e.state.mem a.result a.state (beaconStateMinBytes a.preset)
        (buildersOffset a.preset) 0#64 hfit_res hfit_st (builders_offset_fits a.preset) hap_res_st]
      exact read64_eq_u64At e.state.mem m hadm.memory (a.state + buildersOffset a.preset)
    -- Word 6: movz x16, #0xc500
    have f6 : e.prog.fetchMem s6.mem s6.pc = some imMovzCnt := by
      rw [hs6_pc, hs6_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 6 (by rw [presetWords_size]; decide)]
      exact dec_m6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst imMovzCnt s6 := ⟨_, rfl⟩
    have hst6 := step_movz e.prog s6 16#5 (by decide) 0xc500#16
    rw [← hs7] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, hs7_x16, hs7_regs⟩ := hst6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc0, hs6_pc]; exact pc_step e.base 6
    have hs7_mem : s7.mem = s1.mem := hs7_mem0.trans hs6_mem
    have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
    have hs7_sp : s7.sp = e.state.sp := hs7_sp0.trans hs6_sp
    -- Word 7: movk x16, #0x29, lsl #16
    have f7 : e.prog.fetchMem s7.mem s7.pc = some imMovk := by
      rw [hs7_pc, hs7_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 7 (by rw [presetWords_size]; decide)]
      exact dec_m7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst imMovk s7 := ⟨_, rfl⟩
    have hst7 := step_movk16 e.prog s7 16#5 (by decide) 0x0029#16
    rw [← hs8] at hst7
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, _, hs8_x16_raw, hs8_regs⟩ := hst7
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc0, hs7_pc]; exact pc_step e.base 7
    have hs8_mem : s8.mem = s1.mem := hs8_mem0.trans hs7_mem
    have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
    have hs8_sp : s8.sp = e.state.sp := hs8_sp0.trans hs7_sp
    have hs8_x16 : s8.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersCountOffset .mainnet) := by
      rw [hs8_x16_raw, hs7_x16]; decide
    have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs8_regs 0#5 (by decide), hs7_regs 0#5 (by decide), hs6_regs 0#5 (by decide), hs5_x0]
    -- Word 8: ldr x10, [x0, x16]
    have f8 : e.prog.fetchMem s8.mem s8.pc = some imLdrCnt := by
      rw [hs8_pc, hs8_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 8 (by rw [presetWords_size]; decide)]
      exact dec_m8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst imLdrCnt s8 := ⟨_, rfl⟩
    have h8_ea : s8.readReg64 (.gpr 0#5) + s8.readReg64 (.gpr 16#5) = addr (a.state + buildersCountOffset .mainnet) := by
      rw [hs8_x0, hs8_x16]
      exact addr_add_nat _ _ (by unfold Fits at hfit_st; have := builders_count_offset_fits .mainnet; rw [hpreset] at hfit_st; omega)
    have hst8 := step_ldr_reg e.prog s8 10#5 0#5 16#5 (by decide) (addr (a.state + buildersCountOffset .mainnet))
      h8_ea (by rw [hs8_mem, ← hs3_mem]; simpa [hpreset] using hCanR_cnt)
    rw [← hs9] at hst8
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, _, hs9_x10_raw, hs9_regs⟩ := hst8
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc0, hs8_pc]; exact pc_step e.base 8
    have hs9_mem : s9.mem = s1.mem := hs9_mem0.trans hs8_mem
    have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
    have hs9_sp : s9.sp = e.state.sp := hs9_sp0.trans hs8_sp
    have hs9_x10 : s9.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs9_x10_raw, hs8_mem, hs1_mem, ← hpreset]
      rw [read64_write64_apart e.state.mem a.result a.state (beaconStateMinBytes a.preset)
        (buildersCountOffset a.preset) 0#64 hfit_res hfit_st (builders_count_offset_fits a.preset) hap_res_st]
      exact read64_eq_u64At e.state.mem m hadm.memory (a.state + buildersCountOffset a.preset)
    have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs9_regs 0#5 (by decide), hs8_x0]
    have hs9_x9 : s9.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs9_regs 9#5 (by decide), hs8_regs 9#5 (by decide), hs7_regs 9#5 (by decide), hs6_x9]
    -- Word 9: add x9, x0, x9
    have f9 : e.prog.fetchMem s9.mem s9.pc = some iAddBase := by
      rw [hs9_pc, hs9_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 9 (by rw [presetWords_size]; decide)]
      exact dec_m9
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iAddBase s9 := ⟨_, rfl⟩
    have hst9 := step_add_shift e.prog s9 9#5 0#5 9#5 (by decide)
    rw [← hs10] at hst9
    obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, _, hs10_x9_raw, hs10_regs⟩ := hst9
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by rw [hs10_pc0, hs9_pc]; exact pc_step e.base 9
    have hs10_mem : s10.mem = s1.mem := hs10_mem0.trans hs9_mem
    have hs10_run : s10.status = .Running := hs10_run0.trans hs9_run
    have hs10_sp : s10.sp = e.state.sp := hs10_sp0.trans hs9_sp
    have hs10_x9 : s10.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hs10_x9_raw, hs9_x0, hs9_x9]
      dsimp only [addr, Lantern.Reference.addr]
      rw [← BitVec.ofNat_add]
    -- Word 10: cmp x1, x10
    have f10 : e.prog.fetchMem s10.mem s10.pc = some iCmpIdx := by
      rw [hs10_pc, hs10_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 10 (by rw [presetWords_size]; decide)]
      exact dec_m10
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst iCmpIdx s10 := ⟨_, rfl⟩
    have hst10 := step_cmp_subs e.prog s10 1#5 10#5
    rw [← hs11] at hst10
    obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_ps, hs11_regs⟩ := hst10
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [hs11_pc0, hs10_pc]; exact pc_step e.base 10
    have hs11_mem : s11.mem = s1.mem := hs11_mem0.trans hs10_mem
    have hs11_run : s11.status = .Running := hs11_run0.trans hs10_run
    have hs11_sp : s11.sp = e.state.sp := hs11_sp0.trans hs10_sp
    have hs11_x1 : s11.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs11_regs 1#5, hs10_regs 1#5 (by decide), hs9_regs 1#5 (by decide), hs8_regs 1#5 (by decide),
        hs7_regs 1#5 (by decide), hs6_regs 1#5 (by decide), hs5_regs 1#5 (by decide), hs4_regs 1#5 (by decide), hs3_x1]
    have hs11_x10 : s11.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs11_regs 10#5, hs10_regs 10#5 (by decide), hs9_x10]
    have hs11_c : s11.pstate.c = decide (buildersCount m a ≤ builderIndexVal m a) := by
      rw [hs11_ps, addWithCarry64_sub_c,
        show s10.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) by rw [← hs11_regs 1#5, hs11_x1],
        show s10.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) by rw [← hs11_regs 10#5, hs11_x10]]
      have hidx_lt : builderIndexVal m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m a.builderIndex
      have hcnt_lt : buildersCount m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m (a.state + buildersCountOffset a.preset)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hcnt_lt]
    -- Word 11: b.hs fail
    have f11 : e.prog.fetchMem s11.mem s11.pc = some iBhsFail := by
      rw [hs11_pc, hs11_mem, fetch_at e .mainnet s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 11 (by rw [presetWords_size]; decide)]
      exact dec_m11
    obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst iBhsFail s11 := ⟨_, rfl⟩
    have hst11 := step_bcond_cs e.prog s11 0x3c#64
    rw [← hs12] at hst11
    obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, hs12_ps, hs12_regs⟩ := hst11
    have hWalk : ∀ evsRest f, DWalk e.prog e.mkEvent 0 s12 f evsRest →
        DWalk e.prog e.mkEvent 0 e.state f
          ([e.mkEvent iStrResZero e.state, e.mkEvent iMovX4X2 s1, e.mkEvent iLdrIdx s2,
            e.mkEvent imMovzPtr s3, e.mkEvent imMovk s4, e.mkEvent imLdrPtr s5,
            e.mkEvent imMovzCnt s6, e.mkEvent imMovk s7, e.mkEvent imLdrCnt s8,
            e.mkEvent iAddBase s9, e.mkEvent iCmpIdx s10, e.mkEvent iBhsFail s11] ++ evsRest) := by
      intro evsRest f hrest
      refine dwalk_step_nc hRun0 f0 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs1]; refine dwalk_step_nc hs1_run f1 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs2]; refine dwalk_step_nc hs2_run f2 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs3]; refine dwalk_step_nc hs3_run f3 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs4]; refine dwalk_step_nc hs4_run f4 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs5]; refine dwalk_step_nc hs5_run f5 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs6]; refine dwalk_step_nc hs6_run f6 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs7]; refine dwalk_step_nc hs7_run f7 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs8]; refine dwalk_step_nc hs8_run f8 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs9]; refine dwalk_step_nc hs9_run f9 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs10]; refine dwalk_step_nc hs10_run f10 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs11]; refine dwalk_step_nc hs11_run f11 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs12]; exact hrest
    have hEv3 : e.mkEvent imMovzPtr s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs3_sp]
    have hEv4 : e.mkEvent imMovk s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs4_sp]
    have hEv5 : e.mkEvent imLdrPtr s5 = ⟨s5.pc, e.state.sp, [⟨false, addr (a.state + buildersOffset .mainnet), 8⟩], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, extendVal, hs5_sp, h5_ea]
    have hEv6 : e.mkEvent imMovzCnt s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs6_sp]
    have hEv7 : e.mkEvent imMovk s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs7_sp]
    have hEv8 : e.mkEvent imLdrCnt s8 = ⟨s8.pc, e.state.sp, [⟨false, addr (a.state + buildersCountOffset .mainnet), 8⟩], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, extendVal, hs8_sp, h8_ea]
    have hEv9 : e.mkEvent iAddBase s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs9_sp]
    have hEv10 : e.mkEvent iCmpIdx s10 = ⟨s10.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs10_sp]
    have hEv11 : e.mkEvent iBhsFail s11 = ⟨s11.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs11_sp]
    refine ⟨_, s12, hWalk, hs12_run0.trans hs11_run, hs12_sp0.trans hs11_sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hs12_mem0.trans (hs11_mem.trans hs1_mem), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [argReg]
      rw [hs12_regs 30#5, hs11_regs 30#5, hs10_regs 30#5 (by decide), hs9_regs 30#5 (by decide),
        hs8_regs 30#5 (by decide), hs7_regs 30#5 (by decide), hs6_regs 30#5 (by decide),
        hs5_regs 30#5 (by decide), hs4_regs 30#5 (by decide), hs3_regs 30#5 (by decide),
        hs2_regs 30#5 (by decide), hs1_regs 30#5]
    · intro k hk1 hk2
      dsimp only [argReg]
      rw [hs12_regs _, hs11_regs _, hs10_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs9_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs8_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs7_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs6_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs5_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs4_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs3_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs2_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs1_regs _]
    · rw [hs12_regs 0#5, hs11_regs 0#5, hs10_regs 0#5 (by decide), hs9_x0]
    · rw [hs12_regs 1#5, hs11_x1]
    · rw [hs12_regs 3#5, hs11_regs 3#5, hs10_regs 3#5 (by decide), hs9_regs 3#5 (by decide),
        hs8_regs 3#5 (by decide), hs7_regs 3#5 (by decide), hs6_regs 3#5 (by decide),
        hs5_regs 3#5 (by decide), hs4_regs 3#5 (by decide), hs3_x3]
    · rw [hs12_regs 4#5, hs11_regs 4#5, hs10_regs 4#5 (by decide), hs9_regs 4#5 (by decide),
        hs8_regs 4#5 (by decide), hs7_regs 4#5 (by decide), hs6_regs 4#5 (by decide),
        hs5_regs 4#5 (by decide), hs4_regs 4#5 (by decide), hs3_x4]
    · rw [hs12_regs 9#5, hs11_regs 9#5, hs10_x9]
    · rw [hs12_ps, hs11_c]
    · rw [hs12_pc0, hs11_c]
      by_cases hc : buildersCount m a ≤ builderIndexVal m a
      · simp only [hc, decide_true, ↓reduceIte, hs11_pc]
        rw [show (0x3c#64 : BitVec 64) = BitVec.ofNat 64 (4 * 15) from rfl, pc_jump]
        rfl
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, hs11_pc]
        exact pc_step e.base 11
    · simp
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hEv0, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7, hEv8, hEv9, hEv10, hEv11]
    · dsimp only [dataBytes]; congr 1
      simp [hEv0, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7, hEv8, hEv9, hEv10, hEv11, DataAccess.addresses]
    · dsimp only [dataBytes]; congr 1
      simp [hEv0, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7, hEv8, hEv9, hEv10, hEv11, DataAccess.addresses]
    · exact calls_eq_nil_of_all e _ fun ev hev => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hEv0, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7, hEv8, hEv9, hEv10, hEv11]
  · -- Minimal (words 3..7)
    -- Word 3: ldr x9, [x0, #0x2978]
    have f3 : e.prog.fetchMem s3.mem s3.pc = some inLdrPtr := by
      rw [hs3_pc, hs3_mem, fetch_at e .minimal s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 3 (by rw [presetWords_size]; decide)]
      exact dec_n3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst inLdrPtr s3 := ⟨_, rfl⟩
    have h3_ea : s3.readReg64 (.gpr 0#5) + 0x2978#64 = addr (a.state + buildersOffset .minimal) := by
      rw [hs3_x0, show (0x2978#64 : BitVec 64) = BitVec.ofNat 64 (buildersOffset .minimal) from rfl]
      exact addr_add_nat _ _ (by unfold Fits at hfit_st; have := builders_offset_fits .minimal; rw [hpreset] at hfit_st; omega)
    have hst3 := step_ldr_off e.prog s3 9#5 0#5 (by decide) 0x2978#64 (addr (a.state + buildersOffset .minimal))
      h3_ea (by rw [hs3_mem, ← hs3_mem]; simpa [hpreset] using hCanR_off)
    rw [← hs4] at hst3
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_x9_raw, hs4_regs⟩ := hst3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc0, hs3_pc]; exact pc_step e.base 3
    have hs4_mem : s4.mem = s1.mem := hs4_mem0.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
    have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs4_x9_raw, hs3_mem, hs1_mem, ← hpreset]
      rw [read64_write64_apart e.state.mem a.result a.state (beaconStateMinBytes a.preset)
        (buildersOffset a.preset) 0#64 hfit_res hfit_st (builders_offset_fits a.preset) hap_res_st]
      exact read64_eq_u64At e.state.mem m hadm.memory (a.state + buildersOffset a.preset)
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by rw [hs4_regs 0#5 (by decide), hs3_x0]
    -- Word 4: ldr x10, [x0, #0x2980]
    have f4 : e.prog.fetchMem s4.mem s4.pc = some inLdrCnt := by
      rw [hs4_pc, hs4_mem, fetch_at e .minimal s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 4 (by rw [presetWords_size]; decide)]
      exact dec_n4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst inLdrCnt s4 := ⟨_, rfl⟩
    have h4_ea : s4.readReg64 (.gpr 0#5) + 0x2980#64 = addr (a.state + buildersCountOffset .minimal) := by
      rw [hs4_x0, show (0x2980#64 : BitVec 64) = BitVec.ofNat 64 (buildersCountOffset .minimal) from rfl]
      exact addr_add_nat _ _ (by unfold Fits at hfit_st; have := builders_count_offset_fits .minimal; rw [hpreset] at hfit_st; omega)
    have hst4 := step_ldr_off e.prog s4 10#5 0#5 (by decide) 0x2980#64 (addr (a.state + buildersCountOffset .minimal))
      h4_ea (by rw [hs4_mem, ← hs3_mem]; simpa [hpreset] using hCanR_cnt)
    rw [← hs5] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x10_raw, hs5_regs⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc0, hs4_pc]; exact pc_step e.base 4
    have hs5_mem : s5.mem = s1.mem := hs5_mem0.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp := hs5_sp0.trans hs4_sp
    have hs5_x10 : s5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs5_x10_raw, hs4_mem, hs1_mem, ← hpreset]
      rw [read64_write64_apart e.state.mem a.result a.state (beaconStateMinBytes a.preset)
        (buildersCountOffset a.preset) 0#64 hfit_res hfit_st (builders_count_offset_fits a.preset) hap_res_st]
      exact read64_eq_u64At e.state.mem m hadm.memory (a.state + buildersCountOffset a.preset)
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.state := by rw [hs5_regs 0#5 (by decide), hs4_x0]
    have hs5_x9 : s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs5_regs 9#5 (by decide), hs4_x9]
    -- Word 5: add x9, x0, x9
    have f5 : e.prog.fetchMem s5.mem s5.pc = some iAddBase := by
      rw [hs5_pc, hs5_mem, fetch_at e .minimal s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 5 (by rw [presetWords_size]; decide)]
      exact dec_n5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst iAddBase s5 := ⟨_, rfl⟩
    have hst5 := step_add_shift e.prog s5 9#5 0#5 9#5 (by decide)
    rw [← hs6] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_x9_raw, hs6_regs⟩ := hst5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc0, hs5_pc]; exact pc_step e.base 5
    have hs6_mem : s6.mem = s1.mem := hs6_mem0.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
    have hs6_x9 : s6.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hs6_x9_raw, hs5_x0, hs5_x9]
      dsimp only [addr, Lantern.Reference.addr]
      rw [← BitVec.ofNat_add]
    -- Word 6: cmp x1, x10
    have f6 : e.prog.fetchMem s6.mem s6.pc = some iCmpIdx := by
      rw [hs6_pc, hs6_mem, fetch_at e .minimal s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 6 (by rw [presetWords_size]; decide)]
      exact dec_n6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iCmpIdx s6 := ⟨_, rfl⟩
    have hst6 := step_cmp_subs e.prog s6 1#5 10#5
    rw [← hs7] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_ps, hs7_regs⟩ := hst6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc0, hs6_pc]; exact pc_step e.base 6
    have hs7_mem : s7.mem = s1.mem := hs7_mem0.trans hs6_mem
    have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
    have hs7_sp : s7.sp = e.state.sp := hs7_sp0.trans hs6_sp
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs7_regs 1#5, hs6_regs 1#5 (by decide), hs5_regs 1#5 (by decide), hs4_regs 1#5 (by decide), hs3_x1]
    have hs7_x10 : s7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs7_regs 10#5, hs6_regs 10#5 (by decide), hs5_x10]
    have hs7_c : s7.pstate.c = decide (buildersCount m a ≤ builderIndexVal m a) := by
      rw [hs7_ps, addWithCarry64_sub_c,
        show s6.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) by rw [← hs7_regs 1#5, hs7_x1],
        show s6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) by rw [← hs7_regs 10#5, hs7_x10]]
      have hidx_lt : builderIndexVal m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m a.builderIndex
      have hcnt_lt : buildersCount m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m (a.state + buildersCountOffset a.preset)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hcnt_lt]
    -- Word 7: b.hs fail
    have f7 : e.prog.fetchMem s7.mem s7.pc = some iBhsFail := by
      rw [hs7_pc, hs7_mem, fetch_at e .minimal s1.mem (hpreset ▸ hProg) (hProg ▸ hLoad1) 7 (by rw [presetWords_size]; decide)]
      exact dec_n7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iBhsFail s7 := ⟨_, rfl⟩
    have hst7 := step_bcond_cs e.prog s7 0x3c#64
    rw [← hs8] at hst7
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_ps, hs8_regs⟩ := hst7
    have hWalk : ∀ evsRest f, DWalk e.prog e.mkEvent 0 s8 f evsRest →
        DWalk e.prog e.mkEvent 0 e.state f
          ([e.mkEvent iStrResZero e.state, e.mkEvent iMovX4X2 s1, e.mkEvent iLdrIdx s2,
            e.mkEvent inLdrPtr s3, e.mkEvent inLdrCnt s4, e.mkEvent iAddBase s5,
            e.mkEvent iCmpIdx s6, e.mkEvent iBhsFail s7] ++ evsRest) := by
      intro evsRest f hrest
      refine dwalk_step_nc hRun0 f0 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs1]; refine dwalk_step_nc hs1_run f1 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs2]; refine dwalk_step_nc hs2_run f2 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs3]; refine dwalk_step_nc hs3_run f3 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs4]; refine dwalk_step_nc hs4_run f4 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs5]; refine dwalk_step_nc hs5_run f5 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs6]; refine dwalk_step_nc hs6_run f6 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs7]; refine dwalk_step_nc hs7_run f7 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hs8]; exact hrest
    have hEv3 : e.mkEvent inLdrPtr s3 = ⟨s3.pc, e.state.sp, [⟨false, addr (a.state + buildersOffset .minimal), 8⟩], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, hs3_sp, h3_ea]
    have hEv4 : e.mkEvent inLdrCnt s4 = ⟨s4.pc, e.state.sp, [⟨false, addr (a.state + buildersCountOffset .minimal), 8⟩], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, hs4_sp, h4_ea]
    have hEv5 : e.mkEvent iAddBase s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs5_sp]
    have hEv6 : e.mkEvent iCmpIdx s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs6_sp]
    have hEv7 : e.mkEvent iBhsFail s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hs7_sp]
    refine ⟨_, s8, hWalk, hs8_run0.trans hs7_run, hs8_sp0.trans hs7_sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hs8_mem0.trans (hs7_mem.trans hs1_mem), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [argReg]
      rw [hs8_regs 30#5, hs7_regs 30#5, hs6_regs 30#5 (by decide), hs5_regs 30#5 (by decide),
        hs4_regs 30#5 (by decide), hs3_regs 30#5 (by decide), hs2_regs 30#5 (by decide), hs1_regs 30#5]
    · intro k hk1 hk2
      dsimp only [argReg]
      rw [hs8_regs _, hs7_regs _, hs6_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs5_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs4_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs3_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs2_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hs1_regs _]
    · rw [hs8_regs 0#5, hs7_regs 0#5, hs6_regs 0#5 (by decide), hs5_x0]
    · rw [hs8_regs 1#5, hs7_x1]
    · rw [hs8_regs 3#5, hs7_regs 3#5, hs6_regs 3#5 (by decide), hs5_regs 3#5 (by decide),
        hs4_regs 3#5 (by decide), hs3_x3]
    · rw [hs8_regs 4#5, hs7_regs 4#5, hs6_regs 4#5 (by decide), hs5_regs 4#5 (by decide),
        hs4_regs 4#5 (by decide), hs3_x4]
    · rw [hs8_regs 9#5, hs7_regs 9#5, hs6_x9]
    · rw [hs8_ps, hs7_c]
    · rw [hs8_pc0, hs7_c]
      by_cases hc : buildersCount m a ≤ builderIndexVal m a
      · simp only [hc, decide_true, ↓reduceIte, hs7_pc]
        rw [show (0x3c#64 : BitVec 64) = BitVec.ofNat 64 (4 * 15) from rfl, pc_jump]
        rfl
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, hs7_pc]
        exact pc_step e.base 7
    · simp
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hEv0, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7]
    · dsimp only [dataBytes]; congr 1
      simp [hEv0, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7, DataAccess.addresses]
    · dsimp only [dataBytes]; congr 1
      simp [hEv0, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7, DataAccess.addresses]
    · exact calls_eq_nil_of_all e _ fun ev hev => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hEv0, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6, hEv7]

private def midBase : Preset → Nat
  | .mainnet => 12
  | .minimal => 8

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvMatch : VariantMatch e a.preset) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        (((List.range 8).map fun j => addr a.builderIndex + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + buildersOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
         (if buildersCount m a ≤ builderIndexVal m a then []
          else ((List.range 8).map fun j => addr (a.state + stateSlotOffset) + BitVec.ofNat 64 j) ++
               ((List.range 8).map fun j => addr (a.config + configMinBuilderWithdrawabilityDelayOffset) + BitVec.ofNat 64 j))).filter
          (pubFilter e) ∧
      (project e f evs).writes =
        (((List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j) ++
         (if buildersCount m a ≤ builderIndexVal m a then
            (List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j
          else if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a then
            (List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j
          else
            (List.range 8).map fun j => addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) + BitVec.ofNat 64 j)).filter
          (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (if buildersCount m a ≤ builderIndexVal m a then
          match a.preset with | .mainnet => 16 | .minimal => 12
        else if 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a then
          match a.preset with | .mainnet => 23 | .minimal => 19
        else
          match a.preset with | .mainnet => 22 | .minimal => 18) := by
  have hent' := hent
  rcases hent with ⟨_hal_st, hfit_st, _hal_part, hle_part, hfit_part, _hal_idx, hfit_idx,
    _hal_cfg, hfit_cfg, _hal_res, hfit_res, hap_res_st, hap_res_part, hap_res_idx,
    hap_res_cfg, _⟩
  rcases hvMatch with ⟨v, hv, hpv, hProg, hText, hMkEv, hOff⟩
  have hVW := variantWords_eq_presetWords hv hpv
  rw [hVW] at hProg hText
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hadm.loaded
  obtain ⟨preEvs, sMid, hPreWalk, hMidRun, hMidSp, hMidX30, hMidOther,
    hMidX0, hMidX1, hMidX3, hMidX4, hMidX9, hMidC, hMidMem, hMidPc,
    hPreLen, hPreLow, hPreRds, hPreWrs, hPreCls⟩ :=
    prefix_exec e m a hent' hadm hProg hText hMkEv hOff
  have hLoadedMid : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded sMid.mem := by
    rw [hMidMem]
    apply @codeLoaded_write64_outside _ e.base _ e.textBytes hLoaded rfl
      (by rw [ofWords_code_length, Array.length_toList, ← hText]) a.result 0#64 hfit_res fun p hp himg => ?_
    exact hadm.dataApart p (Or.inl hp) himg
  have hCanW_res_mid : sMid.mem.canWrite (addr a.result) 8 = true := by
    rw [hMidMem]
    exact canWrite8_write64_of_within e.state.mem a.result 0#64
      (fun p hp => hadm.writePerm p (Or.inl hp)) hfit_res
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · -- Branch 1: builder_index >= builders.count -> INVALID_VALIDATOR_INDEX
    have hPcFail : sMid.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 7)) := by
      rw [hMidPc]; simp [hge]
    -- tailBase + 7: mov x9, #31
    have fT7 : e.prog.fetchMem sMid.mem sMid.pc = some (iMovErr 31#16) := by
      rw [hPcFail, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) (tailBase a.preset + 7)
        (by rw [presetWords_size]; cases a.preset <;> decide)]
      exact dec_t7 a.preset
    obtain ⟨sF1, hsF1⟩ : ∃ sF1, sF1 = e.prog.evalInst (iMovErr 31#16) sMid := ⟨_, rfl⟩
    have hstF1 := step_movz e.prog sMid 9#5 (by decide) 31#16
    rw [← hsF1] at hstF1
    obtain ⟨hsF1_pc0, hsF1_mem0, hsF1_run0, hsF1_sp0, _, hsF1_x9, hsF1_regs⟩ := hstF1
    have hsF1_pc : sF1.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 8)) := by
      rw [hsF1_pc0, hPcFail]; exact pc_step e.base (tailBase a.preset + 7)
    have hsF1_mem : sF1.mem = sMid.mem := hsF1_mem0
    have hsF1_run : sF1.status = .Running := hsF1_run0.trans hMidRun
    have hsF1_sp : sF1.sp = e.state.sp := hsF1_sp0.trans hMidSp
    have hsF1_x3 : sF1.readReg64 (.gpr 3#5) = addr a.result := by
      rw [hsF1_regs 3#5 (by decide), hMidX3]
    -- tailBase + 8: str x9, [x3]
    have fT8 : e.prog.fetchMem sF1.mem sF1.pc = some iStrResX9 := by
      rw [hsF1_pc, hsF1_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) (tailBase a.preset + 8)
        (by rw [presetWords_size]; cases a.preset <;> decide)]
      exact dec_t8 a.preset
    obtain ⟨sF2, hsF2⟩ : ∃ sF2, sF2 = e.prog.evalInst iStrResX9 sF1 := ⟨_, rfl⟩
    have hstF2 := step_str_off e.prog sF1 9#5 3#5 0#64 (addr a.result) ((31#16 : BitVec 16).setWidth 64)
      (by rw [hsF1_x3, BitVec.add_zero]) hsF1_x9 (by rw [hsF1_mem]; exact hCanW_res_mid)
    rw [← hsF2] at hstF2
    obtain ⟨hsF2_pc0, hsF2_mem0, hsF2_run0, hsF2_sp0, _, hsF2_regs⟩ := hstF2
    have hsF2_pc : sF2.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 9)) := by
      rw [hsF2_pc0, hsF1_pc]; exact pc_step e.base (tailBase a.preset + 8)
    have hsF2_mem : sF2.mem = (e.state.mem.write64 (addr a.result) 0#64).write64 (addr a.result) 31#64 := by
      rw [hsF2_mem0, hsF1_mem, hMidMem]; rfl
    have hsF2_run : sF2.status = .Running := hsF2_run0.trans hsF1_run
    have hsF2_sp : sF2.sp = e.state.sp := hsF2_sp0.trans hsF1_sp
    have hLoadedF2 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded sF2.mem := by
      rw [hsF2_mem, ← hMidMem]
      apply @codeLoaded_write64_outside _ e.base _ e.textBytes hLoadedMid rfl
        (by rw [ofWords_code_length, Array.length_toList, ← hText]) a.result 31#64 hfit_res fun p hp himg => ?_
      exact hadm.dataApart p (Or.inl hp) himg
    obtain ⟨tailEvs, f, hTailWalk, hTailLen, hf_x0, hf_mem, hRet, hTailLow, hTailRds, hTailWrs, hTailCls⟩ :=
      ret_tail_exec e (presetWords a.preset) (tailBase a.preset + 9)
        (by rw [presetWords_size]; cases a.preset <;> decide)
        (dec_t9 a.preset) (dec_t10 a.preset) hProg hMkEv sF2 hsF2_run hsF2_pc hsF2_sp
        (by dsimp only [argReg]; rw [hsF2_regs 30#5, hsF1_regs 30#5 (by decide)]; simpa [argReg] using hMidX30)
        (fun k hk1 hk2 => by rw [show argReg k = .gpr (BitVec.ofNat 5 k) from rfl, hsF2_regs _, hsF1_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega)]; simpa [argReg] using hMidOther k hk1 hk2)
        hLoadedF2
    have hFailWalk : DWalk e.prog e.mkEvent 0 sMid f
        (e.mkEvent (iMovErr 31#16) sMid :: e.mkEvent iStrResX9 sF1 :: tailEvs) := by
      refine dwalk_step_nc hMidRun fT7 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsF1]
      refine dwalk_step_nc hsF1_run fT8 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsF2]; exact hTailWalk
    have hWalk : DWalk e.prog e.mkEvent 0 e.state f
        (preEvs ++ (e.mkEvent (iMovErr 31#16) sMid :: e.mkEvent iStrResX9 sF1 :: tailEvs)) :=
      hPreWalk _ f hFailWalk
    have hEvF1 : e.mkEvent (iMovErr 31#16) sMid = ⟨sMid.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hMidSp]
    have hEvF2 : e.mkEvent iStrResX9 sF1 = ⟨sF1.pc, e.state.sp, [⟨true, addr a.result, 8⟩], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, hsF1_sp, hsF1_x3]
    let evs := preEvs ++ (e.mkEvent (iMovErr 31#16) sMid :: e.mkEvent iStrResX9 sF1 :: tailEvs)
    have hf_mem' : f.mem = (e.state.mem.write64 (addr a.result) 0#64).write64 (addr a.result) 31#64 :=
      hf_mem.trans hsF2_mem
    have hst : (project e f evs).status = Status.OK := by rw [project_status, hf_x0]; rfl
    have haft_unchanged : ∀ p, ¬Within a.result 8 p → (project e f evs).after p = m p := by
      intro p hnr
      rw [project_after, hf_mem']
      dsimp only
      rw [read8_write64_outside _ a.result hfit_res 31#64 p hnr,
        read8_write64_outside _ a.result hfit_res 0#64 p hnr, hadm.memory p]
    have haft_res : HoldsU64 (project e f evs).after a.result Status.INVALID_VALIDATOR_INDEX := by
      refine ⟨by decide, ?_⟩
      rw [project_after, hf_mem', readLE_write64 _ a.result 31#64 hfit_res]; decide
    have hguar_result : spec.result m a (project e f evs).status (project e f evs).after := by
      rw [spec_result_eq_outOfRange hge]
      refine ⟨hst, haft_res, ?_, ?_⟩
      · intro i hi
        apply haft_unchanged
        have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
        intro hw; unfold Within addr at hw
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
        rcases hap_res_st with h | h <;> omega
      · intro i hi
        apply haft_unchanged
        have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
        intro hw; unfold Within addr at hw
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
        rcases hap_res_part with h | h <;> omega
    have hEndEvsEq : (e.mkEvent (iMovErr 31#16) sMid :: e.mkEvent iStrResX9 sF1 :: tailEvs) =
        [e.mkEvent (iMovErr 31#16) sMid, e.mkEvent iStrResX9 sF1] ++ tailEvs := rfl
    have hWrs : (project e f evs).writes =
        (((List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j)).filter (pubFilter e) := by
      rw [project_writes, dataBytes_append, hPreWrs, hEndEvsEq, dataBytes_append, hTailWrs, List.append_nil]
      simp only [dataBytes]; unfold pubFilter; rw [← List.filter_append]; congr 1
      simp [hEvF1, hEvF2, DataAccess.addresses]
    have hRds : (project e f evs).reads =
        (((List.range 8).map fun j => addr a.builderIndex + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + buildersOffset a.preset) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j)).filter
          (pubFilter e) := by
      rw [project_reads, dataBytes_append, hPreRds, hEndEvsEq, dataBytes_append, hTailRds, List.append_nil]
      simp [dataBytes, hEvF1, hEvF2]
    have hCls : (project e f evs).calls = [] := by
      rw [project_calls, calls_append, hPreCls, hEndEvsEq, calls_append, hTailCls]
      simp [calls, hEvF1, hEvF2]
    have hStk : (project e f evs).stack ≤ spec.stackBound .arm64 m a := by
      exact guarantees_stack_of_eq (by
        rw [stackUse_append e preEvs _ (stackUse_eq_zero_of_sp e preEvs hPreLow),
        stackUse_eq_zero_of_sp e _ (fun ev hev => by
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | ht
          · simp [hEvF1]
          · simp [hEvF2]
          · exact hTailLow ev ht)])
    have hStp : (project e f evs).steps =
        (match a.preset with | .mainnet => 16 | .minimal => 12) := by
      rw [project_steps, List.length_append, List.length_cons, List.length_cons,
        hPreLen, hTailLen]
      cases a.preset <;> decide
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := hguar_result
        writes := fun p hp => by
          rw [hWrs] at hp
          simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, _⟩ <;>
            exact Or.inl (Or.inl (within_of_add hfit_res hj))
        reads := fun p hp => by
          rw [hRds] at hp
          simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
          · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
          · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
        unchanged := fun p hnw _ _ => haft_unchanged p (fun hw => hnw (Or.inl hw))
        rollback := fun hne => absurd hst hne
        noFailedEffects := fun hne => absurd hst hne
        calls := fun c hc => by rw [hCls] at hc; cases hc
        stack := hStk
        steps := by rw [hStp]; dsimp only [stepBound]; cases a.preset <;> decide
        effects := rfl }
    refine ⟨f, evs, hWalk, hguar, hRet, ?_, ?_, hCls, rfl, ?_⟩
    · rw [hRds]; simp [hge]
    · rw [hWrs]; simp [hge]
    · rw [hStp]; simp [hge]
  · -- Branch 2 & 3: builder_index < builders.count
    have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
    have hPcCont : sMid.pc = e.base + BitVec.ofNat 64 (4 * (midBase a.preset)) := by
      rw [hMidPc]; simp [hge, midBase]
    have hmul_bound : builderMemBytes * builderIndexVal m a + builderMemBytes ≤
        builderMemBytes * buildersCount m a := by
      calc builderMemBytes * builderIndexVal m a + builderMemBytes
          = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
        _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
    -- (midBase a.preset) + 0: mov x10, #0x60
    have fM0 : e.prog.fetchMem sMid.mem sMid.pc = some iMov60 := by
      rw [hPcCont, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) (midBase a.preset)
        (by dsimp only [midBase]; rw [presetWords_size]; cases a.preset <;> decide)]
      dsimp only [midBase]
      cases a.preset with
      | mainnet => exact dec_m12
      | minimal => exact dec_n8
    obtain ⟨sA, hsA⟩ : ∃ sA, sA = e.prog.evalInst iMov60 sMid := ⟨_, rfl⟩
    have hstA := step_movz e.prog sMid 10#5 (by decide) 0x60#16
    rw [← hsA] at hstA
    obtain ⟨hsA_pc0, hsA_mem0, hsA_run0, hsA_sp0, _, hsA_x10, hsA_regs⟩ := hstA
    have hsA_pc : sA.pc = e.base + BitVec.ofNat 64 (4 * ((midBase a.preset) + 1)) := by
      rw [hsA_pc0, hPcCont]; exact pc_step e.base (midBase a.preset)
    have hsA_mem : sA.mem = sMid.mem := hsA_mem0
    have hsA_run : sA.status = .Running := hsA_run0.trans hMidRun
    have hsA_sp : sA.sp = e.state.sp := hsA_sp0.trans hMidSp
    have hsA_x1 : sA.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hsA_regs 1#5 (by decide), hMidX1]
    have hsA_x9 : sA.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hsA_regs 9#5 (by decide), hMidX9]
    -- (midBase a.preset) + 1: madd x9, x1, x10, x9
    have fM1 : e.prog.fetchMem sA.mem sA.pc = some iMadd := by
      rw [hsA_pc, hsA_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) ((midBase a.preset) + 1)
        (by dsimp only [midBase]; rw [presetWords_size]; cases a.preset <;> decide)]
      dsimp only [midBase]
      cases a.preset with
      | mainnet => exact dec_m13
      | minimal => exact dec_n9
    obtain ⟨sB, hsB⟩ : ∃ sB, sB = e.prog.evalInst iMadd sA := ⟨_, rfl⟩
    have hstB := step_madd e.prog sA 9#5 1#5 10#5 9#5 (by decide)
    rw [← hsB] at hstB
    obtain ⟨hsB_pc0, hsB_mem0, hsB_run0, hsB_sp0, _, hsB_x9_raw, hsB_regs⟩ := hstB
    have hsB_pc : sB.pc = e.base + BitVec.ofNat 64 (4 * ((midBase a.preset) + 2)) := by
      rw [hsB_pc0, hsA_pc]; exact pc_step e.base ((midBase a.preset) + 1)
    have hsB_mem : sB.mem = sMid.mem := hsB_mem0.trans hsA_mem
    have hsB_run : sB.status = .Running := hsB_run0.trans hsA_run
    have hsB_sp : sB.sp = e.state.sp := hsB_sp0.trans hsA_sp
    have hsB_x9 : sB.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hsB_x9_raw, hsA_x9, hsA_x1, hsA_x10]
      dsimp only [addr, Lantern.Reference.addr, builderAddr]
      rw [show ((0x60#16 : BitVec 16).setWidth 64) = BitVec.ofNat 64 builderMemBytes from rfl]
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm (builderIndexVal m a) builderMemBytes]
    have hsB_x0 : sB.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hsB_regs 0#5 (by decide), hsA_regs 0#5 (by decide), hMidX0]
    have hCanR_slot : sB.mem.canRead (addr (a.state + stateSlotOffset)) 8 = true := by
      rw [hsB_mem, hMidMem]
      exact canRead8_write64_of_within e.state.mem a.result a.state (beaconStateMinBytes a.preset)
        stateSlotOffset 0#64 hfit_st (state_slot_offset_fits a.preset)
        fun p hp => hadm.readPerm p (Or.inl hp)
    -- (midBase a.preset) + 2: ldr x10, [x0, #0x30]
    have fM2 : e.prog.fetchMem sB.mem sB.pc = some iLdrSlot := by
      rw [hsB_pc, hsB_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) ((midBase a.preset) + 2)
        (by dsimp only [midBase]; rw [presetWords_size]; cases a.preset <;> decide)]
      dsimp only [midBase]
      cases a.preset with
      | mainnet => exact dec_m14
      | minimal => exact dec_n10
    obtain ⟨sC, hsC⟩ : ∃ sC, sC = e.prog.evalInst iLdrSlot sB := ⟨_, rfl⟩
    have hC_ea : sB.readReg64 (.gpr 0#5) + 0x30#64 = addr (a.state + stateSlotOffset) := by
      rw [hsB_x0, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 stateSlotOffset from rfl]
      exact addr_add_nat _ _ (by unfold Fits at hfit_st; have := state_slot_offset_fits a.preset; omega)
    have hstC := step_ldr_off e.prog sB 10#5 0#5 (by decide) 0x30#64 (addr (a.state + stateSlotOffset))
      hC_ea hCanR_slot
    rw [← hsC] at hstC
    obtain ⟨hsC_pc0, hsC_mem0, hsC_run0, hsC_sp0, _, hsC_x10_raw, hsC_regs⟩ := hstC
    have hsC_pc : sC.pc = e.base + BitVec.ofNat 64 (4 * ((midBase a.preset) + 3)) := by
      rw [hsC_pc0, hsB_pc]; exact pc_step e.base ((midBase a.preset) + 2)
    have hsC_mem : sC.mem = sMid.mem := hsC_mem0.trans hsB_mem
    have hsC_run : sC.status = .Running := hsC_run0.trans hsB_run
    have hsC_sp : sC.sp = e.state.sp := hsC_sp0.trans hsB_sp
    have hsC_x10 : sC.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (stateSlot m a) := by
      rw [hsC_x10_raw, hsB_mem, hMidMem,
        read64_write64_apart e.state.mem a.result a.state (beaconStateMinBytes a.preset)
          stateSlotOffset 0#64 hfit_res hfit_st (state_slot_offset_fits a.preset) hap_res_st]
      exact read64_eq_u64At e.state.mem m hadm.memory (a.state + stateSlotOffset)
    -- (midBase a.preset) + 3: lsr x10, x10, #log2SlotsPerEpoch
    have fM3 : e.prog.fetchMem sC.mem sC.pc = some (iLsr (log2SlotsPerEpoch a.preset)) := by
      rw [hsC_pc, hsC_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) ((midBase a.preset) + 3)
        (by dsimp only [midBase]; rw [presetWords_size]; cases a.preset <;> decide)]
      dsimp only [midBase]
      cases a.preset with
      | mainnet => exact dec_m15
      | minimal => exact dec_n11
    obtain ⟨sD, hsD⟩ : ∃ sD, sD = e.prog.evalInst (iLsr (log2SlotsPerEpoch a.preset)) sC := ⟨_, rfl⟩
    have hstD := step_ubfm_lsr e.prog sC 10#5 10#5 (by decide) (log2SlotsPerEpoch a.preset)
    rw [← hsD] at hstD
    obtain ⟨hsD_pc0, hsD_mem0, hsD_run0, hsD_sp0, _, hsD_x10_raw, hsD_regs⟩ := hstD
    have hsD_pc : sD.pc = e.base + BitVec.ofNat 64 (4 * ((midBase a.preset) + 4)) := by
      rw [hsD_pc0, hsC_pc]; exact pc_step e.base ((midBase a.preset) + 3)
    have hsD_mem : sD.mem = sMid.mem := hsD_mem0.trans hsC_mem
    have hsD_run : sD.status = .Running := hsD_run0.trans hsC_run
    have hsD_sp : sD.sp = e.state.sp := hsD_sp0.trans hsC_sp
    have hsD_x10 : sD.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hsD_x10_raw, hsC_x10]
      have hmod64 : log2SlotsPerEpoch a.preset % 64 = log2SlotsPerEpoch a.preset := by
        cases a.preset <;> decide
      rw [hmod64]
      apply BitVec.eq_of_toNat_eq
      have hslot_lt : stateSlot m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currentEpoch_lt m a), ← currentEpoch_eq_shiftRight]
    have hsD_x4 : sD.readReg64 (.gpr 4#5) = addr a.config := by
      rw [hsD_regs 4#5 (by decide), hsC_regs 4#5 (by decide), hsB_regs 4#5 (by decide),
        hsA_regs 4#5 (by decide), hMidX4]
    have hCanR_cfg : sD.mem.canRead (addr (a.config + configMinBuilderWithdrawabilityDelayOffset)) 8 = true := by
      rw [hsD_mem, hMidMem]
      exact canRead8_write64_of_within e.state.mem a.result a.config CONFIG_SIZE
        configMinBuilderWithdrawabilityDelayOffset 0#64 hfit_cfg config_delay_offset_fits
        fun p hp => hadm.readPerm p (Or.inr (Or.inr (Or.inr hp)))
    -- (midBase a.preset) + 4: ldr x11, [x4, #0x520]
    have fM4 : e.prog.fetchMem sD.mem sD.pc = some iLdrDelay := by
      rw [hsD_pc, hsD_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) ((midBase a.preset) + 4)
        (by dsimp only [midBase]; rw [presetWords_size]; cases a.preset <;> decide)]
      dsimp only [midBase]
      cases a.preset with
      | mainnet => exact dec_m16
      | minimal => exact dec_n12
    obtain ⟨sE, hsE⟩ : ∃ sE, sE = e.prog.evalInst iLdrDelay sD := ⟨_, rfl⟩
    have hE_ea : sD.readReg64 (.gpr 4#5) + 0x520#64 = addr (a.config + configMinBuilderWithdrawabilityDelayOffset) := by
      rw [hsD_x4, show (0x520#64 : BitVec 64) = BitVec.ofNat 64 configMinBuilderWithdrawabilityDelayOffset from rfl]
      exact addr_add_nat _ _ (by unfold Fits at hfit_cfg; have := config_delay_offset_fits; omega)
    have hstE := step_ldr_off e.prog sD 11#5 4#5 (by decide) 0x520#64
      (addr (a.config + configMinBuilderWithdrawabilityDelayOffset)) hE_ea hCanR_cfg
    rw [← hsE] at hstE
    obtain ⟨hsE_pc0, hsE_mem0, hsE_run0, hsE_sp0, _, hsE_x11_raw, hsE_regs⟩ := hstE
    have hsE_pc : sE.pc = e.base + BitVec.ofNat 64 (4 * ((midBase a.preset) + 5)) := by
      rw [hsE_pc0, hsD_pc]; exact pc_step e.base ((midBase a.preset) + 4)
    have hsE_mem : sE.mem = sMid.mem := hsE_mem0.trans hsD_mem
    have hsE_run : sE.status = .Running := hsE_run0.trans hsD_run
    have hsE_sp : sE.sp = e.state.sp := hsE_sp0.trans hsD_sp
    have hsE_x11 : sE.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (minBuilderWithdrawabilityDelay m a) := by
      rw [hsE_x11_raw, hsD_mem, hMidMem,
        read64_write64_apart e.state.mem a.result a.config CONFIG_SIZE
          configMinBuilderWithdrawabilityDelayOffset 0#64 hfit_res hfit_cfg config_delay_offset_fits hap_res_cfg]
      exact read64_eq_u64At e.state.mem m hadm.memory (a.config + configMinBuilderWithdrawabilityDelayOffset)
    have hsE_x10 : sE.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hsE_regs 10#5 (by decide), hsD_x10]
    -- (midBase a.preset) + 5: adds x10, x10, x11
    have fM5 : e.prog.fetchMem sE.mem sE.pc = some iAdds := by
      rw [hsE_pc, hsE_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) ((midBase a.preset) + 5)
        (by dsimp only [midBase]; rw [presetWords_size]; cases a.preset <;> decide)]
      dsimp only [midBase]
      cases a.preset with
      | mainnet => exact dec_m17
      | minimal => exact dec_n13
    obtain ⟨sF, hsF⟩ : ∃ sF, sF = e.prog.evalInst iAdds sE := ⟨_, rfl⟩
    have hstF := step_adds e.prog sE 10#5 10#5 11#5 (by decide)
    rw [← hsF] at hstF
    obtain ⟨hsF_pc0, hsF_mem0, hsF_run0, hsF_sp0, hsF_x10_raw, hsF_c_raw, hsF_regs⟩ := hstF
    have hsF_pc : sF.pc = e.base + BitVec.ofNat 64 (4 * ((midBase a.preset) + 6)) := by
      rw [hsF_pc0, hsE_pc]; exact pc_step e.base ((midBase a.preset) + 5)
    have hsF_mem : sF.mem = sMid.mem := hsF_mem0.trans hsE_mem
    have hsF_run : sF.status = .Running := hsF_run0.trans hsE_run
    have hsF_sp : sF.sp = e.state.sp := hsF_sp0.trans hsE_sp
    have hsF_x10 : sF.readReg64 (.gpr 10#5) =
        BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
      rw [hsF_x10_raw, hsE_x10, hsE_x11, ← BitVec.ofNat_add]
    have hsF_c : sF.pstate.c =
        decide (2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
      have hdelay_lt : minBuilderWithdrawabilityDelay m a < 2 ^ 64 := InitiateBuilderExit.u64At_lt m _
      simp only [hsF_c_raw, hsE_x10, hsE_x11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currentEpoch_lt m a),
        Nat.mod_eq_of_lt hdelay_lt]
    -- (midBase a.preset) + 6: b.hs ov
    have fM6 : e.prog.fetchMem sF.mem sF.pc = some iBhsOv := by
      rw [hsF_pc, hsF_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) ((midBase a.preset) + 6)
        (by dsimp only [midBase]; rw [presetWords_size]; cases a.preset <;> decide)]
      dsimp only [midBase]
      cases a.preset with
      | mainnet => exact dec_m18
      | minimal => exact dec_n14
    obtain ⟨sG, hsG⟩ : ∃ sG, sG = e.prog.evalInst iBhsOv sF := ⟨_, rfl⟩
    have hstG := step_bcond_cs e.prog sF 0x10#64
    rw [← hsG] at hstG
    obtain ⟨hsG_pc0, hsG_mem0, hsG_run0, hsG_sp0, _, hsG_regs⟩ := hstG
    have hG_x3 : sG.readReg64 (.gpr 3#5) = addr a.result := by
      rw [hsG_regs 3#5, hsF_regs 3#5 (by decide), hsE_regs 3#5 (by decide), hsD_regs 3#5 (by decide),
        hsC_regs 3#5 (by decide), hsB_regs 3#5 (by decide), hsA_regs 3#5 (by decide), hMidX3]
    have hG_x9 : sG.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hsG_regs 9#5, hsF_regs 9#5 (by decide), hsE_regs 9#5 (by decide), hsD_regs 9#5 (by decide),
        hsC_regs 9#5 (by decide), hsB_x9]
    have hG_x10 : sG.readReg64 (.gpr 10#5) =
        BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
      rw [hsG_regs 10#5, hsF_x10]
    have hG_x30 : sG.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      dsimp only [argReg]
      rw [hsG_regs 30#5, hsF_regs 30#5 (by decide), hsE_regs 30#5 (by decide), hsD_regs 30#5 (by decide),
        hsC_regs 30#5 (by decide), hsB_regs 30#5 (by decide), hsA_regs 30#5 (by decide)]
      simpa [argReg] using hMidX30
    have hG_other : ∀ k, 18 ≤ k → k ≤ 29 → sG.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      dsimp only [argReg]
      rw [hsG_regs _, hsF_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hsE_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hsD_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hsC_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hsB_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        hsA_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega),
        ]; simpa [argReg] using hMidOther k hk1 hk2
    have hMidToG : ∀ evsRest f, DWalk e.prog e.mkEvent 0 sG f evsRest →
        DWalk e.prog e.mkEvent 0 sMid f
          ([e.mkEvent iMov60 sMid, e.mkEvent iMadd sA, e.mkEvent iLdrSlot sB,
            e.mkEvent (iLsr (log2SlotsPerEpoch a.preset)) sC, e.mkEvent iLdrDelay sD,
            e.mkEvent iAdds sE, e.mkEvent iBhsOv sF] ++ evsRest) := by
      intro evsRest f hrest
      refine dwalk_step_nc hMidRun fM0 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsA]; refine dwalk_step_nc hsA_run fM1 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsB]; refine dwalk_step_nc hsB_run fM2 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsC]; refine dwalk_step_nc hsC_run fM3 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsD]; refine dwalk_step_nc hsD_run fM4 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsE]; refine dwalk_step_nc hsE_run fM5 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsF]; refine dwalk_step_nc hsF_run fM6 (by simp [isCall]) (by simp [isReturn]) ?_
      rw [← hsG]; exact hrest
    have hEvA : e.mkEvent iMov60 sMid = ⟨sMid.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hMidSp]
    have hEvB : e.mkEvent iMadd sA = ⟨sA.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hsA_sp]
    have hEvC : e.mkEvent iLdrSlot sB = ⟨sB.pc, e.state.sp, [⟨false, addr (a.state + stateSlotOffset), 8⟩], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, hsB_sp, hC_ea]
    have hEvD : e.mkEvent (iLsr (log2SlotsPerEpoch a.preset)) sC = ⟨sC.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hsC_sp]
    have hEvE : e.mkEvent iLdrDelay sD = ⟨sD.pc, e.state.sp, [⟨false, addr (a.config + configMinBuilderWithdrawabilityDelayOffset), 8⟩], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, hsD_sp, hE_ea]
    have hEvF : e.mkEvent iAdds sE = ⟨sE.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hsE_sp]
    have hEvG : e.mkEvent iBhsOv sF = ⟨sF.pc, e.state.sp, [], none⟩ := by
      rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hsF_sp]
    have hG_run : sG.status = .Running := hsG_run0.trans hsF_run
    have hG_sp : sG.sp = e.state.sp := hsG_sp0.trans hsF_sp
    have hG_mem : sG.mem = sMid.mem := hsG_mem0.trans hsF_mem
    have htailBase_eq : (midBase a.preset) + 7 = tailBase a.preset := by
      cases a.preset <;> rfl
    by_cases hov : 2 ^ 64 ≤ currentEpoch m a + minBuilderWithdrawabilityDelay m a
    · -- Branch 2: overflow -> INVALID_OVERFLOW
      have hPcOv : sG.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 3)) := by
        rw [hsG_pc0, hsF_c]; simp only [hov, decide_true, ↓reduceIte, hsF_pc]
        rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) from rfl, pc_jump,
          show (midBase a.preset) + 6 + 4 = tailBase a.preset + 3 by dsimp only [midBase, tailBase]; cases a.preset <;> decide]
      -- tailBase + 3: mov x9, #4
      have fT3 : e.prog.fetchMem sG.mem sG.pc = some (iMovErr 4#16) := by
        rw [hPcOv, hG_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) (tailBase a.preset + 3)
          (by rw [presetWords_size]; cases a.preset <;> decide)]
        exact dec_t3 a.preset
      obtain ⟨sO1, hsO1⟩ : ∃ sO1, sO1 = e.prog.evalInst (iMovErr 4#16) sG := ⟨_, rfl⟩
      have hstO1 := step_movz e.prog sG 9#5 (by decide) 4#16
      rw [← hsO1] at hstO1
      obtain ⟨hsO1_pc0, hsO1_mem0, hsO1_run0, hsO1_sp0, _, hsO1_x9, hsO1_regs⟩ := hstO1
      have hsO1_pc : sO1.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 4)) := by
        rw [hsO1_pc0, hPcOv]; exact pc_step e.base (tailBase a.preset + 3)
      have hsO1_mem : sO1.mem = sMid.mem := hsO1_mem0.trans hG_mem
      have hsO1_run : sO1.status = .Running := hsO1_run0.trans hG_run
      have hsO1_sp : sO1.sp = e.state.sp := hsO1_sp0.trans hG_sp
      have hsO1_x3 : sO1.readReg64 (.gpr 3#5) = addr a.result := by
        rw [hsO1_regs 3#5 (by decide), hG_x3]
      -- tailBase + 4: str x9, [x3]
      have fT4 : e.prog.fetchMem sO1.mem sO1.pc = some iStrResX9 := by
        rw [hsO1_pc, hsO1_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) (tailBase a.preset + 4)
          (by rw [presetWords_size]; cases a.preset <;> decide)]
        exact dec_t4 a.preset
      obtain ⟨sO2, hsO2⟩ : ∃ sO2, sO2 = e.prog.evalInst iStrResX9 sO1 := ⟨_, rfl⟩
      have hstO2 := step_str_off e.prog sO1 9#5 3#5 0#64 (addr a.result) ((4#16 : BitVec 16).setWidth 64)
        (by rw [hsO1_x3, BitVec.add_zero]) hsO1_x9 (by rw [hsO1_mem]; exact hCanW_res_mid)
      rw [← hsO2] at hstO2
      obtain ⟨hsO2_pc0, hsO2_mem0, hsO2_run0, hsO2_sp0, _, hsO2_regs⟩ := hstO2
      have hsO2_pc : sO2.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 5)) := by
        rw [hsO2_pc0, hsO1_pc]; exact pc_step e.base (tailBase a.preset + 4)
      have hsO2_mem : sO2.mem = (e.state.mem.write64 (addr a.result) 0#64).write64 (addr a.result) 4#64 := by
        rw [hsO2_mem0, hsO1_mem, hMidMem]; rfl
      have hsO2_run : sO2.status = .Running := hsO2_run0.trans hsO1_run
      have hsO2_sp : sO2.sp = e.state.sp := hsO2_sp0.trans hsO1_sp
      have hLoadedO2 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded sO2.mem := by
        rw [hsO2_mem, ← hMidMem]
        apply @codeLoaded_write64_outside _ e.base _ e.textBytes hLoadedMid rfl
          (by rw [ofWords_code_length, Array.length_toList, ← hText]) a.result 4#64 hfit_res fun p hp himg => ?_
        exact hadm.dataApart p (Or.inl hp) himg
      obtain ⟨tailEvs, f, hTailWalk, hTailLen, hf_x0, hf_mem, hRet, hTailLow, hTailRds, hTailWrs, hTailCls⟩ :=
        ret_tail_exec e (presetWords a.preset) (tailBase a.preset + 5)
          (by rw [presetWords_size]; cases a.preset <;> decide)
          (dec_t5 a.preset) (dec_t6 a.preset) hProg hMkEv sO2 hsO2_run hsO2_pc hsO2_sp
          (by dsimp only [argReg]; rw [hsO2_regs 30#5, hsO1_regs 30#5 (by decide)]; simpa [argReg] using hG_x30)
          (fun k hk1 hk2 => by rw [show argReg k = .gpr (BitVec.ofNat 5 k) from rfl, hsO2_regs _, hsO1_regs _ (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; simp at this; omega)]; simpa [argReg] using hG_other k hk1 hk2)
          hLoadedO2
      have hGToEnd : DWalk e.prog e.mkEvent 0 sG f
          (e.mkEvent (iMovErr 4#16) sG :: e.mkEvent iStrResX9 sO1 :: tailEvs) := by
        refine dwalk_step_nc hG_run fT3 (by simp [isCall]) (by simp [isReturn]) ?_
        rw [← hsO1]
        refine dwalk_step_nc hsO1_run fT4 (by simp [isCall]) (by simp [isReturn]) ?_
        rw [← hsO2]; exact hTailWalk
      have hWalk : DWalk e.prog e.mkEvent 0 e.state f
          (preEvs ++ ([e.mkEvent iMov60 sMid, e.mkEvent iMadd sA, e.mkEvent iLdrSlot sB,
            e.mkEvent (iLsr (log2SlotsPerEpoch a.preset)) sC, e.mkEvent iLdrDelay sD,
            e.mkEvent iAdds sE, e.mkEvent iBhsOv sF] ++
            (e.mkEvent (iMovErr 4#16) sG :: e.mkEvent iStrResX9 sO1 :: tailEvs))) :=
        hPreWalk _ f (hMidToG _ f hGToEnd)
      have hEvO1 : e.mkEvent (iMovErr 4#16) sG = ⟨sG.pc, e.state.sp, [], none⟩ := by
        rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, hG_sp]
      have hEvO2 : e.mkEvent iStrResX9 sO1 = ⟨sO1.pc, e.state.sp, [⟨true, addr a.result, 8⟩], none⟩ := by
        rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, hsO1_sp, hsO1_x3]
      let midEvs := [e.mkEvent iMov60 sMid, e.mkEvent iMadd sA, e.mkEvent iLdrSlot sB,
        e.mkEvent (iLsr (log2SlotsPerEpoch a.preset)) sC, e.mkEvent iLdrDelay sD,
        e.mkEvent iAdds sE, e.mkEvent iBhsOv sF]
      let endEvs := e.mkEvent (iMovErr 4#16) sG :: e.mkEvent iStrResX9 sO1 :: tailEvs
      let evs := preEvs ++ (midEvs ++ endEvs)
      have hf_mem' : f.mem = (e.state.mem.write64 (addr a.result) 0#64).write64 (addr a.result) 4#64 :=
        hf_mem.trans hsO2_mem
      have hst : (project e f evs).status = Status.OK := by rw [project_status, hf_x0]; rfl
      have haft_unchanged : ∀ p, ¬Within a.result 8 p → (project e f evs).after p = m p := by
        intro p hnr
        rw [project_after, hf_mem']
        dsimp only
        rw [read8_write64_outside _ a.result hfit_res 4#64 p hnr,
          read8_write64_outside _ a.result hfit_res 0#64 p hnr, hadm.memory p]
      have haft_res : HoldsU64 (project e f evs).after a.result Status.INVALID_OVERFLOW := by
        refine ⟨by decide, ?_⟩
        rw [project_after, hf_mem', readLE_write64 _ a.result 4#64 hfit_res]; decide
      have hguar_result : spec.result m a (project e f evs).status (project e f evs).after := by
        rw [spec_result_eq_overflow hlt hov]
        refine ⟨hst, haft_res, ?_, ?_⟩
        · intro i hi
          apply haft_unchanged
          have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
          intro hw; unfold Within addr at hw
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
          rcases hap_res_st with h | h <;> omega
        · intro i hi
          apply haft_unchanged
          have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
          intro hw; unfold Within addr at hw
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
          rcases hap_res_part with h | h <;> omega
      have hEndEvsEq : endEvs = [e.mkEvent (iMovErr 4#16) sG, e.mkEvent iStrResX9 sO1] ++ tailEvs := rfl
      have hWrs : (project e f evs).writes =
          (((List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j)).filter (pubFilter e) := by
        rw [project_writes, dataBytes_append, hPreWrs, dataBytes_append e true midEvs endEvs]
        have hMidW : dataBytes e true midEvs = [] := by
          simp [midEvs, dataBytes, hEvA, hEvB, hEvC, hEvD, hEvE, hEvF, hEvG]
        rw [hMidW, List.nil_append, hEndEvsEq, dataBytes_append, hTailWrs, List.append_nil]
        simp only [dataBytes]; unfold pubFilter; rw [← List.filter_append]; congr 1
        simp [hEvO1, hEvO2, DataAccess.addresses]
      have hRds : (project e f evs).reads =
          (((List.range 8).map fun j => addr a.builderIndex + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + buildersOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + stateSlotOffset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.config + configMinBuilderWithdrawabilityDelayOffset) + BitVec.ofNat 64 j)).filter
            (pubFilter e) := by
        rw [project_reads, dataBytes_append, hPreRds, dataBytes_append e false midEvs endEvs]
        have hEndR : dataBytes e false endEvs = [] := by
          rw [hEndEvsEq, dataBytes_append, hTailRds]
          simp [dataBytes, hEvO1, hEvO2]
        rw [hEndR, List.append_nil]
        simp only [dataBytes]; unfold pubFilter; rw [← List.filter_append]
        apply congrArg (List.filter _)
        simp [midEvs, hEvA, hEvB, hEvC, hEvD, hEvE, hEvF, hEvG, DataAccess.addresses, List.append_assoc]
      have hCls : (project e f evs).calls = [] := by
        rw [project_calls, calls_append, hPreCls, calls_append e midEvs endEvs]
        have hMidC' : calls e midEvs = [] := calls_eq_nil_of_all e _ fun ev hev => by
          simp only [midEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hEvA, hEvB, hEvC, hEvD, hEvE, hEvF, hEvG]
        have hEndC : calls e endEvs = [] := by
          rw [hEndEvsEq, calls_append, hTailCls]
          simp [calls, hEvO1, hEvO2]
        rw [hMidC', hEndC]; rfl
      have hStk : (project e f evs).stack ≤ spec.stackBound .arm64 m a := by
        exact guarantees_stack_of_eq (by
          rw [stackUse_append e preEvs _ (stackUse_eq_zero_of_sp e preEvs hPreLow),
            stackUse_append e midEvs _ (stackUse_eq_zero_of_sp e midEvs (fun ev hev => by
              simp only [midEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [hEvA, hEvB, hEvC, hEvD, hEvE, hEvF, hEvG])),
            stackUse_eq_zero_of_sp e endEvs (fun ev hev => by
              simp only [endEvs, List.mem_cons] at hev
              rcases hev with rfl | rfl | ht
              · rw [hEvO1]
              · rw [hEvO2]
              · exact hTailLow ev ht)])
      have hStp : (project e f evs).steps =
          (match a.preset with | .mainnet => 23 | .minimal => 19) := by
        rw [project_steps, List.length_append, List.length_append, hPreLen]
        have hMidLen : midEvs.length = 7 := rfl
        have hEndLen : endEvs.length = 4 := by dsimp only [endEvs]; simp [hTailLen]
        rw [hMidLen, hEndLen]
        cases a.preset <;> decide
      have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
        { result := hguar_result
          writes := fun p hp => by
            rw [hWrs] at hp
            simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, _⟩ <;>
              exact Or.inl (Or.inl (within_of_add hfit_res hj))
          reads := fun p hp => by
            rw [hRds] at hp
            simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
            · exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
            · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
            · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
            · exact Or.inl (Or.inl (within_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset) j hj))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (within_config_field a hfit_cfg j hj))))
          unchanged := fun p hnw _ _ => haft_unchanged p (fun hw => hnw (Or.inl hw))
          rollback := fun hne => absurd hst hne
          noFailedEffects := fun hne => absurd hst hne
          calls := fun c hc => by rw [hCls] at hc; cases hc
          stack := hStk
          steps := by rw [hStp]; dsimp only [stepBound]; cases a.preset <;> decide
          effects := rfl }
      refine ⟨f, evs, hWalk, hguar, hRet, ?_, ?_, hCls, rfl, ?_⟩
      · rw [hRds]; simp [hge]
      · rw [hWrs]; simp [hge, hov]
      · rw [hStp]; simp [hge, hov]
    · -- Branch 3: valid, no overflow -> update withdrawable_epoch
      have hok : currentEpoch m a + minBuilderWithdrawabilityDelay m a < 2 ^ 64 := Nat.lt_of_not_le hov
      have hPcOk : sG.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 0)) := by
        rw [hsG_pc0, hsF_c]; simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte, hsF_pc]
        rw [pc_step e.base ((midBase a.preset) + 6), show (midBase a.preset) + 6 + 1 = tailBase a.preset + 0 by dsimp only [midBase, tailBase]; cases a.preset <;> decide]
      have hwe_fit : Fits (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 := by
        have := hmul_bound; have : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
        unfold builderAddr Fits at *; omega
      have hwe_ea : sG.readReg64 (.gpr 9#5) + 0x58#64 =
          addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) := by
        rw [hG_x9, show (0x58#64 : BitVec 64) = BitVec.ofNat 64 builderWithdrawableEpochOffset from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hwe_fit; omega)
      have hCanW_we' : sG.mem.canWrite (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) 8 = true := by
        rw [hG_mem, hMidMem]
        exact canWrite8_write64_of_within_gen e.state.mem a.result
          (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 0#64
          (fun p hp => hadm.writePerm p (Or.inr ⟨hlt, hp⟩)) hwe_fit
      -- tailBase + 0: str x10, [x9, #0x58]
      have fT0 : e.prog.fetchMem sG.mem sG.pc = some iStrWe := by
        rw [hPcOk, hG_mem, fetch_at e a.preset sMid.mem hProg (hProg ▸ hLoadedMid) (tailBase a.preset + 0)
          (by rw [presetWords_size]; cases a.preset <;> decide)]
        exact dec_t0 a.preset
      obtain ⟨sK1, hsK1⟩ : ∃ sK1, sK1 = e.prog.evalInst iStrWe sG := ⟨_, rfl⟩
      let wVal := BitVec.ofNat 64 (currentEpoch m a + minBuilderWithdrawabilityDelay m a)
      have hstK1 := step_str_off e.prog sG 10#5 9#5 0x58#64
        (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) wVal
        hwe_ea hG_x10 hCanW_we'
      rw [← hsK1] at hstK1
      obtain ⟨hsK1_pc0, hsK1_mem0, hsK1_run0, hsK1_sp0, _, hsK1_regs⟩ := hstK1
      have hsK1_pc : sK1.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 1)) := by
        rw [hsK1_pc0, hPcOk]; exact pc_step e.base (tailBase a.preset + 0)
      have hsK1_mem : sK1.mem = (e.state.mem.write64 (addr a.result) 0#64).write64
          (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) wVal := by
        rw [hsK1_mem0, hG_mem, hMidMem]
      have hsK1_run : sK1.status = .Running := hsK1_run0.trans hG_run
      have hsK1_sp : sK1.sp = e.state.sp := hsK1_sp0.trans hG_sp
      have hLoadedK1 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded sK1.mem := by
        rw [hsK1_mem, ← hMidMem]
        apply @codeLoaded_write64_outside _ e.base _ e.textBytes hLoadedMid rfl
          (by rw [ofWords_code_length, Array.length_toList, ← hText]) _ wVal hwe_fit fun p hp himg => ?_
        exact hadm.dataApart p (Or.inr ⟨hlt, hp⟩) himg
      obtain ⟨tailEvs, f, hTailWalk, hTailLen, hf_x0, hf_mem, hRet, hTailLow, hTailRds, hTailWrs, hTailCls⟩ :=
        ret_tail_exec e (presetWords a.preset) (tailBase a.preset + 1)
          (by rw [presetWords_size]; cases a.preset <;> decide)
          (dec_t1 a.preset) (dec_t2 a.preset) hProg hMkEv sK1 hsK1_run hsK1_pc hsK1_sp
          (by dsimp only [argReg]; rw [hsK1_regs 30#5]; simpa [argReg] using hG_x30)
          (fun k hk1 hk2 => by rw [show argReg k = .gpr (BitVec.ofNat 5 k) from rfl, hsK1_regs _]; simpa [argReg] using hG_other k hk1 hk2)
          hLoadedK1
      have hGToEnd : DWalk e.prog e.mkEvent 0 sG f (e.mkEvent iStrWe sG :: tailEvs) := by
        refine dwalk_step_nc hG_run fT0 (by simp [isCall]) (by simp [isReturn]) ?_
        rw [← hsK1]; exact hTailWalk
      have hWalk : DWalk e.prog e.mkEvent 0 e.state f
          (preEvs ++ ([e.mkEvent iMov60 sMid, e.mkEvent iMadd sA, e.mkEvent iLdrSlot sB,
            e.mkEvent (iLsr (log2SlotsPerEpoch a.preset)) sC, e.mkEvent iLdrDelay sD,
            e.mkEvent iAdds sE, e.mkEvent iBhsOv sF] ++ (e.mkEvent iStrWe sG :: tailEvs))) :=
        hPreWalk _ f (hMidToG _ f hGToEnd)
      have hEvK1 : e.mkEvent iStrWe sG =
          ⟨sG.pc, e.state.sp, [⟨true, addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset), 8⟩], none⟩ := by
        rw [mkEv_noncall_acc e hMkEv]; simp [dataAccesses, evalAddrMode, hG_sp, hwe_ea]
      let midEvs := [e.mkEvent iMov60 sMid, e.mkEvent iMadd sA, e.mkEvent iLdrSlot sB,
        e.mkEvent (iLsr (log2SlotsPerEpoch a.preset)) sC, e.mkEvent iLdrDelay sD,
        e.mkEvent iAdds sE, e.mkEvent iBhsOv sF]
      let endEvs := e.mkEvent iStrWe sG :: tailEvs
      let evs := preEvs ++ (midEvs ++ endEvs)
      have hf_mem' : f.mem = (e.state.mem.write64 (addr a.result) 0#64).write64
          (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) wVal :=
        hf_mem.trans hsK1_mem
      have hst : (project e f evs).status = Status.OK := by rw [project_status, hf_x0]; rfl
      have haft_unchanged : ∀ p, ¬Within a.result 8 p →
          ¬Within (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 p →
          (project e f evs).after p = m p := by
        intro p hnr hnw
        rw [project_after, hf_mem']
        dsimp only
        rw [read8_write64_outside _ _ hwe_fit wVal p hnw,
          read8_write64_outside _ a.result hfit_res 0#64 p hnr, hadm.memory p]
      have haft_res : HoldsU64 (project e f evs).after a.result validResult := by
        refine ⟨by decide, ?_⟩
        have hagree : ∀ j < 8,
            ((project e f evs).after (addr (a.result + j))) =
              ((e.state.mem.write64 (addr a.result) 0#64).read8 (addr (a.result + j))) := by
          intro j hj
          have h1 : a.result + j < 2 ^ 64 := by unfold Fits at hfit_res; omega
          have hnw : ¬Within (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8
              (addr (a.result + j)) := by
            intro hw; unfold Within addr at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            have := hmul_bound; have : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
            unfold builderAddr at hw
            rcases hap_res_part with h | h <;> omega
          rw [project_after, hf_mem']
          dsimp only
          rw [read8_write64_outside _ _ hwe_fit wVal _ hnw]
        have hle : u64At (project e f evs).after a.result =
            u64At (fun p => (e.state.mem.write64 (addr a.result) 0#64).read8 p) a.result := by
          apply u64At_eq_of_agree
          intro j hj
          have h1 : a.result + j < 2 ^ 64 := by unfold Fits at hfit_res; omega
          rw [addr_add_nat a.result j h1]
          exact hagree j hj
        change u64At (project e f evs).after a.result = validResult
        rw [hle, readLE_write64 _ a.result 0#64 hfit_res]; decide
      have haft_we : HoldsU64 (project e f evs).after
          (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)
          (currentEpoch m a + minBuilderWithdrawabilityDelay m a) := by
        refine ⟨hok, ?_⟩
        rw [project_after, hf_mem', readLE_write64 _ _ wVal hwe_fit]
        dsimp only [wVal]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok]
      have hguar_result : spec.result m a (project e f evs).status (project e f evs).after := by
        rw [spec_result_eq_ok hlt hok]
        refine ⟨hst, haft_res, haft_we, ?_, ?_⟩
        · intro i hi
          apply haft_unchanged
          · have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
            intro hw; unfold Within addr at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            rcases hap_res_st with h | h <;> omega
          · have h1 : a.state + i < 2 ^ 64 := by unfold Fits at hfit_st; omega
            intro hw; unfold Within addr at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            unfold builderAddr at hw; omega
        · intro i hi hnot
          apply haft_unchanged
          · have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
            intro hw; unfold Within addr at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            rcases hap_res_part with h | h <;> omega
          · have h1 : a.state + buildersPartOffset m a + i < 2 ^ 64 := by unfold Fits at hfit_part; omega
            intro hw; unfold Within addr at hw
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at hw
            unfold builderAddr at hw; omega
      have hEndEvsEq : endEvs = [e.mkEvent iStrWe sG] ++ tailEvs := rfl
      have hWrs : (project e f evs).writes =
          (((List.range 8).map fun j => addr a.result + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) + BitVec.ofNat 64 j)).filter
            (pubFilter e) := by
        rw [project_writes, dataBytes_append, hPreWrs, dataBytes_append e true midEvs endEvs]
        have hMidW : dataBytes e true midEvs = [] := by
          simp [midEvs, dataBytes, hEvA, hEvB, hEvC, hEvD, hEvE, hEvF, hEvG]
        rw [hMidW, List.nil_append, hEndEvsEq, dataBytes_append, hTailWrs, List.append_nil]
        simp only [dataBytes]; unfold pubFilter; rw [← List.filter_append]; congr 1
        simp [hEvK1, DataAccess.addresses]
      have hRds : (project e f evs).reads =
          (((List.range 8).map fun j => addr a.builderIndex + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + buildersOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + stateSlotOffset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.config + configMinBuilderWithdrawabilityDelayOffset) + BitVec.ofNat 64 j)).filter
            (pubFilter e) := by
        rw [project_reads, dataBytes_append, hPreRds, dataBytes_append e false midEvs endEvs]
        have hEndR : dataBytes e false endEvs = [] := by
          rw [hEndEvsEq, dataBytes_append, hTailRds]
          simp [dataBytes, hEvK1]
        rw [hEndR, List.append_nil]
        simp only [dataBytes]; unfold pubFilter; rw [← List.filter_append]
        apply congrArg (List.filter _)
        simp [midEvs, hEvA, hEvB, hEvC, hEvD, hEvE, hEvF, hEvG, DataAccess.addresses, List.append_assoc]
      have hCls : (project e f evs).calls = [] := by
        rw [project_calls, calls_append, hPreCls, calls_append e midEvs endEvs]
        have hMidC' : calls e midEvs = [] := calls_eq_nil_of_all e _ fun ev hev => by
          simp only [midEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hEvA, hEvB, hEvC, hEvD, hEvE, hEvF, hEvG]
        have hEndC : calls e endEvs = [] := by
          rw [hEndEvsEq, calls_append, hTailCls]
          simp [calls, hEvK1]
        rw [hMidC', hEndC]; rfl
      have hMidLow : ∀ ev ∈ midEvs, ev.low = e.state.sp := fun ev hev => by
        simp only [midEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact congrArg Event.low hEvA
        · exact congrArg Event.low hEvB
        · exact congrArg Event.low hEvC
        · exact congrArg Event.low hEvD
        · exact congrArg Event.low hEvE
        · exact congrArg Event.low hEvF
        · exact congrArg Event.low hEvG
      have hEndLow : ∀ ev ∈ endEvs, ev.low = e.state.sp := fun ev hev => by
        simp only [endEvs, List.mem_cons] at hev
        rcases hev with rfl | ht
        · exact congrArg Event.low hEvK1
        · exact hTailLow ev ht
      have hStk : (project e f evs).stack ≤ spec.stackBound .arm64 m a :=
        guarantees_stack_of_eq (by
          rw [show evs = preEvs ++ (midEvs ++ endEvs) from rfl,
            stackUse_append e preEvs _ (stackUse_eq_zero_of_sp e preEvs hPreLow),
            stackUse_append e midEvs _ (stackUse_eq_zero_of_sp e midEvs hMidLow),
            stackUse_eq_zero_of_sp e endEvs hEndLow])
      have hStp : (project e f evs).steps =
          (match a.preset with | .mainnet => 22 | .minimal => 18) := by
        rw [project_steps, List.length_append, List.length_append, hPreLen]
        have hMidLen : midEvs.length = 7 := rfl
        have hEndLen : endEvs.length = 3 := by dsimp only [endEvs]; simp [hTailLen]
        rw [hMidLen, hEndLen]
        cases a.preset <;> decide
      have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
        { result := hguar_result
          writes := fun p hp => by
            rw [hWrs] at hp
            simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, _⟩
            · exact Or.inl (Or.inl (within_of_add hfit_res hj))
            · exact Or.inl (Or.inr ⟨hlt, within_of_add hwe_fit hj⟩)
          reads := fun p hp => by
            rw [hRds] at hp
            simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
            · exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj))))
            · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
            · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
            · exact Or.inl (Or.inl (within_state_field a hfit_st stateSlotOffset (state_slot_offset_fits a.preset) j hj))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (within_config_field a hfit_cfg j hj))))
          unchanged := fun p hnw _ _ =>
            haft_unchanged p (fun hw => hnw (Or.inl hw)) (fun hw => hnw (Or.inr ⟨hlt, hw⟩))
          rollback := fun hne => absurd hst hne
          noFailedEffects := fun hne => absurd hst hne
          calls := fun c hc => by rw [hCls] at hc; cases hc
          stack := hStk
          steps := by rw [hStp]; dsimp only [stepBound]; cases a.preset <;> decide
          effects := rfl }
      refine ⟨f, evs, hWalk, hguar, hRet, ?_, ?_, hCls, rfl, ?_⟩
      · rw [hRds]; simp [hge]
      · rw [hWrs]; simp [hge, hov]
      · rw [hStp]; simp [hge, hov]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨f, evs, hWalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hvm
  refine ⟨⟨f, project e f evs, evs, hWalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hWalk', hproj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk hWalk'
  rw [hproj']
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1⟩, hvm1⟩ ⟨⟨hfix2, hadm2⟩, hvm2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f1', evs1', hWalk1, hguar1, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hvm1
  obtain ⟨f2', evs2', hWalk2, hguar2, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hvm2
  rcases hex1 with ⟨evs1, hw1, hp1⟩
  rcases hex2 with ⟨evs2, hw2, hp2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk1 hw1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk2 hw2
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent1.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent1.2.2.2.2.2.2.1
  have hfit_cfg : Fits a.config CONFIG_SIZE := hent1.2.2.2.2.2.2.2.2.1
  have hagree_field : ∀ off, off + 8 ≤ beaconStateMinBytes a.preset →
      u64At m₁ (a.state + off) = u64At m₂ (a.state + off) := by
    intro off hoff
    exact u64At_eq_of_agree m₁ m₂ (a.state + off) fun j hj =>
      hnonsec _ (Or.inl (within_state_field a hfit_st off hoff j hj)) not_false
  have hcnt_eq : buildersCount m₁ a = buildersCount m₂ a :=
    hagree_field (buildersCountOffset a.preset) (builders_count_offset_fits a.preset)
  have hboff_eq : buildersPartOffset m₁ a = buildersPartOffset m₂ a :=
    hagree_field (buildersOffset a.preset) (builders_offset_fits a.preset)
  have hslot_eq : stateSlot m₁ a = stateSlot m₂ a :=
    hagree_field stateSlotOffset (state_slot_offset_fits a.preset)
  have hepoch_eq : currentEpoch m₁ a = currentEpoch m₂ a := by
    simp only [currentEpoch, hslot_eq]
  have hidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a :=
    u64At_eq_of_agree m₁ m₂ a.builderIndex fun j hj =>
      hnonsec _ (Or.inr (Or.inr (Or.inl (within_of_add hfit_idx hj)))) not_false
  have hdelay_eq : minBuilderWithdrawabilityDelay m₁ a = minBuilderWithdrawabilityDelay m₂ a :=
    u64At_eq_of_agree m₁ m₂ (a.config + configMinBuilderWithdrawabilityDelayOffset) fun j hj =>
      hnonsec _ (Or.inr (Or.inr (Or.inr (within_config_field a hfit_cfg j hj)))) not_false
  have hpf : pubFilter (e₁ : Env) = pubFilter (e₂ : Env) := pubFilter_eq hpub
  rw [hp1, hp2]
  refine ⟨?_, ?_, hcls1.trans hcls2.symm, heff1.trans heff2.symm, ?_⟩
  · rw [hrds1, hrds2, hcnt_eq, hidx_eq, hpf]
  · rw [hwrs1, hwrs2]; simp only [builderAddr]; rw [hcnt_eq, hidx_eq, hepoch_eq, hdelay_eq, hboff_eq, hpf]
  · rw [hstp1, hstp2, hcnt_eq, hidx_eq, hepoch_eq, hdelay_eq]

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x800000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x800000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
         (0x400000 ≤ p.toNat ∧ p.toNat < 0x400008) ∨
         (0x500000 ≤ p.toNat ∧ p.toNat < 0x500788) ∨
         (0x600000 ≤ p.toNat ∧ p.toNat < 0x600008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem : Arm64.Memory :=
  nvBaseMem.write64 (addr (0x100000 + buildersOffset .minimal)) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x400000, 0x500000, 0x600000⟩
  let base : BitVec 64 := 0x800000#64
  let sp : BitVec 64 := 0x900000#64
  let regs : RegFile :=
    ((((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.builderIndex)).write
      2#5 (addr a.config)).write 3#5 (addr a.result)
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
      textBytes := 104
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
    have hlen : nvProg.code.length = 104 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi104 : i < 104 := by rw [hlen] at hi; exact hi
    have haddr : (nvProg.base + BitVec.ofNat 64 i).toNat = 0x800000 + i := by
      change (0x800000#64 + BitVec.ofNat 64 i).toNat = 0x800000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x800000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x800000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x102988) ∨
        (0x400000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x400008) ∨
        (0x500000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x500788) ∨
        (0x600000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x600008)) := by
      rw [haddr]; omega
    have hcell : nvBaseMem.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvBaseMem]; rw [ite_eq_right hnotData]
    change nvBaseMem.read8 _ = nvProg.code[i] ∧ nvBaseMem.perm _ = some Perm.rx ∧ nvBaseMem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  have hLoaded : nvProg.CodeLoaded nvMem := by
    apply @codeLoaded_write64_outside nvProg base nvBaseMem 104 hBaseLoad rfl
      (by simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide))
      (0x100000 + buildersOffset .minimal) (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) (by unfold Fits; decide)
    intro p hp hw
    unfold Within at hp hw
    change 0x800000 ≤ p.toNat ∧ p.toNat < 0x800000 + 104 at hw
    change 0x102978 ≤ p.toNat ∧ p.toNat < 0x102978 + 8 at hp
    omega
  have hpart_val : buildersPartOffset (fun p => nvMem.read8 p) a = beaconStateMinBytes .minimal := by
    unfold buildersPartOffset
    dsimp only [a, nvMem]
    rw [readLE_write64 nvBaseMem (0x100000 + buildersOffset .minimal)
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) (by unfold Fits; decide)]
    decide
  have hcnt_val : buildersCount (fun p => nvMem.read8 p) a = 0 := by
    unfold buildersCount
    have hbase0 : u64At (fun p => nvMem.read8 p) (0x100000 + buildersCountOffset .minimal) =
        u64At (fun p => nvBaseMem.read8 p) (0x100000 + buildersCountOffset .minimal) := by
      apply u64At_eq_of_agree
      intro j hj
      have hnw : ¬Within (0x100000 + buildersOffset .minimal) 8
          (addr (0x100000 + buildersCountOffset .minimal) + BitVec.ofNat 64 j) := by
        have h10616 : buildersOffset .minimal = 10616 := rfl
        have h10624 : buildersCountOffset .minimal = 10624 := rfl
        unfold Within addr
        simp only [h10616, h10624, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 0x100000 + 10624 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x100000 + 10624 + j < 2 ^ 64)]
        omega
      exact read8_write64_outside nvBaseMem (0x100000 + buildersOffset .minimal)
        (by unfold Fits; decide) _ _ hnw
    have heq : u64At (fun p => nvBaseMem.read8 p) (0x100000 + buildersCountOffset .minimal) = 0 := by
      have hb : ∀ j < 8, nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + j)) = 0#8 := by
        intro j hj
        have hin : 0x100000 ≤ (addr (0x100000 + buildersCountOffset .minimal + j)).toNat ∧
            (addr (0x100000 + buildersCountOffset .minimal + j)).toNat < 0x102988 := by
          have h10624 : buildersCountOffset .minimal = 10624 := rfl
          unfold addr
          rw [h10624, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        have hcell : nvBaseMem.cells (addr (0x100000 + buildersCountOffset .minimal + j)) =
            some (some Perm.rw, 0#8) := by
          dsimp only [nvBaseMem]; rw [ite_eq_left (Or.inl hin)]
        simp [Arm64.Memory.read8, hcell]
      change readLE _ _ 8 = 0
      rw [readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE, readLE]
      have hb0 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal)) = 0#8 := by simpa using hb 0 (by omega)
      have hb1 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1)) = 0#8 := hb 1 (by omega)
      have hb2 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1)) = 0#8 := hb 2 (by omega)
      have hb3 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1)) = 0#8 := hb 3 (by omega)
      have hb4 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1 + 1)) = 0#8 := hb 4 (by omega)
      have hb5 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 5 (by omega)
      have hb6 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 6 (by omega)
      have hb7 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hb 7 (by omega)
      dsimp only [byteAt]
      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
      decide
    change u64At (fun p => nvMem.read8 p) (0x100000 + buildersCountOffset .minimal) = 0
    rw [hbase0, heq]
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ?_, ⟨_, hv, rfl, himg⟩⟩
  · refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide,
        by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
        Or.inr (by dsimp only [a, beaconStateMinBytes, buildersCountOffset, buildersOffset]; decide),
        ?_, Or.inr (by dsimp only [a]; decide), Or.inr (by dsimp only [a]; decide),
        ⟨Or.inl (by dsimp only [a, beaconStateMinBytes, buildersCountOffset, buildersOffset]; decide),
         Or.inl (by dsimp only [a, beaconStateMinBytes, buildersCountOffset, buildersOffset]; decide),
         ?_, ?_⟩⟩
    · rw [hpart_val]; decide
    · rw [hpart_val]; exact Nat.le_refl _
    · rw [hpart_val, hcnt_val]; unfold Fits; dsimp only [a]; decide
    · rw [hpart_val, hcnt_val]; right; dsimp only [a, beaconStateMinBytes, buildersCountOffset, buildersOffset]; decide
    · rw [hpart_val, hcnt_val]; left; dsimp only [a, beaconStateMinBytes, buildersCountOffset, buildersOffset]; decide
    · rw [hpart_val, hcnt_val]; left; dsimp only [a, beaconStateMinBytes, buildersCountOffset, buildersOffset]; decide
  · refine ⟨⟨_, hv, himg⟩, ?_⟩
    refine
      { loaded := hLoaded
        placed := by change (0x800000#64 : BitVec 64).toNat + 104 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi4 : i < 4 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, InitiateBuilderExit.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, InitiateBuilderExit.argsList, a] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x800000 ≤ p.toNat ∧ p.toNat < 0x800068 at hc
          rcases hw with hw | ⟨hlt, _⟩
          · unfold Within at hw; simp only [a] at hw; omega
          · rw [hcnt_val] at hlt; omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
              (0x400000 ≤ p.toNat ∧ p.toNat < 0x400008) ∨
              (0x500000 ≤ p.toNat ∧ p.toNat < 0x500788) ∨
              (0x600000 ≤ p.toNat ∧ p.toNat < 0x600008) := by
            rcases hp with h1 | h2 | h3 | h4
            · left; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x2988 at h1; omega
            · unfold Within at h2; rw [hpart_val, hcnt_val] at h2; omega
            · right; left; change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400008 at h3; omega
            · right; right; left; change 0x500000 ≤ p.toNat ∧ p.toNat < 0x500000 + 1928 at h4; omega
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, e, s, nvMem]
          rw [perm_write64, isLazyFree_write64_false]
          · simp [Arm64.Memory.perm, hcell]; decide
          · simp [Arm64.Memory.isLazyFree, hcell]; rfl
        writePerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
              (0x400000 ≤ p.toNat ∧ p.toNat < 0x400008) ∨
              (0x500000 ≤ p.toNat ∧ p.toNat < 0x500788) ∨
              (0x600000 ≤ p.toNat ∧ p.toNat < 0x600008) := by
            rcases hp with hp | ⟨hlt, _⟩
            · right; right; right; unfold Within a at hp; omega
            · rw [hcnt_val] at hlt; omega
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvBaseMem, hmem, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, e, s, nvMem]
          rw [perm_write64, isLazyFree_write64_false]
          · simp [Arm64.Memory.perm, hcell]; decide
          · simp [Arm64.Memory.isLazyFree, hcell]; rfl }

end Lantern.ARM64.lantern_initiate_builder_exit
