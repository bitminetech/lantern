import LanternReference.IsActiveBuilder
import LanternModels.ARM64.lantern_is_active_builderImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_is_active_builder` (`gloas` × `mainnet`/`minimal`, 0-call leaf).
-/
namespace Lantern.Proofs.ARM64.lantern_is_active_builder

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_active_builder
open Lantern.Reference
open Lantern.Reference.IsActiveBuilder
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsActiveBuilder.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.IsActiveBuilder.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 25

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
    (presetWords p).size = match p with | .mainnet => 27 | .minimal => 21 := by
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

@[reducible] private def iLdrIdx     : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def iAddBase    : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
@[reducible] private def iCmpIdx     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 10#5) .LSL 0
@[reducible] private def iMov60      : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 0x60#16 0
@[reducible] private def iMadd       : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 1#5) (.gpr 10#5) (.gpr 9#5)
@[reducible] private def iStrZero    : Arm64.Instr := .str .X64 .xzr (.Offset (.gpr 2#5) 0#64)
@[reducible] private def iLdrDep     : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x50#64)
@[reducible] private def iCmpDep     : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 11#5) .LSL 0
@[reducible] private def iBhsOk      : Arm64.Instr := .bCond .CS 0x14#64
@[reducible] private def iLdrWe      : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x58#64)
@[reducible] private def iCmnWe      : Arm64.Instr := .addSubImm .W64 .ADDS .xzr (.gpr 10#5) 1#12 false
@[reducible] private def iCsetEq     : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 10#5) .xzr .xzr .NE
@[reducible] private def iStrOut     : Arm64.Instr := .str .X64 (.gpr 10#5) (.Offset (.gpr 2#5) 0#64)
@[reducible] private def iMov0       : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def iMov31      : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0x1f#16 0
@[reducible] private def iRet        : Arm64.Instr := .ret (.gpr 30#5)

-- Mainnet-only instructions
@[reducible] private def imMovzPtr   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc4f8#16 0
@[reducible] private def imMovk      : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x0029#16 16
@[reducible] private def imLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imMovzCnt   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc500#16 0
@[reducible] private def imLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def imBhsFail   : Arm64.Instr := .bCond .CS 0x40#64
@[reducible] private def imMovzFin   : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x01c0#16 0
@[reducible] private def imLdrFin    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal-only instructions
@[reducible] private def inLdrPtr    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x2978#64)
@[reducible] private def inLdrCnt    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x2980#64)
@[reducible] private def inBhsFail   : Arm64.Instr := .bCond .CS 0x38#64
@[reducible] private def inLdrFin    : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x1bc0#64)

private def tailBase : Preset → Nat
  | .mainnet => 19
  | .minimal => 13

-- Mainnet decodes (0..18)
private theorem dec_m0  : Arm64.decode words0[0]  = some iLdrIdx   := by decide
private theorem dec_m1  : Arm64.decode words0[1]  = some imMovzPtr := by decide
private theorem dec_m2  : Arm64.decode words0[2]  = some imMovk    := by decide
private theorem dec_m3  : Arm64.decode words0[3]  = some imLdrPtr  := by decide
private theorem dec_m4  : Arm64.decode words0[4]  = some imMovzCnt := by decide
private theorem dec_m5  : Arm64.decode words0[5]  = some imMovk    := by decide
private theorem dec_m6  : Arm64.decode words0[6]  = some imLdrCnt  := by decide
private theorem dec_m7  : Arm64.decode words0[7]  = some iAddBase  := by decide
private theorem dec_m8  : Arm64.decode words0[8]  = some iCmpIdx   := by decide
private theorem dec_m9  : Arm64.decode words0[9]  = some imBhsFail := by decide
private theorem dec_m10 : Arm64.decode words0[10] = some iMov60    := by decide
private theorem dec_m11 : Arm64.decode words0[11] = some iMadd     := by decide
private theorem dec_m12 : Arm64.decode words0[12] = some iStrZero  := by decide
private theorem dec_m13 : Arm64.decode words0[13] = some iLdrDep   := by decide
private theorem dec_m14 : Arm64.decode words0[14] = some imMovzFin := by decide
private theorem dec_m15 : Arm64.decode words0[15] = some imMovk    := by decide
private theorem dec_m16 : Arm64.decode words0[16] = some imLdrFin  := by decide
private theorem dec_m17 : Arm64.decode words0[17] = some iCmpDep   := by decide
private theorem dec_m18 : Arm64.decode words0[18] = some iBhsOk    := by decide

-- Minimal decodes (0..12)
private theorem dec_n0  : Arm64.decode words1[0]  = some iLdrIdx   := by decide
private theorem dec_n1  : Arm64.decode words1[1]  = some inLdrPtr  := by decide
private theorem dec_n2  : Arm64.decode words1[2]  = some inLdrCnt  := by decide
private theorem dec_n3  : Arm64.decode words1[3]  = some iAddBase  := by decide
private theorem dec_n4  : Arm64.decode words1[4]  = some iCmpIdx   := by decide
private theorem dec_n5  : Arm64.decode words1[5]  = some inBhsFail := by decide
private theorem dec_n6  : Arm64.decode words1[6]  = some iMov60    := by decide
private theorem dec_n7  : Arm64.decode words1[7]  = some iMadd     := by decide
private theorem dec_n8  : Arm64.decode words1[8]  = some iStrZero  := by decide
private theorem dec_n9  : Arm64.decode words1[9]  = some iLdrDep   := by decide
private theorem dec_n10 : Arm64.decode words1[10] = some inLdrFin  := by decide
private theorem dec_n11 : Arm64.decode words1[11] = some iCmpDep   := by decide
private theorem dec_n12 : Arm64.decode words1[12] = some iBhsOk    := by decide

-- Shared tail decodes (tailBase p + 0..7)
private theorem dec_t0 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 0]'(by cases p <;> decide)) = some iLdrWe  := by cases p <;> decide
private theorem dec_t1 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 1]'(by cases p <;> decide)) = some iCmnWe  := by cases p <;> decide
private theorem dec_t2 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 2]'(by cases p <;> decide)) = some iCsetEq := by cases p <;> decide
private theorem dec_t3 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 3]'(by cases p <;> decide)) = some iStrOut := by cases p <;> decide
private theorem dec_t4 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 4]'(by cases p <;> decide)) = some iMov0   := by cases p <;> decide
private theorem dec_t5 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 5]'(by cases p <;> decide)) = some iRet    := by cases p <;> decide
private theorem dec_t6 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 6]'(by cases p <;> decide)) = some iMov31  := by cases p <;> decide
private theorem dec_t7 (p : Preset) : Arm64.decode ((presetWords p)[tailBase p + 7]'(by cases p <;> decide)) = some iRet    := by cases p <;> decide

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

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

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
    Nat.mod_eq_of_lt (IsActiveBuilder.u64At_lt m a)]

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

private theorem finalized_offset_fits (p : Preset) :
    finalizedCheckpointEpochOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem within_state_field (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (off : Nat) (hoff : off + 8 ≤ beaconStateMinBytes a.preset) (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off) + BitVec.ofNat 64 j) :=
  addr_within_sub hfit hoff hj

private theorem within_builder_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    {idx : Nat} (hidx : idx < buildersCount m a)
    (off : Nat) (hoff : off + 8 ≤ builderMemBytes) (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a idx + off) + BitVec.ofNat 64 j) := by
  have hmul : builderMemBytes * idx + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    calc builderMemBytes * idx + builderMemBytes
        = builderMemBytes * (idx + 1) := by rw [Nat.mul_succ]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hidx
  have hsub : builderMemBytes * idx + off + 8 ≤ builderMemBytes * buildersCount m a := by omega
  have hEq : addr (builderAddr m a idx + off) + BitVec.ofNat 64 j =
      addr (a.state + buildersPartOffset m a + (builderMemBytes * idx + off)) + BitVec.ofNat 64 j := by
    simp only [builderAddr, Nat.add_assoc]
  rw [hEq]
  exact addr_within_sub hfit hsub hj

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

private theorem mkEv_noncall_acc (e : Env) (hmk : e.mkEvent = mkEv) (i : Arm64.Instr) (s : Arm64.State)
    (ht : callTarget i s = none) :
    e.mkEvent i s = ⟨s.pc, s.sp, dataAccesses i s, none⟩ := by
  rw [hmk]; simp [mkEv, ht]

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      2 ^ 64 + x.toNat - y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hny65, hx65]
    have h1 : ((1#65 : BitVec 65)).toNat = 1 := rfl
    rw [h1]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hsum]
  by_cases h : y.toNat ≤ x.toNat
  · have : 2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat := by omega
    simp [h, this]
  · have : ¬(2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat) := by omega
    simp [h, this]

private theorem addWithCarry64_1_z (x : BitVec 64) :
    (AddWithCarry64 x 1#64 false).2.z = decide (x.toNat = 2 ^ 64 - 1) := by
  have hres : (AddWithCarry64 x 1#64 false).1 = x + 1#64 := addWithCarry64_false_res x 1#64
  have hz : (AddWithCarry64 x 1#64 false).2.z = ((AddWithCarry64 x 1#64 false).1 == 0#64) := rfl
  rw [hz, hres]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  have hx := x.isLt
  constructor
  · intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add] at ht
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [h1, h0] at ht
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [h1, h0, h]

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
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_cmn_adds_1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iCmnWe s
    let ps := (AddWithCarry64 (s.readReg64 (.gpr 10#5)) 1#64 false).2
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = ps ∧ (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst iCmnWe s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 10#5)) 1#64 false).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubImm, evalAddSub,
      Bool.false_eq_true, ite_false, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
    rfl
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_cset_eq_x10 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iCsetEq s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 10#5) = (if s.pstate.z then 1#64 else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 10#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst iCsetEq s =
      (s.writeReg64 (.gpr 10#5) (if s.pstate.z then 1#64 else 0#64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc iCsetEq Arm64.execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg]
    cases s.pstate.z <;> rfl
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iRet s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

/-! ### Expected Trace Accesses & Step Counts -/

private def runAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let idx := builderIndexVal m a
  if buildersCount m a ≤ idx then
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩]
  else if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a idx then
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, addr (builderAddr m a idx + builderDepositEpochOffset), 8⟩,
     ⟨false, addr (a.state + finalizedCheckpointEpochOffset a.preset), 8⟩]
  else
    [⟨false, addr a.builderIndex, 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, addr (builderAddr m a idx + builderDepositEpochOffset), 8⟩,
     ⟨false, addr (a.state + finalizedCheckpointEpochOffset a.preset), 8⟩,
     ⟨false, addr (builderAddr m a idx + builderWithdrawableEpochOffset), 8⟩,
     ⟨true, addr a.out, 8⟩]

private def runSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  let idx := builderIndexVal m a
  match a.preset with
  | .mainnet =>
    if buildersCount m a ≤ idx then 12
    else if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a idx then 21
    else 25
  | .minimal =>
    if buildersCount m a ≤ idx then 8
    else if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a idx then 15
    else 19

private theorem runSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    runSteps m a ≤ stepBound m a := by
  unfold runSteps stepBound
  cases a.preset <;> dsimp only <;>
    by_cases h1 : buildersCount m a ≤ builderIndexVal m a <;> simp [h1] <;>
    (try by_cases h2 : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a) <;> simp [h2]) <;>
    omega

/-! ### Prefix, Branch & Main Evaluation -/

private def midBase : Preset → Nat
  | .mainnet => 10
  | .minimal => 6

private theorem eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (hentry : e.entryOffset = 0) :
    ∃ sPre evsPre,
      sPre.status = .Running ∧
      sPre.mem = e.state.mem ∧
      sPre.sp = e.state.sp ∧
      sPre.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 6))
        else e.base + BitVec.ofNat 64 (4 * midBase a.preset)) ∧
      sPre.readReg64 (.gpr 0#5) = addr a.state ∧
      sPre.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) ∧
      sPre.readReg64 (.gpr 2#5) = addr a.out ∧
      sPre.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → sPre.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sPre.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      sPre.readReg64 (.gpr 30#5) = ret e ∧
      (∀ evsRest f,
        DWalk e.prog e.mkEvent 0 sPre f evsRest →
        DWalk e.prog e.mkEvent 0 e.state f (evsPre ++ evsRest)) ∧
      evsPre.length = (match a.preset with | .mainnet => 10 | .minimal => 6) ∧
      evsPre.flatMap Event.accesses =
        [⟨false, addr a.builderIndex, 8⟩,
         ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
         ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] ∧
      calls e evsPre = [] ∧
      stackUse e evsPre = 0 := by
  have hload := hadm.loaded
  have hrun0 := hadm.running
  have hmem0 := hadm.memory
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hentry]
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argReg, argsList, IsActiveBuilder.argsList] using hadm.argRegs 0 (by simp [argsList, IsActiveBuilder.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.builderIndex := by
    simpa [argReg, argsList, IsActiveBuilder.argsList] using hadm.argRegs 1 (by simp [argsList, IsActiveBuilder.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argReg, argsList, IsActiveBuilder.argsList] using hadm.argRegs 2 (by simp [argsList, IsActiveBuilder.argsList])
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hcan_read := hadm.readPerm
  have hcan_idx : e.state.mem.canRead (addr a.builderIndex) 8 = true :=
    canRead8_of_within e.state.mem a.builderIndex 8 0 hfit_idx (by omega)
      (fun p hp => hcan_read p (Or.inr (Or.inr hp)))
  have hcan_ptr : e.state.mem.canRead (addr (a.state + buildersOffset a.preset)) 8 = true :=
    canRead8_of_within e.state.mem a.state (beaconStateMinBytes a.preset) (buildersOffset a.preset)
      hfit_st (builders_offset_fits a.preset) (fun p hp => hcan_read p (Or.inl hp))
  have hcan_cnt : e.state.mem.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true :=
    canRead8_of_within e.state.mem a.state (beaconStateMinBytes a.preset) (buildersCountOffset a.preset)
      hfit_st (builders_count_offset_fits a.preset) (fun p hp => hcan_read p (Or.inl hp))
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  have hcnt_lt : buildersCount m a < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  have hpart_lt : buildersPartOffset m a < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  have hidx_add : a.builderIndex + 0 < 2 ^ 64 := by unfold Fits at hfit_idx; omega
  have hea0 : e.state.readReg64 (.gpr 1#5) + 0#64 = addr a.builderIndex := by
    rw [hx1, BitVec.add_zero]
  cases hp : a.preset
  · -- Mainnet prefix (0..9)
    have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrIdx := by
      rw [hpc0, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 0 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrIdx e.state := ⟨_, rfl⟩
    have hs1_st := step_ldr_off e.prog e.state 1#5 1#5 (by decide) 0#64 _ hea0 hcan_idx
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem, hs1_run_raw, hs1_sp, _, hs1_x1_raw, hs1_reg⟩ := hs1_st
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc_raw, hpc0]; exact pc_step e.base 0
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs1_x1_raw]; exact read64_eq_u64At e.state.mem m hmem0 _
    -- 1: movz x16, #0xc4f8
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some imMovzPtr := by
      rw [hs1_mem, hs1_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 1 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m1
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst imMovzPtr s1 := ⟨_, rfl⟩
    have hs2_st := step_movz e.prog s1 16#5 (by decide) 0xc4f8#16
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x16_raw, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
    have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
    -- 2: movk x16, #0x29, lsl #16
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some imMovk := by
      rw [hs2_mem, hs2_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 2 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m2
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imMovk s2 := ⟨_, rfl⟩
    have hs3_st := step_movk16 e.prog s2 16#5 (by decide) 0x0029#16
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x16_raw, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
    have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
    have hs3_x16 : s3.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersOffset .mainnet) := by
      rw [hs3_x16_raw, hs2_x16_raw]; decide
    -- 3: ldr x9, [x0, x16]
    have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs3_reg 0#5 (by decide), hs2_reg 0#5 (by decide), hs1_reg 0#5 (by decide), hx0]
    have hea3 : s3.readReg64 (.gpr 0#5) + s3.readReg64 (.gpr 16#5) = addr (a.state + buildersOffset .mainnet) := by
      rw [hs3_x0, hs3_x16]
      exact addr_add_nat _ _ (by have := builders_offset_fits .mainnet; unfold Fits at hfit_st; rw [hp] at hfit_st; omega)
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some imLdrPtr := by
      rw [hs3_mem, hs3_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 3 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imLdrPtr s3 := ⟨_, rfl⟩
    have hs4_st := step_ldr_reg e.prog s3 9#5 0#5 16#5 (by decide) _ hea3 (by rw [hs3_mem, ← hp]; exact hcan_ptr)
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x9_raw, hs4_reg⟩ := hs4_st
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
    have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
    have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs4_x9_raw, hs3_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
    -- 4: movz x16, #0xc500
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some imMovzCnt := by
      rw [hs4_mem, hs4_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 4 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst imMovzCnt s4 := ⟨_, rfl⟩
    have hs5_st := step_movz e.prog s4 16#5 (by decide) 0xc500#16
    rw [← hs5] at hs5_st
    obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, _, hs5_x16_raw, hs5_reg⟩ := hs5_st
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base 4
    have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
    -- 5: movk x16, #0x29, lsl #16
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some imMovk := by
      rw [hs5_mem, hs5_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 5 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst imMovk s5 := ⟨_, rfl⟩
    have hs6_st := step_movk16 e.prog s5 16#5 (by decide) 0x0029#16
    rw [← hs6] at hs6_st
    obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_x16_raw, hs6_reg⟩ := hs6_st
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc_raw, hs5_pc]; exact pc_step e.base 5
    have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
    have hs6_x16 : s6.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (buildersCountOffset .mainnet) := by
      rw [hs6_x16_raw, hs5_x16_raw]; decide
    -- 6: ldr x10, [x0, x16]
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs6_reg 0#5 (by decide), hs5_reg 0#5 (by decide), hs4_reg 0#5 (by decide), hs3_x0]
    have hea6 : s6.readReg64 (.gpr 0#5) + s6.readReg64 (.gpr 16#5) = addr (a.state + buildersCountOffset .mainnet) := by
      rw [hs6_x0, hs6_x16]
      exact addr_add_nat _ _ (by have := builders_count_offset_fits .mainnet; unfold Fits at hfit_st; rw [hp] at hfit_st; omega)
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some imLdrCnt := by
      rw [hs6_mem, hs6_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 6 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst imLdrCnt s6 := ⟨_, rfl⟩
    have hs7_st := step_ldr_reg e.prog s6 10#5 0#5 16#5 (by decide) _ hea6 (by rw [hs6_mem, ← hp]; exact hcan_cnt)
    rw [← hs7] at hs7_st
    obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_x10_raw, hs7_reg⟩ := hs7_st
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc_raw, hs6_pc]; exact pc_step e.base 6
    have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs6_mem
    have hs7_run : s7.status = .Running := hs7_run_raw.trans hs6_run
    have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs6_sp
    have hs7_x10 : s7.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs7_x10_raw, hs6_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
    -- 7: add x9, x0, x9
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs7_reg 0#5 (by decide), hs6_x0]
    have hs7_x9 : s7.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs7_reg 9#5 (by decide), hs6_reg 9#5 (by decide), hs5_reg 9#5 (by decide), hs4_x9]
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some iAddBase := by
      rw [hs7_mem, hs7_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 7 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iAddBase s7 := ⟨_, rfl⟩
    have hs8_st := step_add_shift e.prog s7 9#5 0#5 9#5 (by decide)
    rw [← hs8] at hs8_st
    obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x9_raw, hs8_reg⟩ := hs8_st
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base 7
    have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
    have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
    have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
    have hs8_x9 : s8.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hs8_x9_raw, hs7_x0, hs7_x9, ← BitVec.ofNat_add]
    -- 8: cmp x1, x10
    have hs8_x1 : s8.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs8_reg 1#5 (by decide), hs7_reg 1#5 (by decide), hs6_reg 1#5 (by decide), hs5_reg 1#5 (by decide),
        hs4_reg 1#5 (by decide), hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide), hs1_x1]
    have hs8_x10 : s8.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs8_reg 10#5 (by decide), hs7_x10]
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some iCmpIdx := by
      rw [hs8_mem, hs8_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 8 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iCmpIdx s8 := ⟨_, rfl⟩
    have hs9_st := step_cmp_subs e.prog s8 1#5 10#5
    rw [← hs9] at hs9_st
    obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, hs9_ps_raw, hs9_reg⟩ := hs9_st
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc_raw, hs8_pc]; exact pc_step e.base 8
    have hs9_mem : s9.mem = e.state.mem := hs9_mem_raw.trans hs8_mem
    have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
    have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
    have hs9_c : s9.pstate.c = decide (buildersCount m a ≤ builderIndexVal m a) := by
      rw [hs9_ps_raw, addWithCarry64_sub_c, hs8_x1, hs8_x10, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hcnt_lt]
    -- 9: b.hs +0x40
    have hf9 : e.prog.fetchMem s9.mem s9.pc = some imBhsFail := by
      rw [hs9_mem, hs9_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 9 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m9
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst imBhsFail s9 := ⟨_, rfl⟩
    have hs10_st := step_bcond_cs e.prog s9 0x40#64
    rw [← hs10] at hs10_st
    obtain ⟨hs10_pc_raw, hs10_mem_raw, hs10_run_raw, hs10_sp_raw, _, hs10_reg⟩ := hs10_st
    have hs10_pc : s10.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (4 * (tailBase .mainnet + 6))
        else e.base + BitVec.ofNat 64 (4 * midBase .mainnet)) := by
      rw [hs10_pc_raw, hs9_c, hs9_pc]
      by_cases hge : buildersCount m a ≤ builderIndexVal m a
      · simp only [hge, decide_true, ↓reduceIte, tailBase]
        rw [show (0x40#64 : BitVec 64) = BitVec.ofNat 64 (4 * 16) from rfl, pc_jump]
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, midBase]
        exact pc_step e.base 9
    have hs10_mem : s10.mem = e.state.mem := hs10_mem_raw.trans hs9_mem
    have hs10_run : s10.status = .Running := hs10_run_raw.trans hs9_run
    have hs10_sp : s10.sp = e.state.sp := hs10_sp_raw.trans hs9_sp
    have hs10_other : ∀ k : BitVec 5, k ≠ 1#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 16#5 →
        s10.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
      intro k hk1 hk9 hk10 hk16
      rw [hs10_reg k, hs9_reg k, hs8_reg k hk9, hs7_reg k hk10, hs6_reg k hk16, hs5_reg k hk16,
        hs4_reg k hk9, hs3_reg k hk16, hs2_reg k hk16, hs1_reg k hk1]
    have hev0 : e.mkEvent iLdrIdx e.state = ⟨e.state.pc, e.state.sp, [⟨false, addr a.builderIndex, 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hea0]
    have hev1 : e.mkEvent imMovzPtr s1 = ⟨s1.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs1_sp]
    have hev2 : e.mkEvent imMovk s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs2_sp]
    have hev3 : e.mkEvent imLdrPtr s3 = ⟨s3.pc, e.state.sp, [⟨false, addr (a.state + buildersOffset .mainnet), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]; rw [hs3_sp]; simp [hea3]
    have hev4 : e.mkEvent imMovzCnt s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
    have hev5 : e.mkEvent imMovk s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
    have hev6 : e.mkEvent imLdrCnt s6 = ⟨s6.pc, e.state.sp, [⟨false, addr (a.state + buildersCountOffset .mainnet), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]; rw [hs6_sp]; simp [hea6]
    have hev7 : e.mkEvent iAddBase s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
    have hev8 : e.mkEvent iCmpIdx s8 = ⟨s8.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs8_sp]
    have hev9 : e.mkEvent imBhsFail s9 = ⟨s9.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs9_sp]
    let evsPre := [e.mkEvent iLdrIdx e.state, e.mkEvent imMovzPtr s1, e.mkEvent imMovk s2,
      e.mkEvent imLdrPtr s3, e.mkEvent imMovzCnt s4, e.mkEvent imMovk s5,
      e.mkEvent imLdrCnt s6, e.mkEvent iAddBase s7, e.mkEvent iCmpIdx s8, e.mkEvent imBhsFail s9]
    have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.state :=
      hs10_other 0#5 (by decide) (by decide) (by decide) (by decide) |>.trans hx0
    have hs10_x1 : s10.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs10_reg 1#5, hs9_reg 1#5, hs8_x1]
    have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr a.out :=
      hs10_other 2#5 (by decide) (by decide) (by decide) (by decide) |>.trans hx2
    have hs10_x9 : s10.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hs10_reg 9#5, hs9_reg 9#5, hs8_x9]
    have hs10_saved : ∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne1  : BitVec.ofNat 5 k ≠ 1#5  := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne9  : BitVec.ofNat 5 k ≠ 9#5  := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      exact hs10_other _ hne1 hne9 hne10 hne16
    have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
      hs10_other 18#5 (by decide) (by decide) (by decide) (by decide)
    have hs10_x30 : s10.readReg64 (.gpr 30#5) = ret e :=
      hs10_other 30#5 (by decide) (by decide) (by decide) (by decide)
    have hwalk_pre : ∀ evsRest f, DWalk e.prog e.mkEvent 0 s10 f evsRest →
        DWalk e.prog e.mkEvent 0 e.state f (evsPre ++ evsRest) := by
      intro evsRest f hwalk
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
      exact hwalk
    have hlen_pre : evsPre.length = 10 := by
      simp [evsPre]
    have hacc_pre : evsPre.flatMap Event.accesses =
        [⟨false, addr a.builderIndex, 8⟩,
         ⟨false, addr (a.state + buildersOffset .mainnet), 8⟩,
         ⟨false, addr (a.state + buildersCountOffset .mainnet), 8⟩] := by
      simp [evsPre, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
    have hcalls_pre : calls e evsPre = [] := by
      simp [evsPre, calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
    have hstack_pre : stackUse e evsPre = 0 :=
      stackUse_eq_zero_of_sp e evsPre (by simp [evsPre, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9])
    exact ⟨s10, evsPre, hs10_run, hs10_mem, hs10_sp, hs10_pc, hs10_x0, hs10_x1, hs10_x2, hs10_x9,
      hs10_saved, hs10_x18, hs10_x30, hwalk_pre, hlen_pre, hacc_pre, hcalls_pre, hstack_pre⟩
  · -- Minimal prefix (0..5)
    have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrIdx := by
      rw [hpc0, fetch_at e .minimal e.state.mem (hp ▸ himg) hload 0 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrIdx e.state := ⟨_, rfl⟩
    have hs1_st := step_ldr_off e.prog e.state 1#5 1#5 (by decide) 0#64 _ hea0 hcan_idx
    rw [← hs1] at hs1_st
    obtain ⟨hs1_pc_raw, hs1_mem, hs1_run_raw, hs1_sp, _, hs1_x1_raw, hs1_reg⟩ := hs1_st
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc_raw, hpc0]; exact pc_step e.base 0
    have hs1_run : s1.status = .Running := hs1_run_raw.trans hrun0
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs1_x1_raw]; exact read64_eq_u64At e.state.mem m hmem0 _
    -- 1: ldr x9, [x0, #0x2978]
    have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := by rw [hs1_reg 0#5 (by decide), hx0]
    have hea1 : s1.readReg64 (.gpr 0#5) + 0x2978#64 = addr (a.state + buildersOffset .minimal) := by
      rw [hs1_x0, show (0x2978#64 : BitVec 64) = BitVec.ofNat 64 (buildersOffset .minimal) from rfl]
      exact addr_add_nat _ _ (by have := builders_offset_fits .minimal; unfold Fits at hfit_st; rw [hp] at hfit_st; omega)
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some inLdrPtr := by
      rw [hs1_mem, hs1_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hload 1 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n1
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst inLdrPtr s1 := ⟨_, rfl⟩
    have hs2_st := step_ldr_off e.prog s1 9#5 0#5 (by decide) 0x2978#64 _ hea1 (by rw [hs1_mem, ← hp]; exact hcan_ptr)
    rw [← hs2] at hs2_st
    obtain ⟨hs2_pc_raw, hs2_mem_raw, hs2_run_raw, hs2_sp_raw, _, hs2_x9_raw, hs2_reg⟩ := hs2_st
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc_raw, hs1_pc]; exact pc_step e.base 1
    have hs2_mem : s2.mem = e.state.mem := hs2_mem_raw.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run_raw.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp := hs2_sp_raw.trans hs1_sp
    have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs2_x9_raw, hs1_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
    -- 2: ldr x10, [x0, #0x2980]
    have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by rw [hs2_reg 0#5 (by decide), hs1_x0]
    have hea2 : s2.readReg64 (.gpr 0#5) + 0x2980#64 = addr (a.state + buildersCountOffset .minimal) := by
      rw [hs2_x0, show (0x2980#64 : BitVec 64) = BitVec.ofNat 64 (buildersCountOffset .minimal) from rfl]
      exact addr_add_nat _ _ (by have := builders_count_offset_fits .minimal; unfold Fits at hfit_st; rw [hp] at hfit_st; omega)
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some inLdrCnt := by
      rw [hs2_mem, hs2_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hload 2 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n2
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst inLdrCnt s2 := ⟨_, rfl⟩
    have hs3_st := step_ldr_off e.prog s2 10#5 0#5 (by decide) 0x2980#64 _ hea2 (by rw [hs2_mem, ← hp]; exact hcan_cnt)
    rw [← hs3] at hs3_st
    obtain ⟨hs3_pc_raw, hs3_mem_raw, hs3_run_raw, hs3_sp_raw, _, hs3_x10_raw, hs3_reg⟩ := hs3_st
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc_raw, hs2_pc]; exact pc_step e.base 2
    have hs3_mem : s3.mem = e.state.mem := hs3_mem_raw.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run_raw.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp := hs3_sp_raw.trans hs2_sp
    have hs3_x10 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs3_x10_raw, hs2_mem, ← hp]; exact read64_eq_u64At e.state.mem m hmem0 _
    -- 3: add x9, x0, x9
    have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by rw [hs3_reg 0#5 (by decide), hs2_x0]
    have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hs3_reg 9#5 (by decide), hs2_x9]
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some iAddBase := by
      rw [hs3_mem, hs3_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hload 3 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iAddBase s3 := ⟨_, rfl⟩
    have hs4_st := step_add_shift e.prog s3 9#5 0#5 9#5 (by decide)
    rw [← hs4] at hs4_st
    obtain ⟨hs4_pc_raw, hs4_mem_raw, hs4_run_raw, hs4_sp_raw, _, hs4_x9_raw, hs4_reg⟩ := hs4_st
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc_raw, hs3_pc]; exact pc_step e.base 3
    have hs4_mem : s4.mem = e.state.mem := hs4_mem_raw.trans hs3_mem
    have hs4_run : s4.status = .Running := hs4_run_raw.trans hs3_run
    have hs4_sp : s4.sp = e.state.sp := hs4_sp_raw.trans hs3_sp
    have hs4_x9 : s4.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hs4_x9_raw, hs3_x0, hs3_x9, ← BitVec.ofNat_add]
    -- 4: cmp x1, x10
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs4_reg 1#5 (by decide), hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide), hs1_x1]
    have hs4_x10 : s4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (buildersCount m a) := by
      rw [hs4_reg 10#5 (by decide), hs3_x10]
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some iCmpIdx := by
      rw [hs4_mem, hs4_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hload 4 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iCmpIdx s4 := ⟨_, rfl⟩
    have hs5_st := step_cmp_subs e.prog s4 1#5 10#5
    rw [← hs5] at hs5_st
    obtain ⟨hs5_pc_raw, hs5_mem_raw, hs5_run_raw, hs5_sp_raw, hs5_ps_raw, hs5_reg⟩ := hs5_st
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc_raw, hs4_pc]; exact pc_step e.base 4
    have hs5_mem : s5.mem = e.state.mem := hs5_mem_raw.trans hs4_mem
    have hs5_run : s5.status = .Running := hs5_run_raw.trans hs4_run
    have hs5_sp : s5.sp = e.state.sp := hs5_sp_raw.trans hs4_sp
    have hs5_c : s5.pstate.c = decide (buildersCount m a ≤ builderIndexVal m a) := by
      rw [hs5_ps_raw, addWithCarry64_sub_c, hs4_x1, hs4_x10, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hcnt_lt]
    -- 5: b.hs +0x38
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some inBhsFail := by
      rw [hs5_mem, hs5_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hload 5 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst inBhsFail s5 := ⟨_, rfl⟩
    have hs6_st := step_bcond_cs e.prog s5 0x38#64
    rw [← hs6] at hs6_st
    obtain ⟨hs6_pc_raw, hs6_mem_raw, hs6_run_raw, hs6_sp_raw, _, hs6_reg⟩ := hs6_st
    have hs6_pc : s6.pc = (if buildersCount m a ≤ builderIndexVal m a
        then e.base + BitVec.ofNat 64 (4 * (tailBase .minimal + 6))
        else e.base + BitVec.ofNat 64 (4 * midBase .minimal)) := by
      rw [hs6_pc_raw, hs5_c, hs5_pc]
      by_cases hge : buildersCount m a ≤ builderIndexVal m a
      · simp only [hge, decide_true, ↓reduceIte, tailBase]
        rw [show (0x38#64 : BitVec 64) = BitVec.ofNat 64 (4 * 14) from rfl, pc_jump]
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, midBase]
        exact pc_step e.base 5
    have hs6_mem : s6.mem = e.state.mem := hs6_mem_raw.trans hs5_mem
    have hs6_run : s6.status = .Running := hs6_run_raw.trans hs5_run
    have hs6_sp : s6.sp = e.state.sp := hs6_sp_raw.trans hs5_sp
    have hs6_other : ∀ k : BitVec 5, k ≠ 1#5 → k ≠ 9#5 → k ≠ 10#5 →
        s6.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := by
      intro k hk1 hk9 hk10
      rw [hs6_reg k, hs5_reg k, hs4_reg k hk9, hs3_reg k hk10, hs2_reg k hk9, hs1_reg k hk1]
    have hev0 : e.mkEvent iLdrIdx e.state = ⟨e.state.pc, e.state.sp, [⟨false, addr a.builderIndex, 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hea0]
    have hev1 : e.mkEvent inLdrPtr s1 = ⟨s1.pc, e.state.sp, [⟨false, addr (a.state + buildersOffset .minimal), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs1_sp, hea1]
    have hev2 : e.mkEvent inLdrCnt s2 = ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + buildersCountOffset .minimal), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs2_sp, hea2]
    have hev3 : e.mkEvent iAddBase s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs3_sp]
    have hev4 : e.mkEvent iCmpIdx s4 = ⟨s4.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs4_sp]
    have hev5 : e.mkEvent inBhsFail s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs5_sp]
    let evsPre := [e.mkEvent iLdrIdx e.state, e.mkEvent inLdrPtr s1, e.mkEvent inLdrCnt s2,
      e.mkEvent iAddBase s3, e.mkEvent iCmpIdx s4, e.mkEvent inBhsFail s5]
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.state :=
      hs6_other 0#5 (by decide) (by decide) (by decide) |>.trans hx0
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs6_reg 1#5, hs5_reg 1#5, hs4_x1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.out :=
      hs6_other 2#5 (by decide) (by decide) (by decide) |>.trans hx2
    have hs6_x9 : s6.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hs6_reg 9#5, hs5_reg 9#5, hs4_x9]
    have hs6_saved : ∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne1  : BitVec.ofNat 5 k ≠ 1#5  := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne9  : BitVec.ofNat 5 k ≠ 9#5  := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      exact hs6_other _ hne1 hne9 hne10
    have hs6_x18 : s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
      hs6_other 18#5 (by decide) (by decide) (by decide)
    have hs6_x30 : s6.readReg64 (.gpr 30#5) = ret e :=
      hs6_other 30#5 (by decide) (by decide) (by decide)
    have hwalk_pre : ∀ evsRest f, DWalk e.prog e.mkEvent 0 s6 f evsRest →
        DWalk e.prog e.mkEvent 0 e.state f (evsPre ++ evsRest) := by
      intro evsRest f hwalk
      apply dwalk_step_nc hrun0 hf0 rfl rfl; rw [← hs1]
      apply dwalk_step_nc hs1_run hf1 rfl rfl; rw [← hs2]
      apply dwalk_step_nc hs2_run hf2 rfl rfl; rw [← hs3]
      apply dwalk_step_nc hs3_run hf3 rfl rfl; rw [← hs4]
      apply dwalk_step_nc hs4_run hf4 rfl rfl; rw [← hs5]
      apply dwalk_step_nc hs5_run hf5 rfl rfl; rw [← hs6]
      exact hwalk
    have hlen_pre : evsPre.length = 6 := by
      simp [evsPre]
    have hacc_pre : evsPre.flatMap Event.accesses =
        [⟨false, addr a.builderIndex, 8⟩,
         ⟨false, addr (a.state + buildersOffset .minimal), 8⟩,
         ⟨false, addr (a.state + buildersCountOffset .minimal), 8⟩] := by
      simp [evsPre, hev0, hev1, hev2, hev3, hev4, hev5]
    have hcalls_pre : calls e evsPre = [] := by
      simp [evsPre, calls, hev0, hev1, hev2, hev3, hev4, hev5]
    have hstack_pre : stackUse e evsPre = 0 :=
      stackUse_eq_zero_of_sp e evsPre (by simp [evsPre, hev0, hev1, hev2, hev3, hev4, hev5])
    exact ⟨s6, evsPre, hs6_run, hs6_mem, hs6_sp, hs6_pc, hs6_x0, hs6_x1, hs6_x2, hs6_x9,
      hs6_saved, hs6_x18, hs6_x30, hwalk_pre, hlen_pre, hacc_pre, hcalls_pre, hstack_pre⟩

private theorem eval_mid (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 4 * (presetWords a.preset).size)
    (hmk : e.mkEvent = mkEv)
    (hlt : builderIndexVal m a < buildersCount m a)
    (sPre : Arm64.State)
    (hs_run : sPre.status = .Running)
    (hs_mem : sPre.mem = e.state.mem)
    (hs_sp : sPre.sp = e.state.sp)
    (hs_pc : sPre.pc = e.base + BitVec.ofNat 64 (4 * midBase a.preset))
    (hs_x0 : sPre.readReg64 (.gpr 0#5) = addr a.state)
    (hs_x1 : sPre.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a))
    (hs_x2 : sPre.readReg64 (.gpr 2#5) = addr a.out)
    (hs_x9 : sPre.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a))
    (hs_saved : ∀ k, 19 ≤ k → k ≤ 29 → sPre.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hs_x18 : sPre.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hs_x30 : sPre.readReg64 (.gpr 30#5) = ret e) :
    ∃ sMid evsMid,
      sMid.status = .Running ∧
      sMid.mem = e.state.mem.write64 (addr a.out) 0#64 ∧
      sMid.sp = e.state.sp ∧
      sMid.pc = (if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
        then e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 4))
        else e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 0))) ∧
      sMid.readReg64 (.gpr 2#5) = addr a.out ∧
      sMid.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → sMid.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sMid.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      sMid.readReg64 (.gpr 30#5) = ret e ∧
      (∀ evsRest f,
        DWalk e.prog e.mkEvent 0 sMid f evsRest →
        DWalk e.prog e.mkEvent 0 sPre f (evsMid ++ evsRest)) ∧
      evsMid.length = (match a.preset with | .mainnet => 9 | .minimal => 7) ∧
      evsMid.flatMap Event.accesses =
        [⟨true, addr a.out, 8⟩,
         ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset), 8⟩,
         ⟨false, addr (a.state + finalizedCheckpointEpochOffset a.preset), 8⟩] ∧
      calls e evsMid = [] ∧
      stackUse e evsMid = 0 := by
  have hload := hadm.loaded
  have hmem0 := hadm.memory
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  have hapart_out_st : Apart a.out 8 a.state (beaconStateMinBytes a.preset) := hent.2.2.2.2.2.2.2.2.2.1
  have hapart_out_part : Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
    hent.2.2.2.2.2.2.2.2.2.2.1
  have hcan_read := hadm.readPerm
  have hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj =>
      (hadm.writePerm _ (addr_within_sub hfit_out (off := 0) (by omega) hj)).2
  have hprog_base : e.prog.base = e.base := by rw [himg]; rfl
  have hload_after : e.prog.CodeLoaded (e.state.mem.write64 (addr a.out) 0#64) :=
    codeLoaded_write64_outside hload hprog_base (by rw [himg, ofWords_code_length, Array.length_toList, ← htb])
      a.out 0#64 hfit_out fun p hp hc => hadm.dataApart p hp (by simpa [image, htb] using hc)
  have hmul_bound : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    calc builderMemBytes * builderIndexVal m a + builderMemBytes
        = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
  have hdep_fit : Fits (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) 8 := by
    have : builderDepositEpochOffset + 8 ≤ builderMemBytes := by decide
    unfold builderAddr Fits at *; omega
  have hdep_le : builderDepositEpochOffset + 8 ≤ builderMemBytes := by decide
  have hcan_dep : (e.state.mem.write64 (addr a.out) 0#64).canRead
      (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset)) 8 = true := by
    rw [show builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset =
        a.state + buildersPartOffset m a + (builderMemBytes * builderIndexVal m a + builderDepositEpochOffset) by
      simp [builderAddr, Nat.add_assoc]]
    exact canRead8_write64_of_within e.state.mem a.out (a.state + buildersPartOffset m a)
      (builderMemBytes * buildersCount m a) (builderMemBytes * builderIndexVal m a + builderDepositEpochOffset)
      0#64 hfit_part (by omega)
      (fun p hp => hcan_read p (Or.inr (Or.inl hp)))
  have hcan_fin : (e.state.mem.write64 (addr a.out) 0#64).canRead
      (addr (a.state + finalizedCheckpointEpochOffset a.preset)) 8 = true :=
    canRead8_write64_of_within e.state.mem a.out a.state (beaconStateMinBytes a.preset)
      (finalizedCheckpointEpochOffset a.preset) 0#64 hfit_st (finalized_offset_fits a.preset)
      (fun p hp => hcan_read p (Or.inl hp))
  have hdep_read : (e.state.mem.write64 (addr a.out) 0#64).read64
      (addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset)) =
      BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
    rw [show builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset =
        a.state + buildersPartOffset m a + (builderMemBytes * builderIndexVal m a + builderDepositEpochOffset) by
      simp [builderAddr, Nat.add_assoc]]
    rw [read64_write64_apart e.state.mem a.out (a.state + buildersPartOffset m a)
      (builderMemBytes * buildersCount m a) (builderMemBytes * builderIndexVal m a + builderDepositEpochOffset)
      0#64 hfit_out hfit_part (by omega)
      hapart_out_part]
    rw [show a.state + buildersPartOffset m a + (builderMemBytes * builderIndexVal m a + builderDepositEpochOffset) =
        builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset by
      simp [builderAddr, Nat.add_assoc]]
    exact read64_eq_u64At e.state.mem m hmem0 _
  have hfin_read : (e.state.mem.write64 (addr a.out) 0#64).read64
      (addr (a.state + finalizedCheckpointEpochOffset a.preset)) =
      BitVec.ofNat 64 (finalizedCheckpointEpoch m a) := by
    rw [read64_write64_apart e.state.mem a.out a.state (beaconStateMinBytes a.preset)
      (finalizedCheckpointEpochOffset a.preset) 0#64 hfit_out hfit_st (finalized_offset_fits a.preset) hapart_out_st]
    exact read64_eq_u64At e.state.mem m hmem0 _
  have hdep_lt : builderDepositEpoch m a (builderIndexVal m a) < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  have hfin_lt : finalizedCheckpointEpoch m a < 2 ^ 64 := IsActiveBuilder.u64At_lt m _
  cases hp : a.preset
  · -- Mainnet mid (10..18)
    have hs_pc' : sPre.pc = e.base + BitVec.ofNat 64 (4 * 10) := by simpa [hp, midBase] using hs_pc
    -- 10: mov x10, #0x60
    have hf10 : e.prog.fetchMem sPre.mem sPre.pc = some iMov60 := by
      rw [hs_mem, hs_pc', fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 10 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m10
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst iMov60 sPre := ⟨_, rfl⟩
    have hs11_st := step_movz e.prog sPre 10#5 (by decide) 0x60#16
    rw [← hs11] at hs11_st
    obtain ⟨hs11_pc_raw, hs11_mem_raw, hs11_run_raw, hs11_sp_raw, _, hs11_x10_raw, hs11_reg⟩ := hs11_st
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [hs11_pc_raw, hs_pc']; exact pc_step e.base 10
    have hs11_mem : s11.mem = e.state.mem := hs11_mem_raw.trans hs_mem
    have hs11_run : s11.status = .Running := hs11_run_raw.trans hs_run
    have hs11_sp : s11.sp = e.state.sp := hs11_sp_raw.trans hs_sp
    -- 11: madd x9, x1, x10, x9
    have hs11_x9 : s11.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hs11_reg 9#5 (by decide), hs_x9]
    have hs11_x1 : s11.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs11_reg 1#5 (by decide), hs_x1]
    have hf11 : e.prog.fetchMem s11.mem s11.pc = some iMadd := by
      rw [hs11_mem, hs11_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 11 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m11
    obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst iMadd s11 := ⟨_, rfl⟩
    have hs12_st := step_madd e.prog s11 9#5 1#5 10#5 9#5 (by decide)
    rw [← hs12] at hs12_st
    obtain ⟨hs12_pc_raw, hs12_mem_raw, hs12_run_raw, hs12_sp_raw, _, hs12_x9_raw, hs12_reg⟩ := hs12_st
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [hs12_pc_raw, hs11_pc]; exact pc_step e.base 11
    have hs12_mem : s12.mem = e.state.mem := hs12_mem_raw.trans hs11_mem
    have hs12_run : s12.status = .Running := hs12_run_raw.trans hs11_run
    have hs12_sp : s12.sp = e.state.sp := hs12_sp_raw.trans hs11_sp
    have hs12_x9 : s12.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs12_x9_raw, hs11_x9, hs11_x1, hs11_x10_raw]
      change BitVec.ofNat 64 (a.state + buildersPartOffset m a) +
          BitVec.ofNat 64 (builderIndexVal m a) * (0x60#16).setWidth 64 =
        BitVec.ofNat 64 (a.state + buildersPartOffset m a + builderMemBytes * builderIndexVal m a)
      rw [show ((0x60#16 : BitVec 16).setWidth 64) = BitVec.ofNat 64 builderMemBytes from rfl,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]
    -- 12: str xzr, [x2]
    have hs12_x2 : s12.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs12_reg 2#5 (by decide), hs11_reg 2#5 (by decide), hs_x2]
    have hea12 : s12.readReg64 (.gpr 2#5) + 0#64 = addr a.out := by rw [hs12_x2, BitVec.add_zero]
    have hf12 : e.prog.fetchMem s12.mem s12.pc = some iStrZero := by
      rw [hs12_mem, hs12_pc, fetch_at e .mainnet e.state.mem (hp ▸ himg) hload 12 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m12
    obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst iStrZero s12 := ⟨_, rfl⟩
    have hs13_st := step_str_xzr e.prog s12 2#5 _ hea12 (by rw [hs12_mem]; exact hcanW_out)
    rw [← hs13] at hs13_st
    obtain ⟨hs13_pc_raw, hs13_mem_raw, hs13_run_raw, hs13_sp_raw, _, hs13_reg⟩ := hs13_st
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by rw [hs13_pc_raw, hs12_pc]; exact pc_step e.base 12
    have hs13_mem : s13.mem = e.state.mem.write64 (addr a.out) 0#64 := by rw [hs13_mem_raw, hs12_mem]
    have hs13_run : s13.status = .Running := hs13_run_raw.trans hs12_run
    have hs13_sp : s13.sp = e.state.sp := hs13_sp_raw.trans hs12_sp
    -- 13: ldr x10, [x9, #0x50]
    have hs13_x9 : s13.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs13_reg 9#5, hs12_x9]
    have hea13 : s13.readReg64 (.gpr 9#5) + 0x50#64 = addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) := by
      rw [hs13_x9, show (0x50#64 : BitVec 64) = BitVec.ofNat 64 builderDepositEpochOffset from rfl]
      exact addr_add_nat _ _ (by unfold Fits at hdep_fit; omega)
    have hf13 : e.prog.fetchMem s13.mem s13.pc = some iLdrDep := by
      rw [hs13_mem, hs13_pc, fetch_at e .mainnet _ (hp ▸ himg) hload_after 13 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m13
    obtain ⟨s14, hs14⟩ : ∃ s14, s14 = e.prog.evalInst iLdrDep s13 := ⟨_, rfl⟩
    have hs14_st := step_ldr_off e.prog s13 10#5 9#5 (by decide) 0x50#64 _ hea13 (by rw [hs13_mem]; exact hcan_dep)
    rw [← hs14] at hs14_st
    obtain ⟨hs14_pc_raw, hs14_mem_raw, hs14_run_raw, hs14_sp_raw, _, hs14_x10_raw, hs14_reg⟩ := hs14_st
    have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 14) := by rw [hs14_pc_raw, hs13_pc]; exact pc_step e.base 13
    have hs14_mem : s14.mem = e.state.mem.write64 (addr a.out) 0#64 := hs14_mem_raw.trans hs13_mem
    have hs14_run : s14.status = .Running := hs14_run_raw.trans hs13_run
    have hs14_sp : s14.sp = e.state.sp := hs14_sp_raw.trans hs13_sp
    have hs14_x10 : s14.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs14_x10_raw, hs13_mem, hdep_read]
    -- 14: movz x16, #0x1c0
    have hf14 : e.prog.fetchMem s14.mem s14.pc = some imMovzFin := by
      rw [hs14_mem, hs14_pc, fetch_at e .mainnet _ (hp ▸ himg) hload_after 14 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m14
    obtain ⟨s15, hs15⟩ : ∃ s15, s15 = e.prog.evalInst imMovzFin s14 := ⟨_, rfl⟩
    have hs15_st := step_movz e.prog s14 16#5 (by decide) 0x01c0#16
    rw [← hs15] at hs15_st
    obtain ⟨hs15_pc_raw, hs15_mem_raw, hs15_run_raw, hs15_sp_raw, _, hs15_x16_raw, hs15_reg⟩ := hs15_st
    have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 15) := by rw [hs15_pc_raw, hs14_pc]; exact pc_step e.base 14
    have hs15_mem : s15.mem = e.state.mem.write64 (addr a.out) 0#64 := hs15_mem_raw.trans hs14_mem
    have hs15_run : s15.status = .Running := hs15_run_raw.trans hs14_run
    have hs15_sp : s15.sp = e.state.sp := hs15_sp_raw.trans hs14_sp
    -- 15: movk x16, #0x29, lsl #16
    have hf15 : e.prog.fetchMem s15.mem s15.pc = some imMovk := by
      rw [hs15_mem, hs15_pc, fetch_at e .mainnet _ (hp ▸ himg) hload_after 15 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m15
    obtain ⟨s16, hs16⟩ : ∃ s16, s16 = e.prog.evalInst imMovk s15 := ⟨_, rfl⟩
    have hs16_st := step_movk16 e.prog s15 16#5 (by decide) 0x0029#16
    rw [← hs16] at hs16_st
    obtain ⟨hs16_pc_raw, hs16_mem_raw, hs16_run_raw, hs16_sp_raw, _, hs16_x16_raw, hs16_reg⟩ := hs16_st
    have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (4 * 16) := by rw [hs16_pc_raw, hs15_pc]; exact pc_step e.base 15
    have hs16_mem : s16.mem = e.state.mem.write64 (addr a.out) 0#64 := hs16_mem_raw.trans hs15_mem
    have hs16_run : s16.status = .Running := hs16_run_raw.trans hs15_run
    have hs16_sp : s16.sp = e.state.sp := hs16_sp_raw.trans hs15_sp
    have hs16_x16 : s16.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (finalizedCheckpointEpochOffset .mainnet) := by
      rw [hs16_x16_raw, hs15_x16_raw]; decide
    -- 16: ldr x11, [x0, x16]
    have hs16_x0 : s16.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs16_reg 0#5 (by decide), hs15_reg 0#5 (by decide), hs14_reg 0#5 (by decide),
        hs13_reg 0#5, hs12_reg 0#5 (by decide), hs11_reg 0#5 (by decide), hs_x0]
    have hea16 : s16.readReg64 (.gpr 0#5) + s16.readReg64 (.gpr 16#5) = addr (a.state + finalizedCheckpointEpochOffset .mainnet) := by
      rw [hs16_x0, hs16_x16]
      exact addr_add_nat _ _ (by have := finalized_offset_fits .mainnet; unfold Fits at hfit_st; rw [hp] at hfit_st; omega)
    have hf16 : e.prog.fetchMem s16.mem s16.pc = some imLdrFin := by
      rw [hs16_mem, hs16_pc, fetch_at e .mainnet _ (hp ▸ himg) hload_after 16 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m16
    obtain ⟨s17, hs17⟩ : ∃ s17, s17 = e.prog.evalInst imLdrFin s16 := ⟨_, rfl⟩
    have hs17_st := step_ldr_reg e.prog s16 11#5 0#5 16#5 (by decide) _ hea16 (by rw [hs16_mem, ← hp]; exact hcan_fin)
    rw [← hs17] at hs17_st
    obtain ⟨hs17_pc_raw, hs17_mem_raw, hs17_run_raw, hs17_sp_raw, _, hs17_x11_raw, hs17_reg⟩ := hs17_st
    have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * 17) := by rw [hs17_pc_raw, hs16_pc]; exact pc_step e.base 16
    have hs17_mem : s17.mem = e.state.mem.write64 (addr a.out) 0#64 := hs17_mem_raw.trans hs16_mem
    have hs17_run : s17.status = .Running := hs17_run_raw.trans hs16_run
    have hs17_sp : s17.sp = e.state.sp := hs17_sp_raw.trans hs16_sp
    have hs17_x11 : s17.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (finalizedCheckpointEpoch m a) := by
      rw [hs17_x11_raw, hs16_mem, ← hp, hfin_read]
    -- 17: cmp x10, x11
    have hs17_x10 : s17.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs17_reg 10#5 (by decide), hs16_reg 10#5 (by decide), hs15_reg 10#5 (by decide), hs14_x10]
    have hf17 : e.prog.fetchMem s17.mem s17.pc = some iCmpDep := by
      rw [hs17_mem, hs17_pc, fetch_at e .mainnet _ (hp ▸ himg) hload_after 17 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m17
    obtain ⟨s18, hs18⟩ : ∃ s18, s18 = e.prog.evalInst iCmpDep s17 := ⟨_, rfl⟩
    have hs18_st := step_cmp_subs e.prog s17 10#5 11#5
    rw [← hs18] at hs18_st
    obtain ⟨hs18_pc_raw, hs18_mem_raw, hs18_run_raw, hs18_sp_raw, hs18_ps_raw, hs18_reg⟩ := hs18_st
    have hs18_pc : s18.pc = e.base + BitVec.ofNat 64 (4 * 18) := by rw [hs18_pc_raw, hs17_pc]; exact pc_step e.base 17
    have hs18_mem : s18.mem = e.state.mem.write64 (addr a.out) 0#64 := hs18_mem_raw.trans hs17_mem
    have hs18_run : s18.status = .Running := hs18_run_raw.trans hs17_run
    have hs18_sp : s18.sp = e.state.sp := hs18_sp_raw.trans hs17_sp
    have hs18_c : s18.pstate.c = decide (finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs18_ps_raw, addWithCarry64_sub_c, hs17_x10, hs17_x11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdep_lt, Nat.mod_eq_of_lt hfin_lt]
    -- 18: b.hs +0x14
    have hf18 : e.prog.fetchMem s18.mem s18.pc = some iBhsOk := by
      rw [hs18_mem, hs18_pc, fetch_at e .mainnet _ (hp ▸ himg) hload_after 18 (by simp [presetWords_size])]
      simpa [presetWords] using dec_m18
    obtain ⟨s19, hs19⟩ : ∃ s19, s19 = e.prog.evalInst iBhsOk s18 := ⟨_, rfl⟩
    have hs19_st := step_bcond_cs e.prog s18 0x14#64
    rw [← hs19] at hs19_st
    obtain ⟨hs19_pc_raw, hs19_mem_raw, hs19_run_raw, hs19_sp_raw, _, hs19_reg⟩ := hs19_st
    have hs19_pc : s19.pc = (if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
        then e.base + BitVec.ofNat 64 (4 * (tailBase .mainnet + 4))
        else e.base + BitVec.ofNat 64 (4 * (tailBase .mainnet + 0))) := by
      rw [hs19_pc_raw, hs18_c, hs18_pc]
      by_cases hdep : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
      · simp only [hdep, decide_true, ↓reduceIte, tailBase]
        rw [show (0x14#64 : BitVec 64) = BitVec.ofNat 64 (4 * 5) from rfl, pc_jump]
      · simp only [hdep, decide_false, Bool.false_eq_true, ↓reduceIte, tailBase]
        exact pc_step e.base 18
    have hs19_mem : s19.mem = e.state.mem.write64 (addr a.out) 0#64 := hs19_mem_raw.trans hs18_mem
    have hs19_run : s19.status = .Running := hs19_run_raw.trans hs18_run
    have hs19_sp : s19.sp = e.state.sp := hs19_sp_raw.trans hs18_sp
    have hs19_other : ∀ k : BitVec 5, k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 → k ≠ 16#5 →
        s19.readReg64 (.gpr k) = sPre.readReg64 (.gpr k) := by
      intro k hk9 hk10 hk11 hk16
      rw [hs19_reg k, hs18_reg k, hs17_reg k hk11, hs16_reg k hk16, hs15_reg k hk16,
        hs14_reg k hk10, hs13_reg k, hs12_reg k hk9, hs11_reg k hk10]
    have hev10 : e.mkEvent iMov60 sPre = ⟨sPre.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs_sp]
    have hev11 : e.mkEvent iMadd s11 = ⟨s11.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs11_sp]
    have hev12 : e.mkEvent iStrZero s12 = ⟨s12.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs12_sp, hea12]
    have hev13 : e.mkEvent iLdrDep s13 = ⟨s13.pc, e.state.sp, [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs13_sp, hea13]
    have hev14 : e.mkEvent imMovzFin s14 = ⟨s14.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs14_sp]
    have hev15 : e.mkEvent imMovk s15 = ⟨s15.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs15_sp]
    have hev16 : e.mkEvent imLdrFin s16 = ⟨s16.pc, e.state.sp, [⟨false, addr (a.state + finalizedCheckpointEpochOffset .mainnet), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode, extendVal]; rw [hs16_sp]; simp [hea16]
    have hev17 : e.mkEvent iCmpDep s17 = ⟨s17.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs17_sp]
    have hev18 : e.mkEvent iBhsOk s18 = ⟨s18.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs18_sp]
    let evsMid := [e.mkEvent iMov60 sPre, e.mkEvent iMadd s11, e.mkEvent iStrZero s12,
      e.mkEvent iLdrDep s13, e.mkEvent imMovzFin s14, e.mkEvent imMovk s15,
      e.mkEvent imLdrFin s16, e.mkEvent iCmpDep s17, e.mkEvent iBhsOk s18]
    have hs19_x2 : s19.readReg64 (.gpr 2#5) = addr a.out :=
      hs19_other 2#5 (by decide) (by decide) (by decide) (by decide) |>.trans hs_x2
    have hs19_x9 : s19.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs19_reg 9#5, hs18_reg 9#5, hs17_reg 9#5 (by decide), hs16_reg 9#5 (by decide),
        hs15_reg 9#5 (by decide), hs14_reg 9#5 (by decide), hs13_x9]
    have hs19_saved : ∀ k, 19 ≤ k → k ≤ 29 → s19.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne9  : BitVec.ofNat 5 k ≠ 9#5  := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne11 : BitVec.ofNat 5 k ≠ 11#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      exact (hs19_other _ hne9 hne10 hne11 hne16).trans (hs_saved k hk1 hk2)
    have hs19_x18 : s19.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
      (hs19_other 18#5 (by decide) (by decide) (by decide) (by decide)).trans hs_x18
    have hs19_x30 : s19.readReg64 (.gpr 30#5) = ret e :=
      (hs19_other 30#5 (by decide) (by decide) (by decide) (by decide)).trans hs_x30
    have hwalk_mid : ∀ evsRest f, DWalk e.prog e.mkEvent 0 s19 f evsRest →
        DWalk e.prog e.mkEvent 0 sPre f (evsMid ++ evsRest) := by
      intro evsRest f hwalk
      apply dwalk_step_nc hs_run hf10 rfl rfl; rw [← hs11]
      apply dwalk_step_nc hs11_run hf11 rfl rfl; rw [← hs12]
      apply dwalk_step_nc hs12_run hf12 rfl rfl; rw [← hs13]
      apply dwalk_step_nc hs13_run hf13 rfl rfl; rw [← hs14]
      apply dwalk_step_nc hs14_run hf14 rfl rfl; rw [← hs15]
      apply dwalk_step_nc hs15_run hf15 rfl rfl; rw [← hs16]
      apply dwalk_step_nc hs16_run hf16 rfl rfl; rw [← hs17]
      apply dwalk_step_nc hs17_run hf17 rfl rfl; rw [← hs18]
      apply dwalk_step_nc hs18_run hf18 rfl rfl; rw [← hs19]
      exact hwalk
    have hlen_mid : evsMid.length = 9 := by
      simp [evsMid]
    have hacc_mid : evsMid.flatMap Event.accesses =
        [⟨true, addr a.out, 8⟩,
         ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset), 8⟩,
         ⟨false, addr (a.state + finalizedCheckpointEpochOffset .mainnet), 8⟩] := by
      simp [evsMid, hev10, hev11, hev12, hev13, hev14, hev15, hev16, hev17, hev18]
    have hcalls_mid : calls e evsMid = [] := by
      simp [evsMid, calls, hev10, hev11, hev12, hev13, hev14, hev15, hev16, hev17, hev18]
    have hstack_mid : stackUse e evsMid = 0 :=
      stackUse_eq_zero_of_sp e evsMid (by simp [evsMid, hev10, hev11, hev12, hev13, hev14, hev15, hev16, hev17, hev18])
    exact ⟨s19, evsMid, hs19_run, hs19_mem, hs19_sp, hs19_pc, hs19_x2, hs19_x9,
      hs19_saved, hs19_x18, hs19_x30, hwalk_mid, hlen_mid, hacc_mid, hcalls_mid, hstack_mid⟩
  · -- Minimal mid (6..12)
    have hs_pc' : sPre.pc = e.base + BitVec.ofNat 64 (4 * 6) := by simpa [hp, midBase] using hs_pc
    -- 6: mov x10, #0x60
    have hf6 : e.prog.fetchMem sPre.mem sPre.pc = some iMov60 := by
      rw [hs_mem, hs_pc', fetch_at e .minimal e.state.mem (hp ▸ himg) hload 6 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iMov60 sPre := ⟨_, rfl⟩
    have hs7_st := step_movz e.prog sPre 10#5 (by decide) 0x60#16
    rw [← hs7] at hs7_st
    obtain ⟨hs7_pc_raw, hs7_mem_raw, hs7_run_raw, hs7_sp_raw, _, hs7_x10_raw, hs7_reg⟩ := hs7_st
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc_raw, hs_pc']; exact pc_step e.base 6
    have hs7_mem : s7.mem = e.state.mem := hs7_mem_raw.trans hs_mem
    have hs7_run : s7.status = .Running := hs7_run_raw.trans hs_run
    have hs7_sp : s7.sp = e.state.sp := hs7_sp_raw.trans hs_sp
    -- 7: madd x9, x1, x10, x9
    have hs7_x9 : s7.readReg64 (.gpr 9#5) = addr (a.state + buildersPartOffset m a) := by
      rw [hs7_reg 9#5 (by decide), hs_x9]
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (builderIndexVal m a) := by
      rw [hs7_reg 1#5 (by decide), hs_x1]
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some iMadd := by
      rw [hs7_mem, hs7_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hload 7 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iMadd s7 := ⟨_, rfl⟩
    have hs8_st := step_madd e.prog s7 9#5 1#5 10#5 9#5 (by decide)
    rw [← hs8] at hs8_st
    obtain ⟨hs8_pc_raw, hs8_mem_raw, hs8_run_raw, hs8_sp_raw, _, hs8_x9_raw, hs8_reg⟩ := hs8_st
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc_raw, hs7_pc]; exact pc_step e.base 7
    have hs8_mem : s8.mem = e.state.mem := hs8_mem_raw.trans hs7_mem
    have hs8_run : s8.status = .Running := hs8_run_raw.trans hs7_run
    have hs8_sp : s8.sp = e.state.sp := hs8_sp_raw.trans hs7_sp
    have hs8_x9 : s8.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs8_x9_raw, hs7_x9, hs7_x1, hs7_x10_raw]
      change BitVec.ofNat 64 (a.state + buildersPartOffset m a) +
          BitVec.ofNat 64 (builderIndexVal m a) * (0x60#16).setWidth 64 =
        BitVec.ofNat 64 (a.state + buildersPartOffset m a + builderMemBytes * builderIndexVal m a)
      rw [show ((0x60#16 : BitVec 16).setWidth 64) = BitVec.ofNat 64 builderMemBytes from rfl,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]
    -- 8: str xzr, [x2]
    have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs8_reg 2#5 (by decide), hs7_reg 2#5 (by decide), hs_x2]
    have hea8 : s8.readReg64 (.gpr 2#5) + 0#64 = addr a.out := by rw [hs8_x2, BitVec.add_zero]
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some iStrZero := by
      rw [hs8_mem, hs8_pc, fetch_at e .minimal e.state.mem (hp ▸ himg) hload 8 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iStrZero s8 := ⟨_, rfl⟩
    have hs9_st := step_str_xzr e.prog s8 2#5 _ hea8 (by rw [hs8_mem]; exact hcanW_out)
    rw [← hs9] at hs9_st
    obtain ⟨hs9_pc_raw, hs9_mem_raw, hs9_run_raw, hs9_sp_raw, _, hs9_reg⟩ := hs9_st
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc_raw, hs8_pc]; exact pc_step e.base 8
    have hs9_mem : s9.mem = e.state.mem.write64 (addr a.out) 0#64 := by rw [hs9_mem_raw, hs8_mem]
    have hs9_run : s9.status = .Running := hs9_run_raw.trans hs8_run
    have hs9_sp : s9.sp = e.state.sp := hs9_sp_raw.trans hs8_sp
    -- 9: ldr x10, [x9, #0x50]
    have hs9_x9 : s9.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs9_reg 9#5, hs8_x9]
    have hea9 : s9.readReg64 (.gpr 9#5) + 0x50#64 = addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset) := by
      rw [hs9_x9, show (0x50#64 : BitVec 64) = BitVec.ofNat 64 builderDepositEpochOffset from rfl]
      exact addr_add_nat _ _ (by unfold Fits at hdep_fit; omega)
    have hf9 : e.prog.fetchMem s9.mem s9.pc = some iLdrDep := by
      rw [hs9_mem, hs9_pc, fetch_at e .minimal _ (hp ▸ himg) hload_after 9 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n9
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst iLdrDep s9 := ⟨_, rfl⟩
    have hs10_st := step_ldr_off e.prog s9 10#5 9#5 (by decide) 0x50#64 _ hea9 (by rw [hs9_mem]; exact hcan_dep)
    rw [← hs10] at hs10_st
    obtain ⟨hs10_pc_raw, hs10_mem_raw, hs10_run_raw, hs10_sp_raw, _, hs10_x10_raw, hs10_reg⟩ := hs10_st
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by rw [hs10_pc_raw, hs9_pc]; exact pc_step e.base 9
    have hs10_mem : s10.mem = e.state.mem.write64 (addr a.out) 0#64 := hs10_mem_raw.trans hs9_mem
    have hs10_run : s10.status = .Running := hs10_run_raw.trans hs9_run
    have hs10_sp : s10.sp = e.state.sp := hs10_sp_raw.trans hs9_sp
    have hs10_x10 : s10.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs10_x10_raw, hs9_mem, hdep_read]
    -- 10: ldr x11, [x0, #0x1bc0]
    have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.state := by
      rw [hs10_reg 0#5 (by decide), hs9_reg 0#5, hs8_reg 0#5 (by decide), hs7_reg 0#5 (by decide), hs_x0]
    have hea10 : s10.readReg64 (.gpr 0#5) + 0x1bc0#64 = addr (a.state + finalizedCheckpointEpochOffset .minimal) := by
      rw [hs10_x0, show (0x1bc0#64 : BitVec 64) = BitVec.ofNat 64 (finalizedCheckpointEpochOffset .minimal) from rfl]
      exact addr_add_nat _ _ (by have := finalized_offset_fits .minimal; unfold Fits at hfit_st; rw [hp] at hfit_st; omega)
    have hf10 : e.prog.fetchMem s10.mem s10.pc = some inLdrFin := by
      rw [hs10_mem, hs10_pc, fetch_at e .minimal _ (hp ▸ himg) hload_after 10 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n10
    obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst inLdrFin s10 := ⟨_, rfl⟩
    have hs11_st := step_ldr_off e.prog s10 11#5 0#5 (by decide) 0x1bc0#64 _ hea10 (by rw [hs10_mem, ← hp]; exact hcan_fin)
    rw [← hs11] at hs11_st
    obtain ⟨hs11_pc_raw, hs11_mem_raw, hs11_run_raw, hs11_sp_raw, _, hs11_x11_raw, hs11_reg⟩ := hs11_st
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [hs11_pc_raw, hs10_pc]; exact pc_step e.base 10
    have hs11_mem : s11.mem = e.state.mem.write64 (addr a.out) 0#64 := hs11_mem_raw.trans hs10_mem
    have hs11_run : s11.status = .Running := hs11_run_raw.trans hs10_run
    have hs11_sp : s11.sp = e.state.sp := hs11_sp_raw.trans hs10_sp
    have hs11_x11 : s11.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (finalizedCheckpointEpoch m a) := by
      rw [hs11_x11_raw, hs10_mem, ← hp, hfin_read]
    -- 11: cmp x10, x11
    have hs11_x10 : s11.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs11_reg 10#5 (by decide), hs10_x10]
    have hf11 : e.prog.fetchMem s11.mem s11.pc = some iCmpDep := by
      rw [hs11_mem, hs11_pc, fetch_at e .minimal _ (hp ▸ himg) hload_after 11 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n11
    obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst iCmpDep s11 := ⟨_, rfl⟩
    have hs12_st := step_cmp_subs e.prog s11 10#5 11#5
    rw [← hs12] at hs12_st
    obtain ⟨hs12_pc_raw, hs12_mem_raw, hs12_run_raw, hs12_sp_raw, hs12_ps_raw, hs12_reg⟩ := hs12_st
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [hs12_pc_raw, hs11_pc]; exact pc_step e.base 11
    have hs12_mem : s12.mem = e.state.mem.write64 (addr a.out) 0#64 := hs12_mem_raw.trans hs11_mem
    have hs12_run : s12.status = .Running := hs12_run_raw.trans hs11_run
    have hs12_sp : s12.sp = e.state.sp := hs12_sp_raw.trans hs11_sp
    have hs12_c : s12.pstate.c = decide (finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)) := by
      rw [hs12_ps_raw, addWithCarry64_sub_c, hs11_x10, hs11_x11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdep_lt, Nat.mod_eq_of_lt hfin_lt]
    -- 12: b.hs +0x14
    have hf12 : e.prog.fetchMem s12.mem s12.pc = some iBhsOk := by
      rw [hs12_mem, hs12_pc, fetch_at e .minimal _ (hp ▸ himg) hload_after 12 (by simp [presetWords_size])]
      simpa [presetWords] using dec_n12
    obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst iBhsOk s12 := ⟨_, rfl⟩
    have hs13_st := step_bcond_cs e.prog s12 0x14#64
    rw [← hs13] at hs13_st
    obtain ⟨hs13_pc_raw, hs13_mem_raw, hs13_run_raw, hs13_sp_raw, _, hs13_reg⟩ := hs13_st
    have hs13_pc : s13.pc = (if finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
        then e.base + BitVec.ofNat 64 (4 * (tailBase .minimal + 4))
        else e.base + BitVec.ofNat 64 (4 * (tailBase .minimal + 0))) := by
      rw [hs13_pc_raw, hs12_c, hs12_pc]
      by_cases hdep : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
      · simp only [hdep, decide_true, ↓reduceIte, tailBase]
        rw [show (0x14#64 : BitVec 64) = BitVec.ofNat 64 (4 * 5) from rfl, pc_jump]
      · simp only [hdep, decide_false, Bool.false_eq_true, ↓reduceIte, tailBase]
        exact pc_step e.base 12
    have hs13_mem : s13.mem = e.state.mem.write64 (addr a.out) 0#64 := hs13_mem_raw.trans hs12_mem
    have hs13_run : s13.status = .Running := hs13_run_raw.trans hs12_run
    have hs13_sp : s13.sp = e.state.sp := hs13_sp_raw.trans hs12_sp
    have hs13_other : ∀ k : BitVec 5, k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 →
        s13.readReg64 (.gpr k) = sPre.readReg64 (.gpr k) := by
      intro k hk9 hk10 hk11
      rw [hs13_reg k, hs12_reg k, hs11_reg k hk11, hs10_reg k hk10, hs9_reg k, hs8_reg k hk9, hs7_reg k hk10]
    have hev6 : e.mkEvent iMov60 sPre = ⟨sPre.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs_sp]
    have hev7 : e.mkEvent iMadd s7 = ⟨s7.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs7_sp]
    have hev8 : e.mkEvent iStrZero s8 = ⟨s8.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs8_sp, hea8]
    have hev9 : e.mkEvent iLdrDep s9 = ⟨s9.pc, e.state.sp, [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs9_sp, hea9]
    have hev10 : e.mkEvent inLdrFin s10 = ⟨s10.pc, e.state.sp, [⟨false, addr (a.state + finalizedCheckpointEpochOffset .minimal), 8⟩], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hs10_sp, hea10]
    have hev11 : e.mkEvent iCmpDep s11 = ⟨s11.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs11_sp]
    have hev12 : e.mkEvent iBhsOk s12 = ⟨s12.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hs12_sp]
    let evsMid := [e.mkEvent iMov60 sPre, e.mkEvent iMadd s7, e.mkEvent iStrZero s8,
      e.mkEvent iLdrDep s9, e.mkEvent inLdrFin s10, e.mkEvent iCmpDep s11, e.mkEvent iBhsOk s12]
    have hs13_x2 : s13.readReg64 (.gpr 2#5) = addr a.out :=
      hs13_other 2#5 (by decide) (by decide) (by decide) |>.trans hs_x2
    have hs13_x9 : s13.readReg64 (.gpr 9#5) = addr (builderAddr m a (builderIndexVal m a)) := by
      rw [hs13_reg 9#5, hs12_reg 9#5, hs11_reg 9#5 (by decide), hs10_reg 9#5 (by decide), hs9_x9]
    have hs13_saved : ∀ k, 19 ≤ k → k ≤ 29 → s13.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne9  : BitVec.ofNat 5 k ≠ 9#5  := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne11 : BitVec.ofNat 5 k ≠ 11#5 := by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      exact (hs13_other _ hne9 hne10 hne11).trans (hs_saved k hk1 hk2)
    have hs13_x18 : s13.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
      (hs13_other 18#5 (by decide) (by decide) (by decide)).trans hs_x18
    have hs13_x30 : s13.readReg64 (.gpr 30#5) = ret e :=
      (hs13_other 30#5 (by decide) (by decide) (by decide)).trans hs_x30
    have hwalk_mid : ∀ evsRest f, DWalk e.prog e.mkEvent 0 s13 f evsRest →
        DWalk e.prog e.mkEvent 0 sPre f (evsMid ++ evsRest) := by
      intro evsRest f hwalk
      apply dwalk_step_nc hs_run hf6 rfl rfl; rw [← hs7]
      apply dwalk_step_nc hs7_run hf7 rfl rfl; rw [← hs8]
      apply dwalk_step_nc hs8_run hf8 rfl rfl; rw [← hs9]
      apply dwalk_step_nc hs9_run hf9 rfl rfl; rw [← hs10]
      apply dwalk_step_nc hs10_run hf10 rfl rfl; rw [← hs11]
      apply dwalk_step_nc hs11_run hf11 rfl rfl; rw [← hs12]
      apply dwalk_step_nc hs12_run hf12 rfl rfl; rw [← hs13]
      exact hwalk
    have hlen_mid : evsMid.length = 7 := by
      simp [evsMid]
    have hacc_mid : evsMid.flatMap Event.accesses =
        [⟨true, addr a.out, 8⟩,
         ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderDepositEpochOffset), 8⟩,
         ⟨false, addr (a.state + finalizedCheckpointEpochOffset .minimal), 8⟩] := by
      simp [evsMid, hev6, hev7, hev8, hev9, hev10, hev11, hev12]
    have hcalls_mid : calls e evsMid = [] := by
      simp [evsMid, calls, hev6, hev7, hev8, hev9, hev10, hev11, hev12]
    have hstack_mid : stackUse e evsMid = 0 :=
      stackUse_eq_zero_of_sp e evsMid (by simp [evsMid, hev6, hev7, hev8, hev9, hev10, hev11, hev12])
    exact ⟨s13, evsMid, hs13_run, hs13_mem, hs13_sp, hs13_pc, hs13_x2, hs13_x9,
      hs13_saved, hs13_x18, hs13_x30, hwalk_mid, hlen_mid, hacc_mid, hcalls_mid, hstack_mid⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = runAccesses m a ∧
      evs.length = runSteps m a ∧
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
  have hload := hadm_base.loaded
  have hmem0 := hadm_base.memory
  have hfit_st : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfit_part : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) := hent.2.2.2.2.1
  have hfit_idx : Fits a.builderIndex 8 := hent.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.2.1
  have hapart_out_part : Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) :=
    hent.2.2.2.2.2.2.2.2.2.2.1
  have hcan_read := hadm_base.readPerm
  have hcanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj =>
      (hadm_base.writePerm _ (addr_within_sub hfit_out (off := 0) (by omega) hj)).2
  have hprog_base : e.prog.base = e.base := by rw [himg]; rfl
  have hload_after : e.prog.CodeLoaded (e.state.mem.write64 (addr a.out) 0#64) :=
    codeLoaded_write64_outside hload hprog_base (by rw [himg, ofWords_code_length, Array.length_toList, ← htb])
      a.out 0#64 hfit_out fun p hp hc => hadm_base.dataApart p hp (by simpa [image, htb] using hc)
  obtain ⟨sPre, evsPre, hpre_run, hpre_mem, hpre_sp, hpre_pc, hpre_x0, hpre_x1, hpre_x2, hpre_x9,
      hpre_saved, hpre_x18, hpre_x30, hpre_walk, hpre_len, hpre_acc, hpre_calls, hpre_stack⟩ :=
    eval_prefix e m a hent hadm_base himg hmk hentry
  have htb_lt : tailBase a.preset + 7 < (presetWords a.preset).size := by
    cases a.preset <;> decide
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · -- Branch 1: invalid builder index -> mov x0, #0x1f; ret
    have hpre_pc' : sPre.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 6)) := by
      simpa [hge] using hpre_pc
    have hft6 : e.prog.fetchMem sPre.mem sPre.pc = some iMov31 := by
      rw [hpre_mem, hpre_pc', fetch_at e a.preset e.state.mem himg hload (tailBase a.preset + 6) (by omega)]
      exact dec_t6 a.preset
    obtain ⟨t1, ht1⟩ : ∃ t1, t1 = e.prog.evalInst iMov31 sPre := ⟨_, rfl⟩
    have ht1_st := step_movz e.prog sPre 0#5 (by decide) 0x1f#16
    rw [← ht1] at ht1_st
    obtain ⟨ht1_pc_raw, ht1_mem_raw, ht1_run_raw, ht1_sp_raw, _, ht1_x0_raw, ht1_reg⟩ := ht1_st
    have ht1_pc : t1.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 7)) := by
      rw [ht1_pc_raw, hpre_pc']; exact pc_step e.base (tailBase a.preset + 6)
    have ht1_mem : t1.mem = e.state.mem := ht1_mem_raw.trans hpre_mem
    have ht1_run : t1.status = .Running := ht1_run_raw.trans hpre_run
    have ht1_sp : t1.sp = e.state.sp := ht1_sp_raw.trans hpre_sp
    have hft7 : e.prog.fetchMem t1.mem t1.pc = some iRet := by
      rw [ht1_mem, ht1_pc, fetch_at e a.preset e.state.mem himg hload (tailBase a.preset + 7) htb_lt]
      exact dec_t7 a.preset
    obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet t1 := ⟨_, rfl⟩
    have hf_st := step_ret e.prog t1
    rw [← hf] at hf_st
    obtain ⟨hf_pc_raw, hf_mem_raw, hf_run_raw, hf_sp_raw, hf_reg⟩ := hf_st
    have hf_run : f.status = .Running := hf_run_raw.trans ht1_run
    have hf_pc : f.pc = ret e := by rw [hf_pc_raw, ht1_reg 30#5 (by decide), hpre_x30]
    have hf_mem : f.mem = e.state.mem := hf_mem_raw.trans ht1_mem
    have hf_sp : f.sp = e.state.sp := hf_sp_raw.trans ht1_sp
    have hf_x0 : f.readReg64 (.gpr 0#5) = 0x1f#64 := by rw [hf_reg 0#5, ht1_x0_raw]; rfl
    have hevt0 : e.mkEvent iMov31 sPre = ⟨sPre.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hpre_sp]
    have hevt1 : e.mkEvent iRet t1 = ⟨t1.pc, e.state.sp, [], none⟩ := by
      rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [ht1_sp]
    let evsTail := [e.mkEvent iMov31 sPre, e.mkEvent iRet t1]
    have hwalk_tail : DWalk e.prog e.mkEvent 0 sPre f evsTail := by
      apply dwalk_step_nc hpre_run hft6 rfl rfl; rw [← ht1]
      rw [hf]; exact .last ht1_run hft7 rfl (by rw [← hf]; exact hf_run)
    have hwalk := hpre_walk evsTail f hwalk_tail
    have hacc_all : (evsPre ++ evsTail).flatMap Event.accesses = runAccesses m a := by
      rw [List.flatMap_append, hpre_acc]
      simp [evsTail, hevt0, hevt1, runAccesses, hge]
    have hlen_all : (evsPre ++ evsTail).length = runSteps m a := by
      rw [List.length_append, hpre_len]
      cases hp : a.preset <;> simp [evsTail, runSteps, hp, hge]
    have hcalls_all : calls e (evsPre ++ evsTail) = [] := by
      rw [calls_append, hpre_calls]; simp [evsTail, calls, hevt0, hevt1]
    have hstack_all : stackUse e (evsPre ++ evsTail) = 0 := by
      rw [stackUse_append e evsPre evsTail hpre_stack]
      exact stackUse_eq_zero_of_sp e evsTail (by simp [evsTail, hevt0, hevt1])
    have hst : (project e f (evsPre ++ evsTail)).status = Status.INVALID_VALIDATOR_INDEX := by
      rw [project_status, show argReg 0 = .gpr 0#5 from rfl, hf_x0]; rfl
    have haft : (project e f (evsPre ++ evsTail)).after = m := by
      rw [project_after, hf_mem]; funext p; exact hmem0 p
    have hguar_result : spec.result m a (project e f (evsPre ++ evsTail)).status (project e f (evsPre ++ evsTail)).after := by
      rw [hst, haft, spec_result_eq_error hge]
      exact ⟨rfl, fun _ _ => rfl⟩
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f (evsPre ++ evsTail)) :=
      { result := hguar_result
        writes := by
          intro p hp
          dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
          simp [runAccesses, hge] at hp
        reads := by
          intro p hp
          dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
          simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hp
          rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
          simp only [runAccesses, hge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
          rcases hacc_in with rfl | rfl | rfl <;>
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc <;>
            rcases hp_acc with ⟨j, hj, rfl⟩
          · exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
          · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
          · exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
        unchanged := by
          intro p _ _ _; rw [project_after, hf_mem]; exact hmem0 p
        rollback := fun _ p hst' => False.elim hst'
        noFailedEffects := fun _ => rfl
        calls := by intro c hc; rw [project_calls, hcalls_all] at hc; simp at hc
        stack := by rw [project_stack, hstack_all]; simp [spec, IsActiveBuilder.spec]
        steps := by rw [project_steps, hlen_all]; exact runSteps_le m a
        effects := rfl }
    have hret : Returned e f := by
      refine ⟨hf_pc, hf_sp, ?_, ?_⟩
      · intro k hk1 hk2
        have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        dsimp only [argReg]
        rw [hf_reg _, ht1_reg _ hne0]
        exact hpre_saved k hk1 hk2
      · dsimp only [argReg]; rw [hf_reg _, ht1_reg _ (by decide)]; exact hpre_x18
    exact ⟨f, evsPre ++ evsTail, hwalk, hacc_all, hlen_all, hcalls_all, hstack_all, hguar, hret⟩
  · -- Branch 2 & 3: idx < buildersCount m a
    have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
    have hpre_pc' : sPre.pc = e.base + BitVec.ofNat 64 (4 * midBase a.preset) := by
      simpa [hge] using hpre_pc
    obtain ⟨sMid, evsMid, hmid_run, hmid_mem, hmid_sp, hmid_pc, hmid_x2, hmid_x9,
        hmid_saved, hmid_x18, hmid_x30, hmid_walk, hmid_len, hmid_acc, hmid_calls, hmid_stack⟩ :=
      eval_mid e m a hent hadm_base himg htb hmk hlt sPre hpre_run hpre_mem hpre_sp hpre_pc'
        hpre_x0 hpre_x1 hpre_x2 hpre_x9 hpre_saved hpre_x18 hpre_x30
    by_cases hdep_ge : finalizedCheckpointEpoch m a ≤ builderDepositEpoch m a (builderIndexVal m a)
    · -- Branch 2: deposit >= finalized -> tailBase + 4..5
      have hmid_pc' : sMid.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 4)) := by
        simpa [hdep_ge] using hmid_pc
      have hft4 : e.prog.fetchMem sMid.mem sMid.pc = some iMov0 := by
        rw [hmid_mem, hmid_pc', fetch_at e a.preset _ himg hload_after (tailBase a.preset + 4) (by omega)]
        exact dec_t4 a.preset
      obtain ⟨t1, ht1⟩ : ∃ t1, t1 = e.prog.evalInst iMov0 sMid := ⟨_, rfl⟩
      have ht1_st := step_movz e.prog sMid 0#5 (by decide) 0#16
      rw [← ht1] at ht1_st
      obtain ⟨ht1_pc_raw, ht1_mem_raw, ht1_run_raw, ht1_sp_raw, _, ht1_x0_raw, ht1_reg⟩ := ht1_st
      have ht1_pc : t1.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 5)) := by
        rw [ht1_pc_raw, hmid_pc']; exact pc_step e.base (tailBase a.preset + 4)
      have ht1_mem : t1.mem = e.state.mem.write64 (addr a.out) 0#64 := ht1_mem_raw.trans hmid_mem
      have ht1_run : t1.status = .Running := ht1_run_raw.trans hmid_run
      have ht1_sp : t1.sp = e.state.sp := ht1_sp_raw.trans hmid_sp
      have hft5 : e.prog.fetchMem t1.mem t1.pc = some iRet := by
        rw [ht1_mem, ht1_pc, fetch_at e a.preset _ himg hload_after (tailBase a.preset + 5) (by omega)]
        exact dec_t5 a.preset
      obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet t1 := ⟨_, rfl⟩
      have hf_st := step_ret e.prog t1
      rw [← hf] at hf_st
      obtain ⟨hf_pc_raw, hf_mem_raw, hf_run_raw, hf_sp_raw, hf_reg⟩ := hf_st
      have hf_run : f.status = .Running := hf_run_raw.trans ht1_run
      have hf_pc : f.pc = ret e := by rw [hf_pc_raw, ht1_reg 30#5 (by decide), hmid_x30]
      have hf_mem : f.mem = e.state.mem.write64 (addr a.out) 0#64 := hf_mem_raw.trans ht1_mem
      have hf_sp : f.sp = e.state.sp := hf_sp_raw.trans ht1_sp
      have hf_x0 : f.readReg64 (.gpr 0#5) = 0#64 := by rw [hf_reg 0#5, ht1_x0_raw]; rfl
      have hevt0 : e.mkEvent iMov0 sMid = ⟨sMid.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [hmid_sp]
      have hevt1 : e.mkEvent iRet t1 = ⟨t1.pc, e.state.sp, [], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [ht1_sp]
      let evsTail := [e.mkEvent iMov0 sMid, e.mkEvent iRet t1]
      have hwalk_tail : DWalk e.prog e.mkEvent 0 sMid f evsTail := by
        apply dwalk_step_nc hmid_run hft4 rfl rfl; rw [← ht1]
        rw [hf]
        exact .last ht1_run hft5 rfl (by rw [← hf]; exact hf_run)
      have hwalk := hpre_walk (evsMid ++ evsTail) f (hmid_walk evsTail f hwalk_tail)
      have hacc_all : (evsPre ++ (evsMid ++ evsTail)).flatMap Event.accesses = runAccesses m a := by
        rw [List.flatMap_append, List.flatMap_append, hpre_acc, hmid_acc]
        simp [evsTail, hevt0, hevt1, runAccesses, hge, hdep_ge]
      have hlen_all : (evsPre ++ (evsMid ++ evsTail)).length = runSteps m a := by
        rw [List.length_append, List.length_append, hpre_len, hmid_len]
        cases hp : a.preset <;> simp [evsTail, runSteps, hp, hge, hdep_ge]
      have hcalls_all : calls e (evsPre ++ (evsMid ++ evsTail)) = [] := by
        rw [calls_append, calls_append, hpre_calls, hmid_calls]
        simp [evsTail, calls, hevt0, hevt1]
      have hstack_all : stackUse e (evsPre ++ (evsMid ++ evsTail)) = 0 := by
        rw [stackUse_append e evsPre (evsMid ++ evsTail) hpre_stack,
          stackUse_append e evsMid evsTail hmid_stack]
        exact stackUse_eq_zero_of_sp e evsTail (by simp [evsTail, hevt0, hevt1])
      have hst : (project e f (evsPre ++ (evsMid ++ evsTail))).status = Status.OK := by
        rw [project_status, show argReg 0 = .gpr 0#5 from rfl, hf_x0]; rfl
      have haft : (project e f (evsPre ++ (evsMid ++ evsTail))).after =
          (fun p => (e.state.mem.write64 (addr a.out) 0#64).read8 p) := by
        rw [project_after]; funext p; rw [hf_mem]
      have hguar_result : spec.result m a (project e f (evsPre ++ (evsMid ++ evsTail))).status
          (project e f (evsPre ++ (evsMid ++ evsTail))).after := by
        rw [hst, haft, spec_result_eq_ok hlt]
        have hnot_lt : ¬(builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a ∧
            builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch) := by omega
        simp only [hnot_lt, ↓reduceIte]
        refine ⟨trivial, by decide, ?_⟩
        exact (readLE_write64 e.state.mem a.out 0#64 hfit_out).trans (by decide)
      have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f (evsPre ++ (evsMid ++ evsTail))) :=
        { result := hguar_result
          writes := by
            intro p hp
            dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
            simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at hp
            rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
            simp only [runAccesses, hge, hdep_ge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
            rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl
            · simp at hacc_w
            · simp at hacc_w
            · simp at hacc_w
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (within_of_add hfit_out hj)
            · simp at hacc_w
            · simp at hacc_w
          reads := by
            intro p hp
            dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
            simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at hp
            rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
            simp only [runAccesses, hge, hdep_ge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
            rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
            · simp at hacc_r
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderDepositEpochOffset (by decide) j hj)))
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj))
          unchanged := by
            intro p hnw _ _
            rw [project_after]; dsimp only; rw [hf_mem, read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hmem0 p]
          rollback := fun hnz => absurd hst hnz
          noFailedEffects := fun hnz => absurd hst hnz
          calls := by intro c hc; rw [project_calls, hcalls_all] at hc; simp at hc
          stack := by rw [project_stack, hstack_all]; simp [spec, IsActiveBuilder.spec]
          steps := by rw [project_steps, hlen_all]; exact runSteps_le m a
          effects := rfl }
      have hret : Returned e f := by
        refine ⟨hf_pc, hf_sp, ?_, ?_⟩
        · intro k hk1 hk2
          have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          dsimp only [argReg]
          rw [hf_reg _, ht1_reg _ hne0]
          exact hmid_saved k hk1 hk2
        · dsimp only [argReg]; rw [hf_reg _, ht1_reg _ (by decide)]; exact hmid_x18
      exact ⟨f, evsPre ++ (evsMid ++ evsTail), hwalk, hacc_all, hlen_all, hcalls_all, hstack_all, hguar, hret⟩
    · -- Branch 3: deposit < finalized -> tailBase + 0..5
      have hdep_lt : builderDepositEpoch m a (builderIndexVal m a) < finalizedCheckpointEpoch m a :=
        Nat.lt_of_not_le hdep_ge
      have hmid_pc' : sMid.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 0)) := by
        simpa [hdep_ge] using hmid_pc
      have hmul : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
        calc builderMemBytes * builderIndexVal m a + builderMemBytes
            = builderMemBytes * (builderIndexVal m a + 1) := by rw [Nat.mul_succ]
          _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
      have hwe_fit : Fits (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) 8 := by
        have : builderWithdrawableEpochOffset + 8 ≤ builderMemBytes := by decide
        unfold builderAddr Fits at *; omega
      have hcan_we : sMid.mem.canRead (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) 8 = true := by
        rw [hmid_mem, show builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset =
            a.state + buildersPartOffset m a + (builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset) by
          simp [builderAddr, Nat.add_assoc]]
        exact canRead8_write64_of_within e.state.mem a.out (a.state + buildersPartOffset m a)
          (builderMemBytes * buildersCount m a) (builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset)
          0#64 hfit_part (by unfold builderWithdrawableEpochOffset builderMemBytes; omega)
          (fun p hp => hcan_read p (Or.inr (Or.inl hp)))
      have hwe_read : sMid.mem.read64 (addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset)) =
          BitVec.ofNat 64 (builderWithdrawableEpoch m a (builderIndexVal m a)) := by
        rw [hmid_mem, show builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset =
            a.state + buildersPartOffset m a + (builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset) by
          simp [builderAddr, Nat.add_assoc]]
        rw [read64_write64_apart e.state.mem a.out (a.state + buildersPartOffset m a)
          (builderMemBytes * buildersCount m a) (builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset)
          0#64 hfit_out hfit_part (by unfold builderWithdrawableEpochOffset builderMemBytes; omega)
          hapart_out_part]
        rw [show a.state + buildersPartOffset m a + (builderMemBytes * builderIndexVal m a + builderWithdrawableEpochOffset) =
            builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset by
          simp [builderAddr, Nat.add_assoc]]
        exact read64_eq_u64At e.state.mem m hmem0 _
      -- tb+0: ldr x10, [x9, #0x58]
      have hea_t0 : sMid.readReg64 (.gpr 9#5) + 0x58#64 = addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset) := by
        rw [hmid_x9, show (0x58#64 : BitVec 64) = BitVec.ofNat 64 builderWithdrawableEpochOffset from rfl]
        exact addr_add_nat _ _ (by unfold Fits at hwe_fit; omega)
      have hft0 : e.prog.fetchMem sMid.mem sMid.pc = some iLdrWe := by
        rw [hmid_mem, hmid_pc', fetch_at e a.preset _ himg hload_after (tailBase a.preset + 0) (by omega)]
        exact dec_t0 a.preset
      obtain ⟨t1, ht1⟩ : ∃ t1, t1 = e.prog.evalInst iLdrWe sMid := ⟨_, rfl⟩
      have ht1_st := step_ldr_off e.prog sMid 10#5 9#5 (by decide) 0x58#64 _ hea_t0 hcan_we
      rw [← ht1] at ht1_st
      obtain ⟨ht1_pc_raw, ht1_mem_raw, ht1_run_raw, ht1_sp_raw, _, ht1_x10_raw, ht1_reg⟩ := ht1_st
      have ht1_pc : t1.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 1)) := by
        rw [ht1_pc_raw, hmid_pc']; exact pc_step e.base (tailBase a.preset + 0)
      have ht1_mem : t1.mem = e.state.mem.write64 (addr a.out) 0#64 := ht1_mem_raw.trans hmid_mem
      have ht1_run : t1.status = .Running := ht1_run_raw.trans hmid_run
      have ht1_sp : t1.sp = e.state.sp := ht1_sp_raw.trans hmid_sp
      have ht1_x10 : t1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (builderWithdrawableEpoch m a (builderIndexVal m a)) := by
        rw [ht1_x10_raw, hwe_read]
      -- tb+1: cmn x10, #1
      have hft1 : e.prog.fetchMem t1.mem t1.pc = some iCmnWe := by
        rw [ht1_mem, ht1_pc, fetch_at e a.preset _ himg hload_after (tailBase a.preset + 1) (by omega)]
        exact dec_t1 a.preset
      obtain ⟨t2, ht2⟩ : ∃ t2, t2 = e.prog.evalInst iCmnWe t1 := ⟨_, rfl⟩
      have ht2_st := step_cmn_adds_1 e.prog t1
      rw [← ht2] at ht2_st
      obtain ⟨ht2_pc_raw, ht2_mem_raw, ht2_run_raw, ht2_sp_raw, ht2_ps_raw, ht2_reg⟩ := ht2_st
      have ht2_pc : t2.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 2)) := by
        rw [ht2_pc_raw, ht1_pc]; exact pc_step e.base (tailBase a.preset + 1)
      have ht2_mem : t2.mem = e.state.mem.write64 (addr a.out) 0#64 := ht2_mem_raw.trans ht1_mem
      have ht2_run : t2.status = .Running := ht2_run_raw.trans ht1_run
      have ht2_sp : t2.sp = e.state.sp := ht2_sp_raw.trans ht1_sp
      have ht2_z : t2.pstate.z = decide (builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch) := by
        rw [ht2_ps_raw, addWithCarry64_1_z, ht1_x10, BitVec.toNat_ofNat]
        unfold builderWithdrawableEpoch
        rw [Nat.mod_eq_of_lt (IsActiveBuilder.u64At_lt m _)]
        rfl
      -- tb+2: cset x10, eq
      have hft2 : e.prog.fetchMem t2.mem t2.pc = some iCsetEq := by
        rw [ht2_mem, ht2_pc, fetch_at e a.preset _ himg hload_after (tailBase a.preset + 2) (by omega)]
        exact dec_t2 a.preset
      obtain ⟨t3, ht3⟩ : ∃ t3, t3 = e.prog.evalInst iCsetEq t2 := ⟨_, rfl⟩
      have ht3_st := step_cset_eq_x10 e.prog t2
      rw [← ht3] at ht3_st
      obtain ⟨ht3_pc_raw, ht3_mem_raw, ht3_run_raw, ht3_sp_raw, ht3_x10_raw, ht3_reg⟩ := ht3_st
      have ht3_pc : t3.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 3)) := by
        rw [ht3_pc_raw, ht2_pc]; exact pc_step e.base (tailBase a.preset + 2)
      have ht3_mem : t3.mem = e.state.mem.write64 (addr a.out) 0#64 := ht3_mem_raw.trans ht2_mem
      have ht3_run : t3.status = .Running := ht3_run_raw.trans ht2_run
      have ht3_sp : t3.sp = e.state.sp := ht3_sp_raw.trans ht2_sp
      let outVal : BitVec 64 :=
        if builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch then 1#64 else 0#64
      have ht3_x10 : t3.readReg64 (.gpr 10#5) = outVal := by
        rw [ht3_x10_raw, ht2_z]; simp [outVal]
      -- tb+3: str x10, [x2]
      have ht3_x2 : t3.readReg64 (.gpr 2#5) = addr a.out := by
        rw [ht3_reg 2#5 (by decide), ht2_reg 2#5, ht1_reg 2#5 (by decide), hmid_x2]
      have hea_t3 : t3.readReg64 (.gpr 2#5) + 0#64 = addr a.out := by rw [ht3_x2, BitVec.add_zero]
      have hcanW_t3 : t3.mem.canWrite (addr a.out) 8 = true := by
        rw [ht3_mem]
        exact canWrite8_write64_of_within e.state.mem a.out 0#64 hadm_base.writePerm hfit_out
      have hft3 : e.prog.fetchMem t3.mem t3.pc = some iStrOut := by
        rw [ht3_mem, ht3_pc, fetch_at e a.preset _ himg hload_after (tailBase a.preset + 3) (by omega)]
        exact dec_t3 a.preset
      obtain ⟨t4, ht4⟩ : ∃ t4, t4 = e.prog.evalInst iStrOut t3 := ⟨_, rfl⟩
      have ht4_st := step_str_off e.prog t3 10#5 2#5 0#64 _ outVal hea_t3 ht3_x10 hcanW_t3
      rw [← ht4] at ht4_st
      obtain ⟨ht4_pc_raw, ht4_mem_raw, ht4_run_raw, ht4_sp_raw, ht4_reg⟩ := ht4_st
      have ht4_pc : t4.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 4)) := by
        rw [ht4_pc_raw, ht3_pc]; exact pc_step e.base (tailBase a.preset + 3)
      have ht4_mem : t4.mem = (e.state.mem.write64 (addr a.out) 0#64).write64 (addr a.out) outVal := by
        rw [ht4_mem_raw, ht3_mem]
      have ht4_run : t4.status = .Running := ht4_run_raw.trans ht3_run
      have ht4_sp : t4.sp = e.state.sp := ht4_sp_raw.trans ht3_sp
      have hload_t4 : e.prog.CodeLoaded t4.mem := by
        rw [ht4_mem]
        exact codeLoaded_write64_outside hload_after hprog_base (by rw [himg, ofWords_code_length, Array.length_toList, ← htb])
          a.out outVal hfit_out fun p hp hc => hadm_base.dataApart p hp (by simpa [image, htb] using hc)
      -- tb+4: mov x0, #0
      have hft4 : e.prog.fetchMem t4.mem t4.pc = some iMov0 := by
        rw [ht4_pc, fetch_at e a.preset _ himg hload_t4 (tailBase a.preset + 4) (by omega)]
        exact dec_t4 a.preset
      obtain ⟨t5, ht5⟩ : ∃ t5, t5 = e.prog.evalInst iMov0 t4 := ⟨_, rfl⟩
      have ht5_st := step_movz e.prog t4 0#5 (by decide) 0#16
      rw [← ht5] at ht5_st
      obtain ⟨ht5_pc_raw, ht5_mem_raw, ht5_run_raw, ht5_sp_raw, _, ht5_x0_raw, ht5_reg⟩ := ht5_st
      have ht5_pc : t5.pc = e.base + BitVec.ofNat 64 (4 * (tailBase a.preset + 5)) := by
        rw [ht5_pc_raw, ht4_pc]; exact pc_step e.base (tailBase a.preset + 4)
      have ht5_mem : t5.mem = (e.state.mem.write64 (addr a.out) 0#64).write64 (addr a.out) outVal :=
        ht5_mem_raw.trans ht4_mem
      have ht5_run : t5.status = .Running := ht5_run_raw.trans ht4_run
      have ht5_sp : t5.sp = e.state.sp := ht5_sp_raw.trans ht4_sp
      have hload_t5 : e.prog.CodeLoaded t5.mem := by rw [ht5_mem, ← ht4_mem]; exact hload_t4
      -- tb+5: ret
      have ht5_x30 : t5.readReg64 (.gpr 30#5) = ret e := by
        rw [ht5_reg 30#5 (by decide), ht4_reg 30#5, ht3_reg 30#5 (by decide),
          ht2_reg 30#5, ht1_reg 30#5 (by decide), hmid_x30]
      have hft5 : e.prog.fetchMem t5.mem t5.pc = some iRet := by
        rw [ht5_pc, fetch_at e a.preset _ himg hload_t5 (tailBase a.preset + 5) (by omega)]
        exact dec_t5 a.preset
      obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst iRet t5 := ⟨_, rfl⟩
      have hf_st := step_ret e.prog t5
      rw [← hf] at hf_st
      obtain ⟨hf_pc_raw, hf_mem_raw, hf_run_raw, hf_sp_raw, hf_reg⟩ := hf_st
      have hf_run : f.status = .Running := hf_run_raw.trans ht5_run
      have hf_pc : f.pc = ret e := by rw [hf_pc_raw, ht5_x30]
      have hf_mem : f.mem = (e.state.mem.write64 (addr a.out) 0#64).write64 (addr a.out) outVal :=
        hf_mem_raw.trans ht5_mem
      have hf_sp : f.sp = e.state.sp := hf_sp_raw.trans ht5_sp
      have hf_x0 : f.readReg64 (.gpr 0#5) = 0#64 := by rw [hf_reg 0#5, ht5_x0_raw]; rfl
      have hevt0 : e.mkEvent iLdrWe sMid = ⟨sMid.pc, e.state.sp, [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderWithdrawableEpochOffset), 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [hmid_sp, hea_t0]
      have hevt1 : e.mkEvent iCmnWe t1 = ⟨t1.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [ht1_sp]
      have hevt2 : e.mkEvent iCsetEq t2 = ⟨t2.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [ht2_sp]
      have hevt3 : e.mkEvent iStrOut t3 = ⟨t3.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
        rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget, evalAddrMode]; rw [ht3_sp, hea_t3]
      have hevt4 : e.mkEvent iMov0 t4 = ⟨t4.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [ht4_sp]
      have hevt5 : e.mkEvent iRet t5 = ⟨t5.pc, e.state.sp, [], none⟩ := by rw [hmk]; dsimp only [mkEv, dataAccesses, callTarget]; rw [ht5_sp]
      let evsTail := [e.mkEvent iLdrWe sMid, e.mkEvent iCmnWe t1, e.mkEvent iCsetEq t2,
        e.mkEvent iStrOut t3, e.mkEvent iMov0 t4, e.mkEvent iRet t5]
      have hwalk_tail : DWalk e.prog e.mkEvent 0 sMid f evsTail := by
        apply dwalk_step_nc hmid_run hft0 rfl rfl; rw [← ht1]
        apply dwalk_step_nc ht1_run hft1 rfl rfl; rw [← ht2]
        apply dwalk_step_nc ht2_run hft2 rfl rfl; rw [← ht3]
        apply dwalk_step_nc ht3_run hft3 rfl rfl; rw [← ht4]
        apply dwalk_step_nc ht4_run hft4 rfl rfl; rw [← ht5]
        rw [hf]
        exact .last ht5_run hft5 rfl (by rw [← hf]; exact hf_run)
      have hwalk := hpre_walk (evsMid ++ evsTail) f (hmid_walk evsTail f hwalk_tail)
      have hacc_all : (evsPre ++ (evsMid ++ evsTail)).flatMap Event.accesses = runAccesses m a := by
        rw [List.flatMap_append, List.flatMap_append, hpre_acc, hmid_acc]
        simp [evsTail, hevt0, hevt1, hevt2, hevt3, hevt4, hevt5, runAccesses, hge, hdep_ge]
      have hlen_all : (evsPre ++ (evsMid ++ evsTail)).length = runSteps m a := by
        rw [List.length_append, List.length_append, hpre_len, hmid_len]
        cases hp : a.preset <;> simp [evsTail, runSteps, hp, hge, hdep_ge]
      have hcalls_all : calls e (evsPre ++ (evsMid ++ evsTail)) = [] := by
        rw [calls_append, calls_append, hpre_calls, hmid_calls]
        simp [evsTail, calls, hevt0, hevt1, hevt2, hevt3, hevt4, hevt5]
      have hstack_all : stackUse e (evsPre ++ (evsMid ++ evsTail)) = 0 := by
        rw [stackUse_append e evsPre (evsMid ++ evsTail) hpre_stack,
          stackUse_append e evsMid evsTail hmid_stack]
        exact stackUse_eq_zero_of_sp e evsTail (by simp [evsTail, hevt0, hevt1, hevt2, hevt3, hevt4, hevt5])
      have hst : (project e f (evsPre ++ (evsMid ++ evsTail))).status = Status.OK := by
        rw [project_status, show argReg 0 = .gpr 0#5 from rfl, hf_x0]; rfl
      have haft : (project e f (evsPre ++ (evsMid ++ evsTail))).after =
          (fun p => ((e.state.mem.write64 (addr a.out) 0#64).write64 (addr a.out) outVal).read8 p) := by
        rw [project_after]; funext p; rw [hf_mem]
      have hguar_result : spec.result m a (project e f (evsPre ++ (evsMid ++ evsTail))).status
          (project e f (evsPre ++ (evsMid ++ evsTail))).after := by
        rw [hst, haft, spec_result_eq_ok hlt]
        refine ⟨rfl, ?_, ?_⟩
        · by_cases hwe : builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch <;>
            simp [hdep_lt, hwe]
        · change u64At (fun p => ((e.state.mem.write64 (addr a.out) 0#64).write64 (addr a.out) outVal).read8 p) a.out = _
          rw [readLE_write64 _ a.out outVal hfit_out]
          by_cases hwe : builderWithdrawableEpoch m a (builderIndexVal m a) = farFutureEpoch <;>
            simp [outVal, hdep_lt, hwe]
      have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f (evsPre ++ (evsMid ++ evsTail))) :=
        { result := hguar_result
          writes := by
            intro p hp
            dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
            simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at hp
            rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_w⟩, hp_acc⟩, _⟩
            simp only [runAccesses, hge, hdep_ge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
            rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp at hacc_w
            · simp at hacc_w
            · simp at hacc_w
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (within_of_add hfit_out hj)
            · simp at hacc_w
            · simp at hacc_w
            · simp at hacc_w
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (within_of_add hfit_out hj)
          reads := by
            intro p hp
            dsimp only [project, dataBytes] at hp; rw [hacc_all] at hp
            simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at hp
            rcases hp with ⟨⟨acc, ⟨hacc_in, hacc_r⟩, hp_acc⟩, _⟩
            simp only [runAccesses, hge, hdep_ge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hacc_in
            rcases hacc_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inr (Or.inr (within_of_add hfit_idx hj)))
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inl (within_state_field a hfit_st (buildersOffset a.preset) (builders_offset_fits a.preset) j hj))
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inl (within_state_field a hfit_st (buildersCountOffset a.preset) (builders_count_offset_fits a.preset) j hj))
            · simp at hacc_r
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderDepositEpochOffset (by decide) j hj)))
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj))
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
              rcases hp_acc with ⟨j, hj, rfl⟩
              exact Or.inl (Or.inr (Or.inl (within_builder_field m a hfit_part hlt builderWithdrawableEpochOffset (by decide) j hj)))
            · simp at hacc_r
          unchanged := by
            intro p hnw _ _
            rw [project_after]; dsimp only
            rw [hf_mem,
              read8_write64_outside _ a.out hfit_out _ p hnw,
              read8_write64_outside e.state.mem a.out hfit_out _ p hnw, hmem0 p]
          rollback := fun hnz => absurd hst hnz
          noFailedEffects := fun hnz => absurd hst hnz
          calls := by intro c hc; rw [project_calls, hcalls_all] at hc; simp at hc
          stack := by rw [project_stack, hstack_all]; simp [spec, IsActiveBuilder.spec]
          steps := by rw [project_steps, hlen_all]; exact runSteps_le m a
          effects := rfl }
      have hret : Returned e f := by
        refine ⟨hf_pc, hf_sp, ?_, ?_⟩
        · intro k hk1 hk2
          have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          have hne10 : BitVec.ofNat 5 k ≠ 10#5 := by
            intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
          dsimp only [argReg]
          rw [hf_reg _, ht5_reg _ hne0, ht4_reg _, ht3_reg _ hne10, ht2_reg _, ht1_reg _ hne10]
          exact hmid_saved k hk1 hk2
        · dsimp only [argReg]; rw [hf_reg _, ht5_reg _ (by decide), ht4_reg _, ht3_reg _ (by decide), ht2_reg _, ht1_reg _ (by decide)]; exact hmid_x18
      exact ⟨f, evsPre ++ (evsMid ++ evsTail), hwalk, hacc_all, hlen_all, hcalls_all, hstack_all, hguar, hret⟩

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
  have hfit_st := hent1.2.1
  have hfit_part := hent1.2.2.2.2.1
  have hfit_idx := hent1.2.2.2.2.2.2.1
  have hidx_eq : builderIndexVal m₁ a = builderIndexVal m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    exact hmem_agree _ (Or.inr (Or.inr (within_of_add hfit_idx hj))) id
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
  have hacc_eq : runAccesses m₁ a = runAccesses m₂ a := by
    unfold runAccesses
    rw [hidx_eq, hcnt_eq]
    by_cases hge : buildersCount m₂ a ≤ builderIndexVal m₂ a
    · simp only [hge, ↓reduceIte]
    · have hlt1 : builderIndexVal m₁ a < buildersCount m₁ a := by omega
      have hdep_eq : builderDepositEpoch m₁ a (builderIndexVal m₁ a) = builderDepositEpoch m₂ a (builderIndexVal m₂ a) := by
        unfold builderDepositEpoch; rw [hidx_eq, hba_eq]
        apply u64At_eq_of_agree
        intro j hj

        exact hmem_agree _ (Or.inr (Or.inl (by
          have hw := within_builder_field m₁ a hfit_part hlt1 builderDepositEpochOffset (by decide) j hj
          rwa [hidx_eq, hba_eq] at hw))) id
      have hfin_eq : finalizedCheckpointEpoch m₁ a = finalizedCheckpointEpoch m₂ a := by
        apply u64At_eq_of_agree
        intro j hj
        exact hmem_agree _ (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj)) id
      have hdep_eq' : builderDepositEpoch m₁ a (builderIndexVal m₂ a) = builderDepositEpoch m₂ a (builderIndexVal m₂ a) :=
        (congrArg (builderDepositEpoch m₁ a) hidx_eq.symm).trans hdep_eq
      simp only [hge, ↓reduceIte, hfin_eq, hba_eq, hdep_eq']
  have hlen_eq : runSteps m₁ a = runSteps m₂ a := by
    unfold runSteps
    rw [hidx_eq, hcnt_eq]
    by_cases hge : buildersCount m₂ a ≤ builderIndexVal m₂ a
    · simp only [hge, ↓reduceIte]
    · have hlt1 : builderIndexVal m₁ a < buildersCount m₁ a := by omega
      have hdep_eq : builderDepositEpoch m₁ a (builderIndexVal m₁ a) = builderDepositEpoch m₂ a (builderIndexVal m₂ a) := by
        unfold builderDepositEpoch; rw [hidx_eq, hba_eq]
        apply u64At_eq_of_agree
        intro j hj

        exact hmem_agree _ (Or.inr (Or.inl (by
          have hw := within_builder_field m₁ a hfit_part hlt1 builderDepositEpochOffset (by decide) j hj
          rwa [hidx_eq, hba_eq] at hw))) id
      have hfin_eq : finalizedCheckpointEpoch m₁ a = finalizedCheckpointEpoch m₂ a := by
        apply u64At_eq_of_agree
        intro j hj
        exact hmem_agree _ (Or.inl (within_state_field a hfit_st (finalizedCheckpointEpochOffset a.preset) (finalized_offset_fits a.preset) j hj)) id
      have hdep_eq' : builderDepositEpoch m₁ a (builderIndexVal m₂ a) = builderDepositEpoch m₂ a (builderIndexVal m₂ a) :=
        (congrArg (builderDepositEpoch m₁ a) hidx_eq.symm).trans hdep_eq
      simp only [hge, ↓reduceIte, hfin_eq, hdep_eq']
  have hacc_evs : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hacc_eq]
  have hreads : (project e₁ f₁' evs1).reads = (project e₂ f₂' evs2).reads := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_evs
  have hwrites : (project e₁ f₁' evs1).writes = (project e₂ f₂' evs2).writes := by
    dsimp only [project]; exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_evs
  have hcalls : (project e₁ f₁' evs1).calls = (project e₂ f₂' evs2).calls := by
    dsimp only [project]; rw [hcalls1, hcalls2]
  have hsteps : (project e₁ f₁' evs1).steps = (project e₂ f₂' evs2).steps := by
    dsimp only [project]; rw [hlen1, hlen2, hlen_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
         (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem : Arm64.Memory :=
  nvBaseMem.write64 (addr (0x100000 + buildersOffset .minimal)) (BitVec.ofNat 64 (beaconStateMinBytes .minimal))

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    (((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.builderIndex)).write 2#5 (addr a.out)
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
      textBytes := 84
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
    have hlen : nvProg.code.length = 84 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi84 : i < 84 := by rw [hlen] at hi; exact hi
    have haddr : (nvProg.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x102988) ∨
        (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200008) ∨
        (0x300000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x300008)) := by
      rw [haddr]; omega
    have hcell : nvBaseMem.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvBaseMem]; rw [ite_eq_right hnotData]
    change nvBaseMem.read8 _ = nvProg.code[i] ∧ nvBaseMem.perm _ = some Perm.rx ∧ nvBaseMem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  have hLoaded : nvProg.CodeLoaded nvMem := by
    apply @codeLoaded_write64_outside nvProg base nvBaseMem 84 hBaseLoad rfl
      (by simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide))
      (0x100000 + buildersOffset .minimal) (BitVec.ofNat 64 (beaconStateMinBytes .minimal)) (by unfold Fits; decide)
    intro p hp hw
    unfold Within at hp hw
    change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 84 at hw
    change 0x100000 + 0x2978 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x2978 + 8 at hp
    omega
  have hpart_val : buildersPartOffset (fun p => nvMem.read8 p) a = beaconStateMinBytes .minimal := by
    change u64At (fun p => (nvBaseMem.write64 (addr (0x100000 + buildersOffset .minimal))
      (BitVec.ofNat 64 (beaconStateMinBytes .minimal))).read8 p) (0x100000 + buildersOffset .minimal) =
      beaconStateMinBytes .minimal
    rw [readLE_write64 nvBaseMem (0x100000 + buildersOffset .minimal) _ (by unfold Fits; decide),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : beaconStateMinBytes .minimal < 2 ^ 64)]
  have hcnt_val : buildersCount (fun p => nvMem.read8 p) a = 0 := by
    have hdisj : ∀ j < 8, ¬Within (0x100000 + buildersOffset .minimal) 8
        (addr (0x100000 + buildersCountOffset .minimal) + BitVec.ofNat 64 j) := by
      intro j hj hw
      dsimp only [Within, addr, buildersOffset, buildersCountOffset] at hw ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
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
          dsimp only [addr, buildersCountOffset, buildersOffset] at *
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        have hcell : nvBaseMem.cells (addr (0x100000 + buildersCountOffset .minimal + j)) = some (some Perm.rw, 0#8) := by
          dsimp only [nvBaseMem]; rw [ite_eq_left (Or.inl hmem)]
        simp [Arm64.Memory.read8, hcell]
      change readLE (fun p => nvBaseMem.read8 p) (0x100000 + buildersCountOffset .minimal) 8 = 0
      simp only [readLE, byteAt]
      have hb0 : nvBaseMem.read8 (addr (0x100000 + buildersCountOffset .minimal)) = 0#8 := by simpa using hb 0 (by omega)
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
  · refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_, by decide, by unfold Fits; decide,
        by decide, by unfold Fits; decide, by unfold Apart; dsimp only [a, beaconStateMinBytes, buildersCountOffset, buildersOffset]; decide, ?_, by unfold Apart; dsimp only [a]; decide⟩
    · rw [hpart_val]; decide
    · rw [hpart_val]; exact Nat.le_refl _
    · rw [hpart_val, hcnt_val]; unfold Fits; dsimp only [a]; decide
    · rw [hpart_val, hcnt_val]; right; dsimp only [a]; decide
  · refine ⟨⟨_, hv, himg⟩, ?_⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 84 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, IsActiveBuilder.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, IsActiveBuilder.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x300000 ≤ p.toNat ∧ p.toNat < 0x300008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400054 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x102988) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
              (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) := by
            rcases hp with h1 | h2 | h3
            · left; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 0x2988 at h1; omega
            · unfold Within at h2; rw [hpart_val, hcnt_val] at h2; omega
            · right; left; change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at h3; omega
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

end Lantern.Proofs.ARM64.lantern_is_active_builder

namespace Lantern.ARM64.lantern_is_active_builder

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsActiveBuilder.Args :=
  Lantern.Proofs.ARM64.lantern_is_active_builder.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsActiveBuilder.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_active_builder.stepBound

theorem equal : Lantern.Reference.IsActiveBuilder.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_active_builder.equal

theorem publicTrace : Lantern.Reference.IsActiveBuilder.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_active_builder.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsActiveBuilder.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_active_builder.nonVacuity

end Lantern.ARM64.lantern_is_active_builder
