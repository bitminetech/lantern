import LanternReference.GetCurrentStoreEpoch
import LanternModels.ARM64.lantern_get_current_store_epochImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_get_current_store_epoch` on ARM64
(`Armv8.0-A`, AAPCS64) across both presets (`mainnet`, `minimal`) and
all 8 forks (`phase0`..`gloas`), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_get_current_store_epoch

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_current_store_epoch
open Lantern.Reference
open Lantern.Reference.GetCurrentStoreEpoch
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetCurrentStoreEpoch.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 8#64)
private def i1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 16#64)
private def i2 : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 2#5) (.gpr 2#5) (.gpr 16#5) .LSL 0
private def i3 : Arm64.Instr := .bCond .CC 0x1c#64
private def i4 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 416#64)
private def i5 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 2#5) (.gpr 2#5) (.gpr 16#5)
private def i6 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) (log2SlotsPerEpoch p) 63
private def i7 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i8 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i9 : Arm64.Instr := .ret (.gpr 30#5)
private def i10 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i11 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6_mainnet : Arm64.decode words0[6] = some (i6 .mainnet) := by decide
private theorem dec6_minimal : Arm64.decode words1[6] = some (i6 .minimal) := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec9 : Arm64.decode words0[9] = some i9 := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, _, _⟩ => words0
  | ⟨none, .minimal, _, _⟩ => words1
  | _ => words0

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def HasImage (e : Env) (v : Variant) : Prop :=
  let ws := presetWords v.preset
  e.prog = Arm64.Program.ofWords e.base ws.toList ∧
  e.textBytes = 4 * ws.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

private theorem presetWords_size (p : Preset) : (presetWords p).size = 12 := by
  cases p <;> decide

private theorem dec_presetWords_6 (p : Preset) :
    Arm64.decode ((presetWords p)[6]'(by rw [presetWords_size]; decide)) = some (i6 p) := by
  cases p <;> decide

private theorem presetWords_eq_words0 (p : Preset) (k : Nat) (hk : k < 12) (hne : k ≠ 6) :
    (presetWords p)[k]'(by rw [presetWords_size]; exact hk) =
      words0[k]'(by rw [show words0.size = 12 from by decide]; exact hk) := by
  cases p <;> (
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
                       k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl)

/-! ## Arithmetic & Step Lemmas -/

private theorem addWithCarry64_sub_props (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).1 = a - b ∧
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have ha := a.isLt
  have hb := b.isLt
  let usum : BitVec 65 := 1#65 + (BitVec.zeroExtend 65 (~~~b) + BitVec.zeroExtend 65 a)
  have husum : usum.toNat = 2 ^ 64 + a.toNat - b.toNat := by
    dsimp [usum]
    simp only [BitVec.toNat_setWidth, hnot]
    have h1 : 2 ^ 64 - 1 - b.toNat + a.toNat < 2 ^ 65 := by omega
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - b.toNat < 2 ^ 65),
        Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 65),
        Nat.mod_eq_of_lt h1]
    have h2 : 1 + (2 ^ 64 - 1 - b.toNat + a.toNat) < 2 ^ 65 := by omega
    rw [Nat.mod_eq_of_lt h2]
    omega
  simp only [AddWithCarry64, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.truncate 64 usum).toNat = (a - b).toNat
    simp only [BitVec.truncate, BitVec.toNat_setWidth, husum, BitVec.toNat_sub]
    by_cases hle : b.toNat ≤ a.toNat
    · rw [show 2 ^ 64 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · change usum.msb = decide (b.toNat ≤ a.toNat)
    rw [BitVec.msb_eq_decide]
    change decide (2 ^ 64 ≤ usum.toNat) = decide (b.toNat ≤ a.toNat)
    rw [husum]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea) (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr 16#5)).toNat ≤ (s.readReg64 (.gpr 2#5)).toNat) ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) - s.readReg64 (.gpr 16#5) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hev : prog.evalInst i2 s =
      { (s.writeReg64 (.gpr 2#5)
          (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 16#5))) true).1) with
        pstate := (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 16#5))) true).2,
        pc := s.pc + 4#64 } := by
    simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, execAddSubShift, shiftVal, shift64,
      evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState,
      Arm64.State.advancePC, ↓reduceIte, Nat.zero_mod, BitVec.shiftLeft_zero]
    rfl
  obtain ⟨hv, hc⟩ := addWithCarry64_sub_props (s.readReg64 (.gpr 2#5)) (s.readReg64 (.gpr 16#5))
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, hc, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 2#5) _).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide) _, hv]
  · intro k hk
    change (s.writeReg64 (.gpr 2#5) _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = (if !s.pstate.c then s.pc + 0x1c#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hif : prog.evalInst i3 s =
      if !s.pstate.c then s.setPC (s.pc + 0x1c#64) else s.advancePC := rfl
  rw [hif]
  cases hc : s.pstate.c <;>
    simp [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.readReg64]

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State)
    (hx16 : s.readReg64 (.gpr 16#5) ≠ 0#64) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) / s.readReg64 (.gpr 16#5) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hne : (s.readReg64 (.gpr 16#5) == 0#64) = false := beq_false_of_ne hx16
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, hne, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i6 (p : Preset) (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (i6 p) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) >>> log2SlotsPerEpoch p ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hev : evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr 2#5)) (s.readReg .W64 (.gpr 2#5))
      (log2SlotsPerEpoch p) 63 = s.readReg64 (.gpr 2#5) >>> log2SlotsPerEpoch p := by
    cases p <;> simp [evalBitfield, Arm64.State.readReg, Arm64.State.readReg64, log2SlotsPerEpoch,
      show (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true from rfl]
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execBitfield, hev,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = dst) (hx2 : s.readReg64 (.gpr 2#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hx1, BitVec.add_zero, hcan, hx2,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_movz0 (prog : Arm64.Program) (s : Arm64.State) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = imm.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 0#5) (BitVec.zeroExtend 64 imm <<< 0)).readReg64 (.gpr 0#5) = _
  rw [writeReg64_readReg64_same s 0#5 (by decide) _]
  simp [BitVec.zeroExtend]

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i9 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i9, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem write64_CodeLoaded (base : BitVec 64) (words : Array (BitVec 32))
    (mem : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hload : (Arm64.Program.ofWords base words.toList).CodeLoaded mem)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat (4 * words.size) p) :
    (Arm64.Program.ofWords base words.toList).CodeLoaded (mem.write64 (addr a) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨halign, hbfit, hbytes⟩ := hload
  have hbase : (Arm64.Program.ofWords base words.toList).base = base := rfl
  have hlen : (Arm64.Program.ofWords base words.toList).code.length = 4 * words.size := by
    simpa [Array.length_toList] using ofWords_code_length base words.toList
  rw [hbase] at hbfit hbytes ⊢
  refine ⟨halign, hbfit, fun i hi => ?_⟩
  have hbi := hbytes i hi
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    have hi_len : i < 4 * words.size := by rwa [← hlen]
    have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + i < 2 ^ 64)]
    unfold Within; omega
  rw [read8_write64_outside mem a hfit v _ hnw,
    perm_write64 mem (addr a) _ v,
    isLazyFree_write64_false mem (addr a) _ v (hbi.2.2)]
  exact ⟨hbi.1, hbi.2.1, rfl⟩

private theorem mem_dataBytes_iff (e : Env) (w : Bool) (evs : List Event) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e w evs) :
    ∃ acc ∈ evs.flatMap Event.accesses, acc.write = w ∧ p ∈ acc.addresses := by
  rcases List.mem_filter.mp hp with ⟨hp', _⟩
  rcases List.mem_flatMap.mp hp' with ⟨acc, hmem, hp_acc⟩
  rcases List.mem_filter.mp hmem with ⟨hmem', hwr⟩
  exact ⟨acc, hmem', beq_iff_eq.mp hwr, hp_acc⟩

/-! ## Execution Simulation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args) (noUnderflow : Bool)
    (hbranch : if noUnderflow = true then genesisTimeMs m a ≤ timeMs m a else timeMs m a < genesisTimeMs m a)
    (hent : spec.entry m a) (hpm : PresetMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    let ep := ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        (if noUnderflow = true then
          [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
           ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩,
           ⟨true, addr a.out, 8⟩]
        else
          [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩]) ∧
      (project e f evs).status =
        (if noUnderflow = true then Status.OK else Status.INVALID_OVERFLOW) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).stack = 0 ∧
      (if noUnderflow = true then evs.length = 10 else evs.length = 6) ∧
      (noUnderflow = true → HoldsU64 f.mem.read8 a.out ep ∧
        ∀ p, ¬Within a.out 8 p → f.mem.read8 p = m p) ∧
      (noUnderflow = false → ∀ p, f.mem.read8 p = m p) ∧
      (∀ p, p ∈ (project e f evs).reads → spec.readable m a p) ∧
      (∀ p, p ∈ (project e f evs).writes → spec.writable m a p) ∧
      Returned e f := by
  intro ep
  obtain ⟨_, hstore_fit, _, hout_fit, _, hdur_nz⟩ := hent
  obtain ⟨v, _, hvp, hprog, htb, hmk, hentry⟩ := hpm
  rw [hvp] at hprog htb
  let s0 := e.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [hentry] using hadm.pc
  have hsp0 : s0.sp = e.state.sp := rfl
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.store := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := hadm.argRegs 1 (by simp [argsList])
  have hload : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s0.mem := by
    rw [← hprog]; exact hadm.loaded
  have hfit_store_nat : a.store + 2224 ≤ 2 ^ 64 := hstore_fit
  have hfit_time : Fits (a.store + STORE_TIME_MS_OFFSET) 8 := by
    unfold Fits STORE_TIME_MS_OFFSET; omega
  have hfit_gen : Fits (a.store + STORE_GENESIS_TIME_MS_OFFSET) 8 := by
    unfold Fits STORE_GENESIS_TIME_MS_OFFSET; omega
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by
    unfold Fits STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET; omega
  have hea_time : addr a.store + 8#64 = addr (a.store + STORE_TIME_MS_OFFSET) :=
    addr_add_nat a.store 8 (by unfold Fits at hfit_time; omega)
  have hea_gen : addr a.store + 16#64 = addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) :=
    addr_add_nat a.store 16 (by unfold Fits at hfit_gen; omega)
  have hea_dur : addr a.store + 416#64 = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) :=
    addr_add_nat a.store 416 (by unfold Fits at hfit_dur; omega)
  have hcanR_time : s0.mem.canRead (addr (a.store + STORE_TIME_MS_OFFSET)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (a.store + STORE_TIME_MS_OFFSET)) fun j hj => by
      apply hadm.readPerm
      rw [addr_add_nat _ j (by unfold Fits at hfit_time; omega)]
      dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_time; omega)]
      unfold STORE_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
  have hcanR_gen : s0.mem.canRead (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET)) fun j hj => by
      apply hadm.readPerm
      rw [addr_add_nat _ j (by unfold Fits at hfit_gen; omega)]
      dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_gen; omega)]
      unfold STORE_GENESIS_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
  have hcanR_dur : s0.mem.canRead (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) fun j hj => by
      apply hadm.readPerm
      rw [addr_add_nat _ j (by unfold Fits at hfit_dur; omega)]
      dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_dur; omega)]
      unfold STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET
        STORE_FIXED CONFIG_SIZE; omega
  have hcanW_out : s0.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (addr a.out) fun j hj => by
      have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
        dsimp only [spec, GetCurrentStoreEpoch.spec, writable]
        simpa using addr_within_sub hout_fit (by omega : 0 + 8 ≤ 8) hj
      exact (hadm.writePerm _ hw).2

  -- Step 0: ldr x2, [x0, #8]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    have hdec : Arm64.decode ((presetWords a.preset)[0]'(by rw [presetWords_size]; decide)) = some i0 := by
      rw [presetWords_eq_words0 a.preset 0 (by decide) (by decide)]; exact dec0
    rw [← hdec, hpc0, hprog]
    simpa using fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨0, by rw [presetWords_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr_off e.prog s0 2#5 0#5 (by decide) 8#64
    (addr (a.store + STORE_TIME_MS_OFFSET)) (by rw [hx0, hea_time]) hcanR_time
  dsimp only [i0] at hs1_eq
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, hs1_x2_0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_sp : s1.sp = s0.sp := by rw [hs1_sp0, hsp0]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs1_x2_0]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory _, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (timeMs_lt m a)]
    rfl

  -- Step 1: ldr x16, [x0, #16]
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    have hdec : Arm64.decode ((presetWords a.preset)[1]'(by rw [presetWords_size]; decide)) = some i1 := by
      rw [presetWords_eq_words0 a.preset 1 (by decide) (by decide)]; exact dec1
    rw [← hdec, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨1, by rw [presetWords_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_ldr_off e.prog s1 16#5 0#5 (by decide) 16#64
    (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET)) (by rw [hs1_x0, hea_gen])
    (by rw [hs1_mem]; exact hcanR_gen)
  dsimp only [i1] at hs2_eq
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x16_0, hs2_regs⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs2_x16_0, hs1_mem]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory _, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
    rfl

  -- Step 2: subs x2, x2, x16
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    have hdec : Arm64.decode ((presetWords a.preset)[2]'(by rw [presetWords_size]; decide)) = some i2 := by
      rw [presetWords_eq_words0 a.preset 2 (by decide) (by decide)]; exact dec2
    rw [← hdec, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨2, by rw [presetWords_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_i2 e.prog s2
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_c0, hs3_x2_0, hs3_regs⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs 0#5 (by decide), hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by rw [hs3_regs 1#5 (by decide), hs2_x1]
  have hs3_c : s3.pstate.c = decide (genesisTimeMs m a ≤ timeMs m a) := by
    rw [hs3_c0, hs2_x16, hs2_x2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (genesisTimeMs_lt m a), Nat.mod_eq_of_lt (timeMs_lt m a)]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) =
      BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs3_x2_0, hs2_x2, hs2_x16]

  -- Step 3: b.lo +0x1c
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    have hdec : Arm64.decode ((presetWords a.preset)[3]'(by rw [presetWords_size]; decide)) = some i3 := by
      rw [presetWords_eq_words0 a.preset 3 (by decide) (by decide)]; exact dec3
    rw [← hdec, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨3, by rw [presetWords_size]; decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_i3 e.prog s3
  rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst3
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs, hs3_x0]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by rw [hs4_regs, hs3_x1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) =
      BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs4_regs, hs3_x2]

  have hread_time_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_time; omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_time; omega)]
    unfold STORE_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
  have hread_gen_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_gen; omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_gen; omega)]
    unfold STORE_GENESIS_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
  have hread_dur_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_dur; omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_dur; omega)]
    unfold STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET
      STORE_FIXED CONFIG_SIZE; omega

  have hi0_acc : dataAccesses i0 s0 = [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩] := by
    simp [i0, dataAccesses, evalAddrMode, hx0, hea_time]
  have hi1_acc : dataAccesses i1 s1 = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
    simp [i1, dataAccesses, evalAddrMode, hs1_x0, hea_gen]

  cases noUnderflow
  · -- Underflow path (`timeMs < genesisTimeMs`, `s3.pstate.c = false`)
    have hlt : timeMs m a < genesisTimeMs m a := by simpa using hbranch
    have hc_f : s3.pstate.c = false := by rw [hs3_c]; exact decide_eq_false (by omega)
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      rw [hs4_pc0, hc_f]; simp only [Bool.not_false, ↓reduceIte]
      rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

    -- Step 4 (idx 10): mov x0, #4
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i10 := by
      have hdec : Arm64.decode ((presetWords a.preset)[10]'(by rw [presetWords_size]; decide)) = some i10 := by
        rw [presetWords_eq_words0 a.preset 10 (by decide) (by decide)]; exact dec10
      rw [← hdec, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨10, by rw [presetWords_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i10 s4 := ⟨_, rfl⟩
    have hst4 := step_movz0 e.prog s4 4#16
    dsimp only [i10] at hs5_eq
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x0, hs5_regs⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]

    -- Step 5 (idx 11): ret
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i11 := by
      have hdec : Arm64.decode ((presetWords a.preset)[11]'(by rw [presetWords_size]; decide)) = some i11 := by
        rw [presetWords_eq_words0 a.preset 11 (by decide) (by decide)]; exact dec11
      rw [← hdec, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨11, by rw [presetWords_size]; decide⟩
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i11 s5 := ⟨_, rfl⟩
    have hst5 := step_ret e.prog s5 (s5.readReg64 (.gpr 30#5)) rfl
    dsimp only [i11, i9] at hf_eq hst5
    rw [← hf_eq] at hst5
    obtain ⟨hf_pc, hf_mem, hf_run, hf_sp, hf_regs⟩ := hst5

    let evs := [mkEv i0 s0, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3, mkEv i10 s4, mkEv i11 s5]
    have hwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      rw [hmk]
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      rw [hf_eq]
      exact DWalk.last hs5_run hfetch5 rfl (by rw [← hf_eq, hf_run, hs5_run])

    have hacc : evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
      dsimp only [evs, mkEv]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hi0_acc, hi1_acc]
      simp only [i2, i3, i10, i11, dataAccesses, List.cons_append, List.nil_append]
    have hcalls : calls e evs = [] :=
      calls_eq_nil_of_all e evs fun ev hev => by
        simp [evs, mkEv, callTarget] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstk : stackUse e evs = 0 :=
      stackUse_eq_zero_of_sp e evs fun ev hev => by
        simp [evs, mkEv] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [s0, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
    have hstatus : (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW := by
      change (f.readReg64 (.gpr 0#5)).toNat = 4
      rw [hf_regs 0#5, hs5_x0]; rfl
    have hmem_f : ∀ p, f.mem.read8 p = m p := by
      intro p; rw [hf_mem, hs5_mem]; exact hadm.memory p
    have hk_kept : ∀ k : Nat, 18 ≤ k → k ≤ 30 →
        f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hf_regs, hs5_regs _ hne0, hs4_regs, hs3_regs _ hne2, hs2_regs _ hne16, hs1_regs _ hne2]
    refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hacc
    · simp only [Bool.false_eq_true, ↓reduceIte, project, hstatus, hcalls, hstk]
    · simp only [project, hcalls]
    · simp only [project, hstk]
    · simp only [Bool.false_eq_true, ↓reduceIte, evs]; rfl
    · intro habs; cases habs
    · intro _; exact hmem_f
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hread_time_mem p hp_acc
      · exact hread_gen_mem p hp_acc
    · intro p hp
      obtain ⟨acc, hmem, hwr, _⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> simp at hwr
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc, ← hf_regs 30#5]; exact hk_kept 30 (by omega) (by omega)
      · rw [hf_sp, hs5_sp]
      · intro k hk1 hk2; exact hk_kept k (by omega) (by omega)
      · exact hk_kept 18 (by omega) (by omega)

  · -- Success path (`genesisTimeMs ≤ timeMs`, `s3.pstate.c = true`)
    have hle : genesisTimeMs m a ≤ timeMs m a := by simpa using hbranch
    have hc_t : s3.pstate.c = true := by rw [hs3_c]; exact decide_eq_true hle
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0, hc_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

    -- Step 4 (idx 4): ldr x16, [x0, #416]
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      have hdec : Arm64.decode ((presetWords a.preset)[4]'(by rw [presetWords_size]; decide)) = some i4 := by
        rw [presetWords_eq_words0 a.preset 4 (by decide) (by decide)]; exact dec4
      rw [← hdec, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨4, by rw [presetWords_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hst4 := step_ldr_off e.prog s4 16#5 0#5 (by decide) 416#64
      (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) (by rw [hs4_x0, hea_dur])
      (by rw [hs4_mem]; exact hcanR_dur)
    dsimp only [i4] at hs5_eq
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x16_0, hs5_regs⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.out := by rw [hs5_regs 1#5 (by decide), hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) =
        BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs5_x16_0, hs4_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At s0.mem m hadm.memory _, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
      rfl

    -- Step 5 (idx 5): udiv x2, x2, x16
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      have hdec : Arm64.decode ((presetWords a.preset)[5]'(by rw [presetWords_size]; decide)) = some i5 := by
        rw [presetWords_eq_words0 a.preset 5 (by decide) (by decide)]; exact dec5
      rw [← hdec, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨5, by rw [presetWords_size]; decide⟩
    have hx16_nz : s5.readReg64 (.gpr 16#5) ≠ 0#64 := by
      rw [hs5_x16]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a), BitVec.toNat_zero] at this
      omega
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hst5 := step_i5 e.prog s5 hx16_nz
    rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x2_0, hs6_regs⟩ := hst5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.out := by rw [hs6_regs 1#5 (by decide), hs5_x1]
    have hs5_x2_toNat : (s5.readReg64 (.gpr 2#5)).toNat = timeMs m a - genesisTimeMs m a := by
      rw [hs5_x2]
      have h1 : (BitVec.ofNat 64 (timeMs m a)).toNat = timeMs m a := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (timeMs_lt m a)]
      have h2 : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
      have hle_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤ BitVec.ofNat 64 (timeMs m a) := by
        simp only [BitVec.le_def, h1, h2]; exact hle
      rw [BitVec.toNat_sub_of_le hle_bv, h1, h2]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) =
        BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) := by
      rw [hs6_x2_0]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, hs5_x2_toNat, hs5_x16, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
      have hdiv_lt : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 := by
        have ht := timeMs_lt m a
        have := Nat.div_le_self (timeMs m a - genesisTimeMs m a) (slotDurationMs m a)
        omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]

    -- Step 6 (idx 6): lsr x2, x2, #log2SlotsPerEpoch
    have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some (i6 a.preset) := by
      have hdec := dec_presetWords_6 a.preset
      rw [← hdec, hs6_pc, hs6_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨6, by rw [presetWords_size]; decide⟩
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst (i6 a.preset) s6 := ⟨_, rfl⟩
    have hst6 := step_i6 a.preset e.prog s6
    rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x2_0, hs7_regs⟩ := hst6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = s0.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.out := by rw [hs7_regs 1#5 (by decide), hs6_x1]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = BitVec.ofNat 64 ep := by
      rw [hs7_x2_0, hs6_x2]
      apply BitVec.eq_of_toNat_eq
      have hdiv_lt : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 := by
        have ht := timeMs_lt m a
        have := Nat.div_le_self (timeMs m a - genesisTimeMs m a) (slotDurationMs m a)
        omega
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (epochVal_lt m a)]

    -- Step 7 (idx 7): str x2, [x1]
    have hfetch7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
      have hdec : Arm64.decode ((presetWords a.preset)[7]'(by rw [presetWords_size]; decide)) = some i7 := by
        rw [presetWords_eq_words0 a.preset 7 (by decide) (by decide)]; exact dec7
      rw [← hdec, hs7_pc, hs7_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨7, by rw [presetWords_size]; decide⟩
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Arm64.State, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    have hst7 := step_i7 e.prog s7 (addr a.out) (BitVec.ofNat 64 ep)
      hs7_x1 hs7_x2 (by rw [hs7_mem]; exact hcanW_out)
    rw [← hs8_eq] at hst7
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_regs⟩ := hst7
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs8_mem : s8.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 ep) := by
      rw [hs8_mem0, hs7_mem]
    have hs8_load : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s8.mem := by
      rw [hs8_mem]
      exact write64_CodeLoaded e.base (presetWords a.preset) s0.mem a.out _ hout_fit hload
        fun p hp hc => hadm.dataApart p hp (by dsimp only [image]; rw [htb]; exact hc)
    have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
    have hs8_sp : s8.sp = s0.sp := by rw [hs8_sp0, hs7_sp]

    -- Step 8 (idx 8): mov x0, #0
    have hfetch8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
      have hdec : Arm64.decode ((presetWords a.preset)[8]'(by rw [presetWords_size]; decide)) = some i8 := by
        rw [presetWords_eq_words0 a.preset 8 (by decide) (by decide)]; exact dec8
      rw [← hdec, hs8_pc, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s8.mem hs8_load ⟨8, by rw [presetWords_size]; decide⟩
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Arm64.State, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
    have hst8 := step_movz0 e.prog s8 0#16
    dsimp only [i8] at hs9_eq
    rw [← hs9_eq] at hst8
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_x0, hs9_regs⟩ := hst8
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs9_mem : s9.mem = s8.mem := hs9_mem0
    have hs9_load : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s9.mem := by
      rw [hs9_mem]; exact hs8_load
    have hs9_run : s9.status = .Running := by rw [hs9_run0, hs8_run]
    have hs9_sp : s9.sp = s0.sp := by rw [hs9_sp0, hs8_sp]

    -- Step 9 (idx 9): ret
    have hfetch9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
      have hdec : Arm64.decode ((presetWords a.preset)[9]'(by rw [presetWords_size]; decide)) = some i9 := by
        rw [presetWords_eq_words0 a.preset 9 (by decide) (by decide)]; exact dec9
      rw [← hdec, hs9_pc, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s9.mem hs9_load ⟨9, by rw [presetWords_size]; decide⟩
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
    have hst9 := step_ret e.prog s9 (s9.readReg64 (.gpr 30#5)) rfl
    dsimp only [i9] at hf_eq hst9
    rw [← hf_eq] at hst9
    obtain ⟨hf_pc, hf_mem, hf_run, hf_sp, hf_regs⟩ := hst9

    let evs := [mkEv i0 s0, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3, mkEv i4 s4,
      mkEv i5 s5, mkEv (i6 a.preset) s6, mkEv i7 s7, mkEv i8 s8, mkEv i9 s9]
    have hwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      rw [hmk]
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
      refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
      refine dwalk_flat_step_eq hs7_run hfetch7 rfl rfl hs8_eq ?_
      refine dwalk_flat_step_eq hs8_run hfetch8 rfl rfl hs9_eq ?_
      rw [hf_eq]
      exact DWalk.last hs9_run hfetch9 rfl (by rw [← hf_eq, hf_run, hs9_run])

    have hacc : evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩,
         ⟨true, addr a.out, 8⟩] := by
      have hi4_acc : dataAccesses i4 s4 =
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩] := by
        simp [i4, dataAccesses, evalAddrMode, hs4_x0, hea_dur]
      have hi7_acc : dataAccesses i7 s7 = [⟨true, addr a.out, 8⟩] := by
        simp [i7, dataAccesses, evalAddrMode, hs7_x1]
      dsimp only [evs, mkEv]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hi0_acc, hi1_acc, hi4_acc, hi7_acc]
      simp only [i2, i3, i5, i6, i8, i9, dataAccesses, List.cons_append, List.nil_append]
    have hcalls : calls e evs = [] :=
      calls_eq_nil_of_all e evs fun ev hev => by
        simp [evs, mkEv, callTarget] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstk : stackUse e evs = 0 :=
      stackUse_eq_zero_of_sp e evs fun ev hev => by
        simp [evs, mkEv] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [s0, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp]
    have hstatus : (f.readReg64 (argReg 0)).toNat = Status.OK := by
      change (f.readReg64 (.gpr 0#5)).toNat = 0
      rw [hf_regs 0#5, hs9_x0]; rfl
    have hmem_f : f.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 ep) := by
      rw [hf_mem, hs9_mem, hs8_mem]
    have hk_kept : ∀ k : Nat, 18 ≤ k → k ≤ 30 →
        f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hf_regs, hs9_regs _ hne0, hs8_regs, hs7_regs _ hne2, hs6_regs _ hne2,
        hs5_regs _ hne16, hs4_regs, hs3_regs _ hne2, hs2_regs _ hne16, hs1_regs _ hne2]
    refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]; exact hacc
    · simp only [↓reduceIte, project, hstatus, hcalls, hstk]
    · simp only [project, hcalls]
    · simp only [project, hstk]
    · simp only [↓reduceIte, evs]; rfl
    · intro _
      refine ⟨⟨epochVal_lt m a, ?_⟩, ?_⟩
      · rw [hmem_f, readLE_write64 s0.mem a.out (BitVec.ofNat 64 ep) hout_fit,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (epochVal_lt m a)]
      · intro p hnw
        rw [hmem_f, read8_write64_outside s0.mem a.out hout_fit _ p hnw]
        exact hadm.memory p
    · intro habs; cases habs
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hread_time_mem p hp_acc
      · exact hread_gen_mem p hp_acc
      · exact hread_dur_mem p hp_acc
      · simp at hwr
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · simp at hwr
      · simp at hwr
      · simp at hwr
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
        dsimp only [spec, GetCurrentStoreEpoch.spec, writable, Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
        omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc, ← hf_regs 30#5]; exact hk_kept 30 (by omega) (by omega)
      · rw [hf_sp, hs9_sp]
      · intro k hk1 hk2; exact hk_kept k (by omega) (by omega)
      · exact hk_kept 18 (by omega) (by omega)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hpm⟩
  have hdur_nz := hent.2.2.2.2.2
  by_cases hle : genesisTimeMs m a ≤ timeMs m a
  · obtain ⟨f, evs, hwalk, _, hstatus, hcalls, hstk, hlen, hok, _, hreads, hwrites, hret⟩ :=
      eval_fn e m a true hle hent hpm hadm
    obtain ⟨hhold, hunch⟩ := hok rfl
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := by
          dsimp only [spec, GetCurrentStoreEpoch.spec]
          rw [hstatus, result_ok hle hdur_nz]
          exact ⟨rfl, hhold⟩
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p hnw _ _ => hunch p hnw
        rollback := fun hnz => by exfalso; apply hnz; rw [hstatus]; rfl
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by rw [hstk]; simp only [spec, GetCurrentStoreEpoch.spec]; decide
        steps := by change evs.length ≤ stepBound m a; rw [hlen]; dsimp only [stepBound]; decide
        effects := rfl }
    refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
    rw [hproj]
    exact ⟨hguar, hret⟩
  · have hlt : timeMs m a < genesisTimeMs m a := by omega
    obtain ⟨f, evs, hwalk, _, hstatus, hcalls, hstk, hlen, _, hfail, hreads, hwrites, hret⟩ :=
      eval_fn e m a false hlt hent hpm hadm
    have hunch := hfail rfl
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := by
          dsimp only [spec, GetCurrentStoreEpoch.spec]
          rw [hstatus, result_underflow hlt]
          rfl
        writes := fun p hp => Or.inl (hwrites p hp)
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p _ _ _ => hunch p
        rollback := fun _ p hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by rw [hstk]; simp only [spec, GetCurrentStoreEpoch.spec]; decide
        steps := by change evs.length ≤ stepBound m a; rw [hlen]; dsimp only [stepBound]; decide
        effects := rfl }
    refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
    rw [hproj]
    exact ⟨hguar, hret⟩

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Env) (b : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.stackBytes = e₂.stackBytes) (hsp : e₁.state.sp = e₂.state.sp) :
    dataBytes e₁ b evs₁ = dataBytes e₂ b evs₂ := by
  have himg : ∀ p, image e₁ p ↔ image e₂ p := fun p => by
    simp only [image, hbase, htb]
  have hstk : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by
    simp only [stack, hsp, hsb]
  unfold dataBytes
  rw [hacc]
  refine congrArg (List.filter · _) (funext fun p => ?_)
  have hs : decide (stack e₁ p) = decide (stack e₂ p) :=
    decide_eq_decide.mpr (hstk p)
  have hi : decide (image e₁ p) = decide (image e₂ p) :=
    decide_eq_decide.mpr (himg p)
  rw [hs, hi]

private theorem readLE_agree (m₁ m₂ : Lantern.Reference.Memory) (p : Nat) :
    ∀ w, (∀ i, i < w → byteAt m₁ (p + i) = byteAt m₂ (p + i)) →
      readLE m₁ p w = readLE m₂ p w
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 : byteAt m₁ p = byteAt m₂ p := by simpa using h 0 (by omega)
    have htail : readLE m₁ (p + 1) w = readLE m₂ (p + 1) w :=
      readLE_agree m₁ m₂ (p + 1) w fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show p + (i + 1) = p + 1 + i by omega] at this
    rw [h0, htail]

private theorem u64At_store_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED)
    (hagree : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hfit_off : a.store + off + 8 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
  have hbyteAt : ∀ i, i < 8 → byteAt m₁ (a.store + off + i) = byteAt m₂ (a.store + off + i) := by
    intro i hi
    unfold byteAt
    congr 1
    apply hagree
    · change Within a.store STORE_FIXED (addr (a.store + off + i))
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only [spec, Spec.secret]; intro h; exact False.elim h
  exact readLE_agree m₁ m₂ (a.store + off) 8 hbyteAt

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_hfix1, hadm1⟩, hpm1⟩ ⟨⟨_hfix2, hadm2⟩, hpm2⟩
    hpub hnonsec hex1 hex2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  have htime_eq : timeMs m₁ a = timeMs m₂ a :=
    u64At_store_eq STORE_TIME_MS_OFFSET (by decide) hent1.2.1 hnonsec
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_store_eq STORE_GENESIS_TIME_MS_OFFSET (by decide) hent1.2.1 hnonsec
  by_cases hle1 : genesisTimeMs m₁ a ≤ timeMs m₁ a
  · have hle2 : genesisTimeMs m₂ a ≤ timeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hle1
    obtain ⟨_f1', evs1, hwalk1, hev1, _hst1, hc1, _, hlen1, _⟩ :=
      eval_fn e₁ m₁ a true hle1 hent1 hpm1 hadm1
    obtain ⟨_f2', evs2, hwalk2, hev2, _hst2, hc2, _, hlen2, _⟩ :=
      eval_fn e₂ m₂ a true hle2 hent2 hpm2 hadm2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
    have hdb : ∀ b, dataBytes e₁ b evs1 = dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    simp only [↓reduceIte] at hlen1 hlen2
    refine ⟨hdb false, hdb true, hc1.trans hc2.symm, rfl, ?_⟩
    simp only [project, hlen1, hlen2]
  · have hlt1 : timeMs m₁ a < genesisTimeMs m₁ a := by omega
    have hlt2 : timeMs m₂ a < genesisTimeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hlt1
    obtain ⟨_f1', evs1, hwalk1, hev1, _hst1, hc1, _, hlen1, _⟩ :=
      eval_fn e₁ m₁ a false hlt1 hent1 hpm1 hadm1
    obtain ⟨_f2', evs2, hwalk2, hev2, _hst2, hc2, _, hlen2, _⟩ :=
      eval_fn e₂ m₂ a false hlt2 hent2 hpm2 hadm2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
    have hdb : ∀ b, dataBytes e₁ b evs1 = dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    simp only [Bool.false_eq_true, ↓reduceIte] at hlen1 hlen2
    refine ⟨hdb false, hdb true, hc1.trans hc2.symm, rfl, ?_⟩
    simp only [project, hlen1, hlen2]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x30000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if p.toNat = 0x20000 + STORE_SLOT_DURATION_MS_OFFSET then
          some (some Perm.ro, 1#8)
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let sp : BitVec 64 := 0x40000#64
  let regs0 := (((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.store)).write
    1#5 (addr a.out)).write 30#5 0x50000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := sp
      pc := base
      pstate := {}
      mem := mem
      status := .Running }
  let e : Env :=
    { base := base
      prog := prog
      textBytes := 48
      calleeName := fun _ => ""
      state := s
      stackBytes := 0
      mkEvent := mkEv
      entryOffset := 0 }
  have hlen : prog.code.length = 48 := by decide
  have hcm := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi48 : i < 48 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb0 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi48 _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hdur_nz : 0 < slotDurationMs mem.read8 a := by
    unfold slotDurationMs u64At readLE byteAt
    have hnot_code : ¬(base.toNat ≤ 0x20000 + STORE_SLOT_DURATION_MS_OFFSET ∧
        0x20000 + STORE_SLOT_DURATION_MS_OFFSET < base.toNat + prog.code.length) := by
      rw [hlen]; change ¬(0x1000 ≤ 0x20000 + 416 ∧ 0x20000 + 416 < 0x1000 + 48); omega
    have h0 : mem.read8 (addr (0x20000 + STORE_SLOT_DURATION_MS_OFFSET)) = 1#8 := by
      have hcell : mem.cells (addr (0x20000 + STORE_SLOT_DURATION_MS_OFFSET)) = some (some Perm.ro, 1#8) := by
        dsimp only [mem]
        have ha_nat : (addr (0x20000 + STORE_SLOT_DURATION_MS_OFFSET)).toNat =
            0x20000 + STORE_SLOT_DURATION_MS_OFFSET := by decide
        rw [ha_nat]
        simp only [hnot_code, ↓reduceIte]
      dsimp only [Arm64.Memory.read8]
      rw [hcell]
    change 0 < (mem.read8 (addr (0x20000 + STORE_SLOT_DURATION_MS_OFFSET))).toNat + _
    rw [h0]
    have : (1#8 : BitVec 8).toNat = 1 := rfl
    rw [this]; omega
  have hv : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a, ⟨by decide,
    by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide,
    by decide, by unfold Fits; decide,
    by unfold Apart STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; simp only [a]; omega,
    hdur_nz⟩,
    ⟨⟨⟨_, hv, him⟩, ?_⟩, ⟨_, hv, rfl, him⟩⟩⟩
  refine
    { loaded := hloaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, a, addr, Arm64.State.readReg64,
            Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, a] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hw
        unfold image Within at hc
        dsimp only [e, base] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 48 at hc
        omega
      stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 48); omega
        by_cases hdur : p.toNat = 0x20000 + STORE_SLOT_DURATION_MS_OFFSET
        · have hcell : mem.cells p = some (some Perm.ro, 1#8) := by
            dsimp only [mem]
            simp only [hnot_code, ↓reduceIte]
            simp only [hdur, ↓reduceIte]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            simp only [hnot_code, ↓reduceIte]
            simp only [hdur, ↓reduceIte]
            simp only [hp.1, hp.2, and_self, ↓reduceIte]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun p hp => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 48); omega
        have hnot_dur : p.toNat ≠ 0x20000 + STORE_SLOT_DURATION_MS_OFFSET := by
          unfold STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET; omega
        have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED) := by
          unfold STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]
          simp only [hnot_code, ↓reduceIte]
          simp only [hnot_dur, ↓reduceIte]
          simp only [hnot_ro, ↓reduceIte]
          simp only [hp.1, hp.2, and_self, ↓reduceIte]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.ARM64.lantern_get_current_store_epoch
