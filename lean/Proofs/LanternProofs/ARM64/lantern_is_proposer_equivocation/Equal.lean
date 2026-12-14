import LanternReference.IsProposerEquivocation
import LanternModels.ARM64.lantern_is_proposer_equivocationImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_proposer_equivocation` on ARM64 (`Armv8.0-A`, AAPCS64)
across `phase0..gloas` and both presets (`mainnet`, `minimal`), covering
all 7 guarantee groups of `ARCHITECTURE.md` §8.
-/
namespace Lantern.ARM64.lantern_is_proposer_equivocation

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_proposer_equivocation
open Lantern.Reference
open Lantern.Reference.IsProposerEquivocation
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsProposerEquivocation.spec
abbrev argsList := Lantern.Reference.IsProposerEquivocation.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  9 * blocksCount m a + 14

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, none⟩

/-! ### Instructions & Variant Dispatch -/

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x108#64)
private def i1  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 16#5) (.gpr 0#5) (.gpr 16#5) .LSL 0
private def i2 (p : Preset) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 17#5) (BitVec.ofNat 16 (blockNodeSize p)) 0
private def i3  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 1#5) (.gpr 17#5) (.gpr 16#5)
private def i4  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 2#5) 0x48#64)
private def i5  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 2#5) 0x40#64)
private def i6  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x108#64)
private def i7  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 0#5) 0x110#64)
private def i8  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 0#5) (.gpr 5#5) .LSL 0
private def i9  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 7#5) 0#16 0
private def i10 : Arm64.Instr := .cbz .W64 false (.gpr 6#5) 0x24#64
private def i11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 5#5) 0x48#64)
private def i12 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 5#5) 0x40#64)
private def i13 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 3#5) .LSL 0
private def i14 : Arm64.Instr := .condCompareReg .W64 true (.gpr 2#5) (.gpr 4#5) 0#4 .EQ
private def i15 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 7#5) (.gpr 7#5) (.gpr 7#5) .NE
private def i16 (p : Preset) : Arm64.Instr :=
  .addSubImm .W64 .ADD (.gpr 5#5) (.gpr 5#5) (BitVec.ofNat 12 (blockNodeSize p)) false
private def i17 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 6#5) (.gpr 6#5) 1#12 false
private def i18 : Arm64.Instr := .b 0xffffffffffffffe0#64
private def i19 : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 7#5) 1#12 false
private def i20 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 0#5) .xzr .xzr .LS
private def i21 : Arm64.Instr := .ret (.gpr 30#5)

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def variantWords : Variant → Array (BitVec 32)
  | ⟨_, .mainnet, _, _⟩ => words0
  | ⟨_, .minimal, _, _⟩ => words1

private theorem presetWords_size (p : Preset) : (presetWords p).size = 22 := by
  cases p <;> decide

private theorem variantWords_eq {v : Variant} (hv : v ∈ variants) (hp : v.preset = p) :
    variantWords v = presetWords p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hp <;> rfl

def HasImage (e : Env) (v : Variant) : Prop :=
  let ws := variantWords v
  e.prog = Arm64.Program.ofWords e.base ws.toList ∧
  e.textBytes = 4 * ws.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

private theorem dec0_w0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1_w0  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2_w0  : Arm64.decode words0[2]  = some (i2 .mainnet) := by decide
private theorem dec3_w0  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4_w0  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5_w0  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6_w0  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7_w0  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8_w0  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9_w0  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10_w0 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11_w0 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec12_w0 : Arm64.decode words0[12] = some i12 := by decide
private theorem dec13_w0 : Arm64.decode words0[13] = some i13 := by decide
private theorem dec14_w0 : Arm64.decode words0[14] = some i14 := by decide
private theorem dec15_w0 : Arm64.decode words0[15] = some i15 := by decide
private theorem dec16_w0 : Arm64.decode words0[16] = some (i16 .mainnet) := by decide
private theorem dec17_w0 : Arm64.decode words0[17] = some i17 := by decide
private theorem dec18_w0 : Arm64.decode words0[18] = some i18 := by decide
private theorem dec19_w0 : Arm64.decode words0[19] = some i19 := by decide
private theorem dec20_w0 : Arm64.decode words0[20] = some i20 := by decide
private theorem dec21_w0 : Arm64.decode words0[21] = some i21 := by decide

private theorem dec0_w1  : Arm64.decode words1[0]  = some i0  := by decide
private theorem dec1_w1  : Arm64.decode words1[1]  = some i1  := by decide
private theorem dec2_w1  : Arm64.decode words1[2]  = some (i2 .minimal) := by decide
private theorem dec3_w1  : Arm64.decode words1[3]  = some i3  := by decide
private theorem dec4_w1  : Arm64.decode words1[4]  = some i4  := by decide
private theorem dec5_w1  : Arm64.decode words1[5]  = some i5  := by decide
private theorem dec6_w1  : Arm64.decode words1[6]  = some i6  := by decide
private theorem dec7_w1  : Arm64.decode words1[7]  = some i7  := by decide
private theorem dec8_w1  : Arm64.decode words1[8]  = some i8  := by decide
private theorem dec9_w1  : Arm64.decode words1[9]  = some i9  := by decide
private theorem dec10_w1 : Arm64.decode words1[10] = some i10 := by decide
private theorem dec11_w1 : Arm64.decode words1[11] = some i11 := by decide
private theorem dec12_w1 : Arm64.decode words1[12] = some i12 := by decide
private theorem dec13_w1 : Arm64.decode words1[13] = some i13 := by decide
private theorem dec14_w1 : Arm64.decode words1[14] = some i14 := by decide
private theorem dec15_w1 : Arm64.decode words1[15] = some i15 := by decide
private theorem dec16_w1 : Arm64.decode words1[16] = some (i16 .minimal) := by decide
private theorem dec17_w1 : Arm64.decode words1[17] = some i17 := by decide
private theorem dec18_w1 : Arm64.decode words1[18] = some i18 := by decide
private theorem dec19_w1 : Arm64.decode words1[19] = some i19 := by decide
private theorem dec20_w1 : Arm64.decode words1[20] = some i20 := by decide
private theorem dec21_w1 : Arm64.decode words1[21] = some i21 := by decide

private def instrAt (p : Preset) : Fin 22 → Arm64.Instr
  | ⟨0, _⟩ => i0 | ⟨1, _⟩ => i1 | ⟨2, _⟩ => i2 p | ⟨3, _⟩ => i3 | ⟨4, _⟩ => i4
  | ⟨5, _⟩ => i5 | ⟨6, _⟩ => i6 | ⟨7, _⟩ => i7 | ⟨8, _⟩ => i8 | ⟨9, _⟩ => i9
  | ⟨10, _⟩ => i10 | ⟨11, _⟩ => i11 | ⟨12, _⟩ => i12 | ⟨13, _⟩ => i13
  | ⟨14, _⟩ => i14 | ⟨15, _⟩ => i15 | ⟨16, _⟩ => i16 p | ⟨17, _⟩ => i17
  | ⟨18, _⟩ => i18 | ⟨19, _⟩ => i19 | ⟨20, _⟩ => i20 | ⟨21, _⟩ => i21
  | ⟨n + 22, h⟩ => absurd h (by omega)

private theorem decode_presetWord (p : Preset) (k : Fin 22) :
    Arm64.decode ((presetWords p)[k.val]'(by rw [presetWords_size]; exact k.isLt)) = some (instrAt p k) := by
  cases p
  · rcases k with ⟨k, hk⟩
    rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
      k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec0_w0
    · exact dec1_w0
    · exact dec2_w0
    · exact dec3_w0
    · exact dec4_w0
    · exact dec5_w0
    · exact dec6_w0
    · exact dec7_w0
    · exact dec8_w0
    · exact dec9_w0
    · exact dec10_w0
    · exact dec11_w0
    · exact dec12_w0
    · exact dec13_w0
    · exact dec14_w0
    · exact dec15_w0
    · exact dec16_w0
    · exact dec17_w0
    · exact dec18_w0
    · exact dec19_w0
    · exact dec20_w0
    · exact dec21_w0
  · rcases k with ⟨k, hk⟩
    rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
      k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec0_w1
    · exact dec1_w1
    · exact dec2_w1
    · exact dec3_w1
    · exact dec4_w1
    · exact dec5_w1
    · exact dec6_w1
    · exact dec7_w1
    · exact dec8_w1
    · exact dec9_w1
    · exact dec10_w1
    · exact dec11_w1
    · exact dec12_w1
    · exact dec13_w1
    · exact dec14_w1
    · exact dec15_w1
    · exact dec16_w1
    · exact dec17_w1
    · exact dec18_w1
    · exact dec19_w1
    · exact dec20_w1
    · exact dec21_w1

/-! ### DSeg & Instruction Semantics Helpers -/

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private inductive DSeg (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Arm64.State → Arm64.State → List Event → Prop
  | nil (s : Arm64.State) : DSeg prog mkEv s s []
  | step {s t u : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (hrun : s.status = .Running)
      (hfetch : prog.fetchMem s.mem s.pc = some i)
      (hret : isReturn i = false)
      (hcall : isCall i = false)
      (hs1 : t = prog.evalInst i s)
      (hrest : DSeg prog mkEv t u evs) :
      DSeg prog mkEv s u (mkEv i s :: evs)

private theorem DSeg.toDWalk {prog mkEv s t f evs₁ evs₂}
    (a : DSeg prog mkEv s t evs₁) (b : DWalk prog mkEv 0 t f evs₂) :
    DWalk prog mkEv 0 s f (evs₁ ++ evs₂) := by
  induction a with
  | nil _ => exact b
  | step r f' nr nc hs1 _ ih => exact dwalk_flat_step_eq r f' nr nc hs1 (ih b)

private theorem advancePC_readReg64 (s : Arm64.State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  unfold Fits at hfit; unfold Within addr
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a + j < 2 ^ 64)]
  omega

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h165 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h165, hinner, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sub_carry64_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem sub_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hx := x.isLt; have hy := y.isLt
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, beq_false_of_ne hne]

private theorem step_cmp_rr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rn rm : BitVec 5)
    (hins : ins = .addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) :
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    s'.pstate.z = decide (x = y) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, sub_carry64_c _ _, sub_carry64_z _ _, ?_⟩
  intro k
  simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64]

private theorem step_cmp_imm_1_x7 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 7#5)
    let s' := prog.evalInst i19 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (1 ≤ x.toNat) ∧
    s'.pstate.z = decide (x = 1#64) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i19 s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr 7#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 7#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i19 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
  rw [heval, h1]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact sub_carry64_c (s.readReg64 (.gpr 7#5)) 1#64
  · exact sub_carry64_z (s.readReg64 (.gpr 7#5)) 1#64
  · intro k
    simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64,
      Arm64.State.readReg64]

private theorem step_ccmp_eq_rr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rn rm : BitVec 5)
    (hins : ins = .condCompareReg .W64 true (.gpr rn) (.gpr rm) 0#4 .EQ) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = (s.pstate.z && decide (s.readReg64 (.gpr rn) = s.readReg64 (.gpr rm))) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.condCompareReg .W64 true (.gpr rn) (.gpr rm) 0#4 .EQ) s =
      if s.pstate.z then
        (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC
      else
        (s.setPState (PState.ofBits4 0#4)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execCondCompare
    simp [ConditionHolds, evalAddSub, Arm64.State.readReg]
  rw [heval]
  by_cases hz : s.pstate.z
  · simp only [hz, ↓reduceIte, Bool.true_and]
    refine ⟨rfl, rfl, rfl, rfl, sub_carry64_z _ _, fun _ => rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_csinc_ne_same (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rd : BitVec 5)
    (hins : ins = .condSelect .W64 .CSINC (.gpr rd) (.gpr rd) (.gpr rd) .NE)
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = (if s.pstate.z then s.readReg64 (.gpr rd) + 1#64 else s.readReg64 (.gpr rd)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.condSelect .W64 .CSINC (.gpr rd) (.gpr rd) (.gpr rd) .NE) s =
      (s.writeReg64 (.gpr rd)
        (if s.pstate.z then s.readReg64 (.gpr rd) + 1#64 else s.readReg64 (.gpr rd))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg, Arm64.State.readReg]
    cases s.pstate.z <;> rfl
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd]

private theorem step_cset_hi_x0 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i20 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = (if s.pstate.c && !s.pstate.z then 1#64 else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i20 s =
      (s.writeReg64 (.gpr 0#5) (if s.pstate.c && !s.pstate.z then 1#64 else 0#64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i20 Arm64.execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg, Arm64.State.readReg]
    cases s.pstate.c <;> cases s.pstate.z <;> rfl
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide)]

private theorem step_madd (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rd rn rm ra : BitVec 5)
    (hins : ins = .dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra))
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) (.gpr ra)) s =
      (s.writeReg64 (.gpr rd)
        (s.readReg64 (.gpr ra) + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execDataProc3
    simp [Arm64.State.writeReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd]

private theorem step_ldr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hins : ins = .ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off))
    (hrt : rt ≠ 31#5)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_add_rr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rd rn rm : BitVec 5)
    (hins : ins = .addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0)
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).1).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd, addWithCarry64_false_res]

private theorem step_add_imm (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rd rn : BitVec 5) (imm : BitVec 12)
    (hins : ins = .addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false)
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s =
      (s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (imm.zeroExtend 64) false).1).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd, addWithCarry64_false_res]

private theorem step_sub_imm1_x6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i17 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 6#5) - 1#64 ∧
    (∀ k : BitVec 5, k ≠ 6#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i17 s =
      (s.writeReg64 (.gpr 6#5) (AddWithCarry64 (s.readReg64 (.gpr 6#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).1).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i17 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  have hsub : (AddWithCarry64 (s.readReg64 (.gpr 6#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).1 =
      s.readReg64 (.gpr 6#5) - 1#64 := by
    unfold AddWithCarry64
    dsimp only
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    have hx := (s.readReg64 (.gpr 6#5)).isLt
    have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
    rw [h1]; simp only [↓reduceIte]
    change ((1#65 + ((~~~(1#64)).setWidth 65 + (s.readReg64 (.gpr 6#5)).setWidth 65)).setWidth 64).toNat =
      (s.readReg64 (.gpr 6#5) - 1#64).toNat
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide), hsub]

private theorem step_cbz (prog : Arm64.Program) (ins : Arm64.Instr) (rt : BitVec 5) (off : BitVec 64)
    (s : Arm64.State) (hins : ins = .cbz .W64 false (.gpr rt) off) :
    let s' := prog.evalInst ins s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.cbz .W64 false (.gpr rt) off) s =
      if (s.readReg64 (.gpr rt) == 0#64) = true then s.setPC (s.pc + off) else s.advancePC := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg]
  rw [heval]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_b (prog : Arm64.Program) (ins : Arm64.Instr) (off : BitVec 64) (s : Arm64.State)
    (hins : ins = .b off) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_movz (prog : Arm64.Program) (ins : Arm64.Instr) (rd : BitVec 5) (imm : BitVec 16)
    (s : Arm64.State) (hins : ins = .moveWide .W64 .MOVZ (.gpr rd) imm 0) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd]
  simp

private theorem step_ret (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (hins : ins = .ret (.gpr 30#5)) :
    let s' := prog.evalInst ins s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem dataAccesses_ldr (s : Arm64.State) (rt rn : BitVec 5) (off : BitVec 64) :
    dataAccesses (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      [⟨false, s.readReg64 (.gpr rn) + off, 8⟩] := by
  simp [dataAccesses, evalAddrMode, Arm64.MemWidth.bytes]

/-! ### Store / Block Helpers -/

private theorem fits_bo {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_BLOCKS_OFFSET) 8 := by
  unfold Fits STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE at *; omega

private theorem fits_bc {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_BLOCKS_COUNT) 8 := by
  unfold Fits STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE at *; omega

private theorem blocksCount_lt (m : Lantern.Reference.Memory) (a : Args) :
    blocksCount m a < 2 ^ 64 := by
  unfold blocksCount
  exact readLE_lt m (a.store + STORE_BLOCKS_COUNT) 8

private theorem blocksPartOffset_lt (m : Lantern.Reference.Memory) (a : Args) :
    blocksPartOffset m a < 2 ^ 64 := by
  unfold blocksPartOffset
  exact readLE_lt m (a.store + STORE_BLOCKS_OFFSET) 8

private theorem canRead_within {m : Lantern.Reference.Memory} {a : Args} {e : Env}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {b : Nat} (hfit : Fits b 8) (hrd : ∀ j < 8, spec.readable m a (addr (b + j))) :
    e.state.mem.canRead (addr b) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hadm.readPerm
  rw [addr_add_nat b j (by unfold Fits at hfit; omega)]
  exact hrd j hj

private theorem canRead_store_field {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hstore : Fits a.store STORE_FIXED)
    {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits (a.store + off) 8) :
    e.state.mem.canRead (addr (a.store + off)) 8 = true := by
  apply canRead_within hadm hfit
  intro j hj
  refine Or.inl ?_
  change Within a.store STORE_FIXED (addr (a.store + off + j))
  dsimp only [Within, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstore; omega)]
  omega

private theorem canRead_node_field {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfit_base : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    {idx : Nat} (hidx : idx < blocksCount m a)
    {off : Nat} (hoff : off + 8 ≤ blockNodeSize a.preset)
    (hfit : Fits (blockNodeAddr a.preset m a idx + off) 8) :
    e.state.mem.canRead (addr (blockNodeAddr a.preset m a idx + off)) 8 = true := by
  apply canRead_within hadm hfit
  intro j hj
  refine Or.inr ?_
  change Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset)
    (addr (blockNodeAddr a.preset m a idx + off + j))
  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  have hlt_blk : idx * blockNodeSize a.preset + (off + j) <
      blocksCount m a * blockNodeSize a.preset := by
    calc idx * blockNodeSize a.preset + (off + j)
        < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
      _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
      _ ≤ blocksCount m a * blockNodeSize a.preset := hstride_le
  dsimp only [Within, Lantern.Reference.addr, blockNodeAddr] at *
  unfold Fits at hfit_base
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem read64_eq_u64At_bv (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (k : Nat) :
    mem.read64 (addr k) = BitVec.ofNat 64 (u64At m k) := by
  have hlt : u64At m k < 2 ^ 64 := by
    rw [← read64_toNat_eq_u64At mem m hm k]
    exact (mem.read64 (addr k)).isLt
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm k, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem nodeProposerIndex_lt (p : Preset) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    nodeProposerIndex p m a i < 2 ^ 64 := by
  unfold nodeProposerIndex; exact readLE_lt m _ 8

private theorem nodeSlot_lt (p : Preset) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    nodeSlot p m a i < 2 ^ 64 := by
  unfold nodeSlot; exact readLE_lt m _ 8

/-! ### Expected Trace Shapes (`expectedAccesses`, `expectedSteps`) -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) :
    Nat → List DataAccess
  | 0 => []
  | k + 1 =>
      [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
       ⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT), 8⟩] ++
      loopAccesses m a (idx + 1) k

private def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
   ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
   ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT), 8⟩,
   ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
   ⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩] ++
  loopAccesses m a 0 (blocksCount m a)

private def loopSteps (rem : Nat) : Nat :=
  9 * rem + 4

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 + loopSteps (blocksCount m a)

private theorem expectedSteps_eq (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a = 9 * blocksCount m a + 14 := by
  unfold expectedSteps loopSteps; omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  rw [expectedSteps_eq]; exact Nat.le_refl _

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem dataBytes_false_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e false evs =
      ((evs.flatMap Event.accesses).flatMap DataAccess.addresses).filter (pubFilter e) := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == false) =
      evs.flatMap Event.accesses := by
    rw [List.filter_eq_self]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]; rfl

private theorem dataBytes_true_nil_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e true evs = [] := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == true) = [] := by
    rw [List.filter_eq_nil_iff]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]; rfl

private theorem loopAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx acc, acc ∈ loopAccesses m a idx rem → acc.write = false
  | 0, _, _, h => by cases h
  | k + 1, idx, acc, h => by
    simp only [loopAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | hrest
    · rfl
    · rfl
    · exact loopAccesses_writes_false m a k (idx + 1) acc hrest

private theorem expectedAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args)
    {acc : DataAccess} (h : acc ∈ expectedAccesses m a) : acc.write = false := by
  unfold expectedAccesses at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl) | hloop
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact loopAccesses_writes_false m a (blocksCount m a) 0 acc hloop

/-! ### Epilogue (`word 19..21`) & Loop (`word 10..18`) -/

private theorem eval_epilogue (e : Env) (a : Args) (s : Arm64.State)
    (finalAcc : Nat) (hacc_lt : finalAcc < 2 ^ 64)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv) (hload : e.prog.CodeLoaded e.state.mem)
    (hrun : s.status = .Running) (hmem : s.mem = e.state.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 19)) (hsp : s.sp = e.state.sp)
    (hx7 : s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 finalAcc)
    (hcs_hi : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hcs_18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = (if 1 < finalAcc then 1 else 0) ∧
      f.mem = e.state.mem ∧
      Returned e f ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hfetch_k : ∀ (st : Arm64.State) (n : Fin 22),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * n.val) →
      e.prog.fetchMem st.mem st.pc = some (instrAt a.preset n) := by
    intro st n hm hp
    rw [hm, hp, hprog]
    have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
      (by rw [← hprog]; exact hload) ⟨n.val, by rw [presetWords_size]; exact n.isLt⟩
    rw [hf, decode_presetWord a.preset n]
  have hf19 : e.prog.fetchMem s.mem s.pc = some i19 := hfetch_k s ⟨19, by decide⟩ hmem hpc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i19 s := ⟨_, rfl⟩
  have hst19 := step_cmp_imm_1_x7 e.prog s
  rw [← hs1_eq] at hst19
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_c, hs1_z, hs1_regs⟩ := hst19
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 20) := by
    rw [hs1_pc0, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hf20 : e.prog.fetchMem s1.mem s1.pc = some i20 := hfetch_k s1 ⟨20, by decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i20 s1 := ⟨_, rfl⟩
  have hst20 := step_cset_hi_x0 e.prog s1
  rw [← hs2_eq] at hst20
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x0, hs2_regs⟩ := hst20
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hf21 : e.prog.fetchMem s2.mem s2.pc = some i21 := hfetch_k s2 ⟨21, by decide⟩ hs2_mem hs2_pc
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i21 s2 := ⟨_, rfl⟩
  have hst21 := step_ret e.prog i21 s2 rfl
  rw [← hf_eq] at hst21
  obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst21
  have hf_run : f.status = .Running := by rw [hf_run0, hs2_run]
  have hw : DWalk e.prog e.mkEvent 0 s f
      [e.mkEvent i19 s, e.mkEvent i20 s1, e.mkEvent i21 s2] :=
    dwalk_flat_step_eq hrun hf19 rfl rfl hs1_eq
      (dwalk_flat_step_eq hs1_run hf20 rfl rfl hs2_eq
        (by rw [hf_eq]; exact .last hs2_run hf21 rfl (by rw [← hf_eq]; exact hf_run)))
  have hi_cond : (s1.pstate.c && !s1.pstate.z) = decide (1 < finalAcc) := by
    rw [hs1_c, hs1_z, hx7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt]
    by_cases h1 : 1 < finalAcc
    · have hge : 1 ≤ finalAcc := by omega
      have hne : BitVec.ofNat 64 finalAcc ≠ 1#64 := fun heq => by
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_lt] at this
        change finalAcc = 1 at this; omega
      simp [h1, hge, hne]
    · by_cases h0 : finalAcc = 0
      · subst h0; simp
      · have h_eq : finalAcc = 1 := by omega
        subst h_eq; simp
  refine ⟨f, [e.mkEvent i19 s, e.mkEvent i20 s1, e.mkEvent i21 s2], hw, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
  · change (f.readReg64 (.gpr 0#5)).toNat = if 1 < finalAcc then 1 else 0
    rw [hf_regs 0#5, hs2_x0, hi_cond]
    by_cases h : 1 < finalAcc <;> simp [h]
  · rw [hf_mem0, hs2_mem]
  · change f.pc = e.state.readReg64 (.gpr 30#5)
    rw [hf_pc0, hs2_regs 30#5 (by decide), hs1_regs 30#5, hx30]
  · rw [hf_sp0, hs2_sp]
  · intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 0#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
      omega
    exact (hf_regs _).trans ((hs2_regs _ hne).trans ((hs1_regs _).trans (hcs_hi k hk1 hk2)))
  · exact (hf_regs _).trans ((hs2_regs 18#5 (by decide)).trans ((hs1_regs 18#5).trans hcs_18))
  · simp [hmk, mkEv, i19, i20, i21, dataAccesses]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
    · exact ⟨hsp, rfl⟩
    · exact ⟨hs1_sp, rfl⟩
    · exact ⟨hs2_sp, rfl⟩

set_option maxHeartbeats 800000 in
private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (targetProposer targetSlot : Nat)
    (htp : targetProposer < 2 ^ 64) (hts : targetSlot < 2 ^ 64)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfit_base : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset)) :
    ∀ (rem idx acc : Nat) (s : Arm64.State),
      idx + rem = blocksCount m a →
      acc ≤ idx →
      s.status = .Running → s.mem = e.state.mem →
      s.pc = e.base + BitVec.ofNat 64 (4 * 10) → s.sp = e.state.sp →
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 targetProposer →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 targetSlot →
      s.readReg64 (.gpr 5#5) = addr (blockNodeAddr a.preset m a idx) →
      s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        (f.readReg64 (argReg 0)).toNat =
          (if 1 < acc + countMatchingNodes m a targetProposer targetSlot idx rem then 1 else 0) ∧
        f.mem = e.state.mem ∧
        Returned e f ∧
        evs.flatMap Event.accesses = loopAccesses m a idx rem ∧
        evs.length = loopSteps rem ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none)
  | 0, idx, acc, s, hsum, hacc_le, hrun, hmem, hpc, hsp, _, _, _, hx6, hx7, hcs_hi, hcs_18, hx30 => by
    have hload := hadm.loaded
    have hcnt_lt := blocksCount_lt m a
    have hacc_lt : acc < 2 ^ 64 := by omega
    have hf10 : e.prog.fetchMem s.mem s.pc = some i10 := by
      rw [hmem, hpc, hprog]
      have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
        (by rw [← hprog]; exact hload) ⟨10, by rw [presetWords_size]; decide⟩
      rw [hf, decode_presetWord a.preset ⟨10, by decide⟩]; rfl
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i10 s := ⟨_, rfl⟩
    have hst10 := step_cbz e.prog i10 6#5 0x24#64 s rfl
    rw [← hs1_eq] at hst10
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst10
    have hcond : (s.readReg64 (.gpr 6#5) == 0#64) = true := by rw [hx6]; decide
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
      have hpc_ite : (if (s.readReg64 (.gpr 6#5) == 0#64) = true then s.pc + 0x24#64 else s.pc + 4#64) =
          s.pc + 0x24#64 := by rw [hcond]; rfl
      rw [hs1_pc0, hpc_ite, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    obtain ⟨f, evs_ep, hw_ep, hx0_ep, hf_mem, hret_f, hacc_ep, hlen_ep, hlow_ep⟩ :=
      eval_epilogue e a s1 acc hacc_lt hprog hmk hload hs1_run hs1_mem hs1_pc hs1_sp
        ((hs1_regs 7#5).trans hx7)
        (fun k hk1 hk2 => (hs1_regs _).trans (hcs_hi k hk1 hk2))
        ((hs1_regs _).trans hcs_18) ((hs1_regs _).trans hx30)
    have hw : DWalk e.prog e.mkEvent 0 s f (e.mkEvent i10 s :: evs_ep) :=
      dwalk_flat_step_eq hrun hf10 rfl rfl hs1_eq hw_ep
    refine ⟨f, e.mkEvent i10 s :: evs_ep, hw, ?_, hf_mem, hret_f, ?_, ?_, ?_⟩
    · have h_eq : countMatchingNodes m a targetProposer targetSlot idx 0 = 0 := rfl
      rw [h_eq, Nat.add_zero]; exact hx0_ep
    · simp [hmk, mkEv, i10, dataAccesses, hacc_ep, loopAccesses]
    · simp [hlen_ep, loopSteps]
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hev
      · rw [hmk]; exact ⟨hsp, rfl⟩
      · exact hlow_ep ev hev
  | k + 1, idx, acc, s, hsum, hacc_le, hrun, hmem, hpc, hsp, hx3, hx4, hx5, hx6, hx7, hcs_hi, hcs_18, hx30 => by
    have hload := hadm.loaded
    have hmem_read : ∀ p, e.state.mem.read8 p = m p := hadm.memory
    have hcnt_lt := blocksCount_lt m a
    have hidx_lt : idx < blocksCount m a := by omega
    have hacc_lt : acc < 2 ^ 64 := by omega
    have hacc1_lt : acc + 1 < 2 ^ 64 := by omega
    have hpi_fit : Fits (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX) 8 := by
      unfold Fits blockNodeAddr BLOCK_NODE_PROPOSER_INDEX
      have hsz : 80 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
      have h2 : blocksBase m a + blocksCount m a * blockNodeSize a.preset ≤ 2 ^ 64 := hfit_base
      have h3 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : idx * blockNodeSize a.preset + blockNodeSize a.preset = (idx + 1) * blockNodeSize a.preset :=
        (Nat.succ_mul idx _).symm
      omega
    have hsl_fit : Fits (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) 8 := by
      unfold Fits blockNodeAddr BLOCK_NODE_SLOT
      have hsz : 72 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
      have h2 : blocksBase m a + blocksCount m a * blockNodeSize a.preset ≤ 2 ^ 64 := hfit_base
      have h3 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : idx * blockNodeSize a.preset + blockNodeSize a.preset = (idx + 1) * blockNodeSize a.preset :=
        (Nat.succ_mul idx _).symm
      omega
    have hpi_add_lt : blockNodeAddr a.preset m a idx + 0x48 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_PROPOSER_INDEX at hpi_fit; omega
    have hsl_add_lt : blockNodeAddr a.preset m a idx + 0x40 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_SLOT at hsl_fit; omega
    have hadd_pi : addr (blockNodeAddr a.preset m a idx) + 0x48#64 =
        addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX) := by
      simpa [BLOCK_NODE_PROPOSER_INDEX] using addr_add_nat (blockNodeAddr a.preset m a idx) 0x48 hpi_add_lt
    have hadd_sl : addr (blockNodeAddr a.preset m a idx) + 0x40#64 =
        addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) := by
      simpa [BLOCK_NODE_SLOT] using addr_add_nat (blockNodeAddr a.preset m a idx) 0x40 hsl_add_lt
    have hcan_pi : e.state.mem.canRead (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX)) 8 = true :=
      canRead_node_field hadm hfit_base hidx_lt
        (by unfold BLOCK_NODE_PROPOSER_INDEX; cases a.preset <;> decide) hpi_fit
    have hcan_sl : e.state.mem.canRead (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)) 8 = true :=
      canRead_node_field hadm hfit_base hidx_lt
        (by unfold BLOCK_NODE_SLOT; cases a.preset <;> decide) hsl_fit
    have hfetch_k : ∀ (st : Arm64.State) (n : Fin 22),
        st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * n.val) →
        e.prog.fetchMem st.mem st.pc = some (instrAt a.preset n) := by
      intro st n hm hp
      rw [hm, hp, hprog]
      have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
        (by rw [← hprog]; exact hload) ⟨n.val, by rw [presetWords_size]; exact n.isLt⟩
      rw [hf, decode_presetWord a.preset n]
    -- word 10: cbz x6, +0x24 (not taken)
    have hf10 : e.prog.fetchMem s.mem s.pc = some i10 := hfetch_k s ⟨10, by decide⟩ hmem hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i10 s := ⟨_, rfl⟩
    have hst10 := step_cbz e.prog i10 6#5 0x24#64 s rfl
    rw [← hs1_eq] at hst10
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst10
    have hx6_ne : (s.readReg64 (.gpr 6#5) == 0#64) = false := by
      rw [hx6]
      apply beq_false_of_ne
      intro h0
      have h0' := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h0'
      change k + 1 = 0 at h0'
      omega
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
      have hpc_ite : (if (s.readReg64 (.gpr 6#5) == 0#64) = true then s.pc + 0x24#64 else s.pc + 4#64) =
          s.pc + 4#64 := by rw [hx6_ne]; rfl
      rw [hs1_pc0, hpc_ite, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    -- word 11: ldr x8, [x5, #0x48]
    have hf11 : e.prog.fetchMem s1.mem s1.pc = some i11 := hfetch_k s1 ⟨11, by decide⟩ hs1_mem hs1_pc
    have hea11 : s1.readReg64 (.gpr 5#5) + 0x48#64 =
        addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX) := by
      rw [hs1_regs 5#5, hx5, hadd_pi]
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i11 s1 := ⟨_, rfl⟩
    have hst11 := step_ldr e.prog i11 s1 8#5 5#5 0x48#64
      (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX))
      rfl (by decide) hea11 (by rw [hs1_mem]; exact hcan_pi)
    rw [← hs2_eq] at hst11
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x8, hs2_regs⟩ := hst11
    have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_x8_val : s2.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (nodeProposerIndex a.preset m a idx) := by
      rw [hs2_x8, hs1_mem]
      simpa [nodeProposerIndex, u64At] using read64_eq_u64At_bv e.state.mem m hmem_read _
    -- word 12: ldr x2, [x5, #0x40]
    have hf12 : e.prog.fetchMem s2.mem s2.pc = some i12 := hfetch_k s2 ⟨12, by decide⟩ hs2_mem hs2_pc
    have hea12 : s2.readReg64 (.gpr 5#5) + 0x40#64 =
        addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) := by
      rw [hs2_regs 5#5 (by decide), hs1_regs 5#5, hx5, hadd_sl]
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i12 s2 := ⟨_, rfl⟩
    have hst12 := step_ldr e.prog i12 s2 2#5 5#5 0x40#64
      (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT))
      rfl (by decide) hea12 (by rw [hs2_mem]; exact hcan_sl)
    rw [← hs3_eq] at hst12
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x2, hs3_regs⟩ := hst12
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_x2_val : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (nodeSlot a.preset m a idx) := by
      rw [hs3_x2, hs2_mem]
      simpa [nodeSlot, u64At] using read64_eq_u64At_bv e.state.mem m hmem_read _
    -- word 13: cmp x8, x3
    have hf13 : e.prog.fetchMem s3.mem s3.pc = some i13 := hfetch_k s3 ⟨13, by decide⟩ hs3_mem hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i13 s3 := ⟨_, rfl⟩
    have hst13 := step_cmp_rr e.prog i13 s3 8#5 3#5 rfl
    rw [← hs4_eq] at hst13
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_z, hs4_regs⟩ := hst13
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    -- word 14: ccmp x2, x4, #0, eq
    have hf14 : e.prog.fetchMem s4.mem s4.pc = some i14 := hfetch_k s4 ⟨14, by decide⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i14 s4 := ⟨_, rfl⟩
    have hst14 := step_ccmp_eq_rr e.prog i14 s4 2#5 4#5 rfl
    rw [← hs5_eq] at hst14
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_z, hs5_regs⟩ := hst14
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hmatch_z : s5.pstate.z =
        (nodeProposerIndex a.preset m a idx == targetProposer &&
         nodeSlot a.preset m a idx == targetSlot) := by
      have hx8_3 : s3.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (nodeProposerIndex a.preset m a idx) := by
        rw [hs3_regs 8#5 (by decide), hs2_x8_val]
      have hx3_3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 targetProposer := by
        rw [hs3_regs 3#5 (by decide), hs2_regs 3#5 (by decide), hs1_regs 3#5, hx3]
      have hx2_4 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (nodeSlot a.preset m a idx) := by
        rw [hs4_regs 2#5, hs3_x2_val]
      have hx4_4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 targetSlot := by
        rw [hs4_regs 4#5, hs3_regs 4#5 (by decide), hs2_regs 4#5 (by decide), hs1_regs 4#5, hx4]
      rw [hs5_z, hs4_z, hx8_3, hx3_3, hx2_4, hx4_4]
      have hp_lt := nodeProposerIndex_lt a.preset m a idx
      have hsl_lt := nodeSlot_lt a.preset m a idx
      have hdec1 : decide (BitVec.ofNat 64 (nodeProposerIndex a.preset m a idx) = BitVec.ofNat 64 targetProposer) =
          (nodeProposerIndex a.preset m a idx == targetProposer) := by
        by_cases h : nodeProposerIndex a.preset m a idx = targetProposer
        · simp [h]
        · have hne : BitVec.ofNat 64 (nodeProposerIndex a.preset m a idx) ≠ BitVec.ofNat 64 targetProposer := by
            intro heq; apply h
            have := congrArg BitVec.toNat heq
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htp] at this
          simp [h, hne]
      have hdec2 : decide (BitVec.ofNat 64 (nodeSlot a.preset m a idx) = BitVec.ofNat 64 targetSlot) =
          (nodeSlot a.preset m a idx == targetSlot) := by
        by_cases h : nodeSlot a.preset m a idx = targetSlot
        · simp [h]
        · have hne : BitVec.ofNat 64 (nodeSlot a.preset m a idx) ≠ BitVec.ofNat 64 targetSlot := by
            intro heq; apply h
            have := congrArg BitVec.toNat heq
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hts] at this
          simp [h, hne]
      rw [hdec1, hdec2]
    -- word 15: cinc x7, x7, eq
    have hf15 : e.prog.fetchMem s5.mem s5.pc = some i15 := hfetch_k s5 ⟨15, by decide⟩ hs5_mem hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i15 s5 := ⟨_, rfl⟩
    have hst15 := step_csinc_ne_same e.prog i15 s5 7#5 rfl (by decide)
    rw [← hs6_eq] at hst15
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x7, hs6_regs⟩ := hst15
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    let acc' := if nodeProposerIndex a.preset m a idx == targetProposer &&
                   nodeSlot a.preset m a idx == targetSlot then acc + 1 else acc
    have hs5_x7 : s5.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc := by
      rw [hs5_regs 7#5, hs4_regs 7#5, hs3_regs 7#5 (by decide), hs2_regs 7#5 (by decide),
        hs1_regs 7#5, hx7]
    have hs6_x7_val : s6.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc' := by
      rw [hs6_x7, hmatch_z, hs5_x7]
      dsimp only [acc']
      split
      · rw [BitVec.ofNat_add]
      · rfl
    -- word 16: add x5, x5, #blockNodeSize
    have hf16 : e.prog.fetchMem s6.mem s6.pc = some (i16 a.preset) := hfetch_k s6 ⟨16, by decide⟩ hs6_mem hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst (i16 a.preset) s6 := ⟨_, rfl⟩
    have hst16 := step_add_imm e.prog (i16 a.preset) s6 5#5 5#5 (BitVec.ofNat 12 (blockNodeSize a.preset)) rfl (by decide)
    rw [← hs7_eq] at hst16
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x5, hs7_regs⟩ := hst16
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hnext_addr : s6.readReg64 (.gpr 5#5) + (BitVec.ofNat 12 (blockNodeSize a.preset)).zeroExtend 64 =
        addr (blockNodeAddr a.preset m a (idx + 1)) := by
      rw [hs6_regs 5#5 (by decide), hs5_regs 5#5, hs4_regs 5#5, hs3_regs 5#5 (by decide),
        hs2_regs 5#5 (by decide), hs1_regs 5#5, hx5]
      have heq_imm : (BitVec.ofNat 12 (blockNodeSize a.preset)).zeroExtend 64 =
          BitVec.ofNat 64 (blockNodeSize a.preset) := by
        cases a.preset <;> decide
      have hsum_addr : blockNodeAddr a.preset m a idx + blockNodeSize a.preset =
          blockNodeAddr a.preset m a (idx + 1) := by
        unfold blockNodeAddr; rw [Nat.succ_mul]; omega
      rw [heq_imm]
      unfold addr
      rw [← BitVec.ofNat_add, hsum_addr]
    -- word 17: sub x6, x6, #1
    have hf17 : e.prog.fetchMem s7.mem s7.pc = some i17 := hfetch_k s7 ⟨17, by decide⟩ hs7_mem hs7_pc
    obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i17 s7 := ⟨_, rfl⟩
    have hst17 := step_sub_imm1_x6 e.prog s7
    rw [← hs8_eq] at hst17
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x6, hs8_regs⟩ := hst17
    have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
    have hs8_mem : s8.mem = e.state.mem := by rw [hs8_mem0, hs7_mem]
    have hs8_sp : s8.sp = e.state.sp := by rw [hs8_sp0, hs7_sp]
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
      rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    -- word 18: b -0x20
    have hf18 : e.prog.fetchMem s8.mem s8.pc = some i18 := hfetch_k s8 ⟨18, by decide⟩ hs8_mem hs8_pc
    obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = e.prog.evalInst i18 s8 := ⟨_, rfl⟩
    have hst18 := step_b e.prog i18 0xffffffffffffffe0#64 s8 rfl
    rw [← hs9_eq] at hst18
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_regs⟩ := hst18
    have hs9_run : s9.status = .Running := by rw [hs9_run0, hs8_run]
    have hs9_mem : s9.mem = e.state.mem := by rw [hs9_mem0, hs8_mem]
    have hs9_sp : s9.sp = e.state.sp := by rw [hs9_sp0, hs8_sp]
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    -- recursive step
    have hacc'_le : acc' ≤ idx + 1 := by dsimp only [acc']; split <;> omega
    have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 targetProposer := by
      rw [hs9_regs 3#5, hs8_regs 3#5 (by decide), hs7_regs 3#5 (by decide),
        hs6_regs 3#5 (by decide), hs5_regs 3#5, hs4_regs 3#5,
        hs3_regs 3#5 (by decide), hs2_regs 3#5 (by decide), hs1_regs 3#5, hx3]
    have hs9_x4 : s9.readReg64 (.gpr 4#5) = BitVec.ofNat 64 targetSlot := by
      rw [hs9_regs 4#5, hs8_regs 4#5 (by decide), hs7_regs 4#5 (by decide),
        hs6_regs 4#5 (by decide), hs5_regs 4#5, hs4_regs 4#5,
        hs3_regs 4#5 (by decide), hs2_regs 4#5 (by decide), hs1_regs 4#5, hx4]
    have hs9_x5 : s9.readReg64 (.gpr 5#5) = addr (blockNodeAddr a.preset m a (idx + 1)) := by
      rw [hs9_regs 5#5, hs8_regs 5#5 (by decide), hs7_x5, hnext_addr]
    have hs9_x6 : s9.readReg64 (.gpr 6#5) = BitVec.ofNat 64 k := by
      rw [hs9_regs 6#5, hs8_x6, hs7_regs 6#5 (by decide), hs6_regs 6#5 (by decide),
        hs5_regs 6#5, hs4_regs 6#5, hs3_regs 6#5 (by decide),
        hs2_regs 6#5 (by decide), hs1_regs 6#5, hx6]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      have h1m : 1 % 2 ^ 64 = 1 := rfl
      rw [h1m]
      omega
    have hs9_x7 : s9.readReg64 (.gpr 7#5) = BitVec.ofNat 64 acc' := by
      rw [hs9_regs 7#5, hs8_regs 7#5 (by decide), hs7_regs 7#5 (by decide), hs6_x7_val]
    have hs9_cs_hi : ∀ r, 19 ≤ r → r ≤ 29 → s9.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
      intro r hr1 hr2
      have hne5 : BitVec.ofNat 5 r ≠ 5#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
      have hne6 : BitVec.ofNat 5 r ≠ 6#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
      have hne7 : BitVec.ofNat 5 r ≠ 7#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
      have hne8 : BitVec.ofNat 5 r ≠ 8#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
      have hne2 : BitVec.ofNat 5 r ≠ 2#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
      change s9.readReg64 (.gpr (BitVec.ofNat 5 r)) = e.state.readReg64 (argReg r)
      rw [hs9_regs _, hs8_regs _ hne6, hs7_regs _ hne5, hs6_regs _ hne7,
        hs5_regs _, hs4_regs _, hs3_regs _ hne2, hs2_regs _ hne8, hs1_regs _]
      exact hcs_hi r hr1 hr2
    have hs9_cs_18 : s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      change s9.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
      rw [hs9_regs _, hs8_regs _ (by decide), hs7_regs _ (by decide), hs6_regs _ (by decide),
        hs5_regs _, hs4_regs _, hs3_regs _ (by decide), hs2_regs _ (by decide), hs1_regs _]
      exact hcs_18
    have hs9_x30 : s9.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs9_regs _, hs8_regs _ (by decide), hs7_regs _ (by decide), hs6_regs _ (by decide),
        hs5_regs _, hs4_regs _, hs3_regs _ (by decide), hs2_regs _ (by decide), hs1_regs _, hx30]
    obtain ⟨f, evs_rec, hw_rec, hx0_rec, hf_mem, hret_f, hacc_rec, hlen_rec, hlow_rec⟩ :=
      eval_loop e m a targetProposer targetSlot htp hts hprog hmk hadm hfit_base
        k (idx + 1) acc' s9 (by omega) hacc'_le
        hs9_run hs9_mem hs9_pc hs9_sp hs9_x3 hs9_x4 hs9_x5 hs9_x6 hs9_x7
        hs9_cs_hi hs9_cs_18 hs9_x30
    let evs0 : List Event :=
      [e.mkEvent i10 s, e.mkEvent i11 s1, e.mkEvent i12 s2,
       e.mkEvent i13 s3, e.mkEvent i14 s4, e.mkEvent i15 s5,
       e.mkEvent (i16 a.preset) s6, e.mkEvent i17 s7, e.mkEvent i18 s8]
    have hseg : DSeg e.prog e.mkEvent s s9 evs0 :=
      .step hrun hf10 rfl rfl hs1_eq
        (.step hs1_run hf11 rfl rfl hs2_eq
          (.step hs2_run hf12 rfl rfl hs3_eq
            (.step hs3_run hf13 rfl rfl hs4_eq
              (.step hs4_run hf14 rfl rfl hs5_eq
                (.step hs5_run hf15 rfl rfl hs6_eq
                  (.step hs6_run hf16 rfl rfl hs7_eq
                    (.step hs7_run hf17 rfl rfl hs8_eq
                      (.step hs8_run hf18 rfl rfl hs9_eq (.nil s9)))))))))
    have hseg_acc : evs0.flatMap Event.accesses =
        [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
         ⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT), 8⟩] := by
      simp only [evs0, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
        hmk, mkEv, i10, i11, i12, i13, i14, i15, i16, i17, i18,
        dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hea11, hea12]
      rfl
    have hw := hseg.toDWalk hw_rec
    refine ⟨f, evs0 ++ evs_rec, hw, ?_, hf_mem, hret_f, ?_, ?_, ?_⟩
    · have hsum_acc :
          acc' + countMatchingNodes m a targetProposer targetSlot (idx + 1) k =
          acc + countMatchingNodes m a targetProposer targetSlot idx (k + 1) := by
        dsimp only [countMatchingNodes, acc']
        by_cases h1 : nodeProposerIndex a.preset m a idx = targetProposer <;>
          by_cases h2 : nodeSlot a.preset m a idx = targetSlot <;>
          simp [h1, h2] <;> omega
      rw [hx0_rec, hsum_acc]
    · rw [List.flatMap_append, hseg_acc, hacc_rec]; rfl
    · simp only [evs0, List.length_append, List.length_cons, List.length_nil, hlen_rec, loopSteps]; omega
    · intro ev hev
      simp only [evs0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
      · rw [hmk]; exact ⟨hsp, rfl⟩
      · rw [hmk]; exact ⟨hs1_sp, rfl⟩
      · rw [hmk]; exact ⟨hs2_sp, rfl⟩
      · rw [hmk]; exact ⟨hs3_sp, rfl⟩
      · rw [hmk]; exact ⟨hs4_sp, rfl⟩
      · rw [hmk]; exact ⟨hs5_sp, rfl⟩
      · rw [hmk]; exact ⟨hs6_sp, rfl⟩
      · rw [hmk]; exact ⟨hs7_sp, rfl⟩
      · rw [hmk]; exact ⟨hs8_sp, rfl⟩
      · exact hlow_rec ev hev

/-! ### Main Preamble + Execution Theorem -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvar : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  obtain ⟨_, hv, hp, hprog, htb, hmk, hent0⟩ := hvar
  rw [variantWords_eq hv hp] at hprog htb
  have hload := hadm.loaded
  have hrun := hadm.running
  have hmem_read : ∀ p, e.state.mem.read8 p = m p := hadm.memory
  have hpc0 : e.state.pc = e.base := by
    have := hadm.pc; rw [hent0, BitVec.add_zero] at this; exact this
  have harg0 : e.state.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argReg, argsList, IsProposerEquivocation.argsList] using hadm.argRegs 0 (by simp [argsList, IsProposerEquivocation.argsList])
  have harg1 : e.state.readReg64 (.gpr 1#5) = addr a.node := by
    simpa [argReg, argsList, IsProposerEquivocation.argsList] using hadm.argRegs 1 (by simp [argsList, IsProposerEquivocation.argsList])
  have hstore_lt : a.store < 2 ^ 64 := hadm.argFit a.store (by simp [argsList, IsProposerEquivocation.argsList])
  have hnode_lt : a.node < 2 ^ 64 := hadm.argFit a.node (by simp [argsList, IsProposerEquivocation.argsList])
  have hfit_store : Fits a.store STORE_FIXED := hent.2.1
  have hfit_base : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) := hent.2.2.2.2.1
  have hnode_lt_cnt : a.node < blocksCount m a := hent.2.2.2.2.2.1
  have hcnt_lt := blocksCount_lt m a
  have hbo_lt := blocksPartOffset_lt m a
  have hbo_fit : Fits (a.store + STORE_BLOCKS_OFFSET) 8 := fits_bo hfit_store
  have hbc_fit : Fits (a.store + STORE_BLOCKS_COUNT) 8 := fits_bc hfit_store
  have hcan_bo : e.state.mem.canRead (addr (a.store + STORE_BLOCKS_OFFSET)) 8 = true :=
    canRead_store_field hadm hfit_store (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega) hbo_fit
  have hcan_bc : e.state.mem.canRead (addr (a.store + STORE_BLOCKS_COUNT)) 8 = true :=
    canRead_store_field hadm hfit_store (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; omega) hbc_fit
  have hbo_add_lt : a.store + 0x108 < 2 ^ 64 := by
    unfold Fits STORE_BLOCKS_OFFSET at hbo_fit; omega
  have hbc_add_lt : a.store + 0x110 < 2 ^ 64 := by
    unfold Fits STORE_BLOCKS_COUNT at hbc_fit; omega
  have hadd_bo : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
    simpa [STORE_BLOCKS_OFFSET] using addr_add_nat a.store 0x108 hbo_add_lt
  have hadd_bc : addr a.store + 0x110#64 = addr (a.store + STORE_BLOCKS_COUNT) := by
    simpa [STORE_BLOCKS_COUNT] using addr_add_nat a.store 0x110 hbc_add_lt
  have hsz_pos : 1 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
  have hbase_lt : blocksBase m a < 2 ^ 64 := by
    unfold Fits at hfit_base
    have h1 : blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hnode_pi_fit : Fits (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX) 8 := by
    unfold Fits blockNodeAddr BLOCK_NODE_PROPOSER_INDEX
    have hsz : 80 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
    have h2 : blocksBase m a + blocksCount m a * blockNodeSize a.preset ≤ 2 ^ 64 := hfit_base
    have h3 : (a.node + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : a.node * blockNodeSize a.preset + blockNodeSize a.preset =
        (a.node + 1) * blockNodeSize a.preset := (Nat.succ_mul a.node _).symm
    omega
  have hnode_sl_fit : Fits (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT) 8 := by
    unfold Fits blockNodeAddr BLOCK_NODE_SLOT
    have hsz : 72 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
    have h2 : blocksBase m a + blocksCount m a * blockNodeSize a.preset ≤ 2 ^ 64 := hfit_base
    have h3 : (a.node + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : a.node * blockNodeSize a.preset + blockNodeSize a.preset =
        (a.node + 1) * blockNodeSize a.preset := (Nat.succ_mul a.node _).symm
    omega
  have hcan_node_pi : e.state.mem.canRead (addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX)) 8 = true :=
    canRead_node_field hadm hfit_base hnode_lt_cnt
      (by unfold BLOCK_NODE_PROPOSER_INDEX; cases a.preset <;> decide) hnode_pi_fit
  have hcan_node_sl : e.state.mem.canRead (addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT)) 8 = true :=
    canRead_node_field hadm hfit_base hnode_lt_cnt
      (by unfold BLOCK_NODE_SLOT; cases a.preset <;> decide) hnode_sl_fit
  have hnode_pi_lt : blockNodeAddr a.preset m a a.node + 0x48 < 2 ^ 64 := by
    unfold Fits BLOCK_NODE_PROPOSER_INDEX at hnode_pi_fit; omega
  have hnode_sl_lt : blockNodeAddr a.preset m a a.node + 0x40 < 2 ^ 64 := by
    unfold Fits BLOCK_NODE_SLOT at hnode_sl_fit; omega
  have hadd_node_pi : addr (blockNodeAddr a.preset m a a.node) + 0x48#64 =
      addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX) := by
    simpa [BLOCK_NODE_PROPOSER_INDEX] using addr_add_nat (blockNodeAddr a.preset m a a.node) 0x48 hnode_pi_lt
  have hadd_node_sl : addr (blockNodeAddr a.preset m a a.node) + 0x40#64 =
      addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT) := by
    simpa [BLOCK_NODE_SLOT] using addr_add_nat (blockNodeAddr a.preset m a a.node) 0x40 hnode_sl_lt
  have hfetch_k : ∀ (st : Arm64.State) (n : Fin 22),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * n.val) →
      e.prog.fetchMem st.mem st.pc = some (instrAt a.preset n) := by
    intro st n hm hp
    rw [hm, hp, hprog]
    have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
      (by rw [← hprog]; exact hload) ⟨n.val, by rw [presetWords_size]; exact n.isLt⟩
    rw [hf, decode_presetWord a.preset n]
  -- word 0: ldr x16, [x0, #0x108]
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 :=
    hfetch_k e.state ⟨0, by decide⟩ rfl (by rw [hpc0]; simp)
  have hea0 : e.state.readReg64 (.gpr 0#5) + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
    rw [harg0, hadd_bo]
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog i0 e.state 16#5 0#5 0x108#64
    (addr (a.store + STORE_BLOCKS_OFFSET)) rfl (by decide) hea0 hcan_bo
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x16, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
  have hs1_mem : s1.mem = e.state.mem := hs1_mem0
  have hs1_sp : s1.sp = e.state.sp := hs1_sp0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hpc0]
  have hs1_x16_val : s1.readReg64 (.gpr 16#5) = addr (blocksPartOffset m a) := by
    rw [hs1_x16]
    simpa [blocksPartOffset, u64At] using read64_eq_u64At_bv e.state.mem m hmem_read _
  -- word 1: add x16, x0, x16
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := hfetch_k s1 ⟨1, by decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_add_rr e.prog i1 s1 16#5 0#5 16#5 rfl (by decide)
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x16, hs2_regs⟩ := hst1
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_x16_val : s2.readReg64 (.gpr 16#5) = addr (blocksBase m a) := by
    rw [hs2_x16, hs1_regs 0#5 (by decide), harg0, hs1_x16_val]
    exact addr_add_nat a.store (blocksPartOffset m a) hbase_lt
  -- word 2: mov x17, #blockNodeSize
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some (i2 a.preset) := hfetch_k s2 ⟨2, by decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst (i2 a.preset) s2 := ⟨_, rfl⟩
  have hst2 := step_movz e.prog (i2 a.preset) 17#5 (BitVec.ofNat 16 (blockNodeSize a.preset)) s2 rfl (by decide)
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x17, hs3_regs⟩ := hst2
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x17_val : s3.readReg64 (.gpr 17#5) = BitVec.ofNat 64 (blockNodeSize a.preset) := by
    rw [hs3_x17]
    cases a.preset <;> decide
  -- word 3: madd x2, x1, x17, x16
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := hfetch_k s3 ⟨3, by decide⟩ hs3_mem hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_madd e.prog i3 s3 2#5 1#5 17#5 16#5 rfl (by decide)
  rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x2, hs4_regs⟩ := hst3
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_x2_val : s4.readReg64 (.gpr 2#5) = addr (blockNodeAddr a.preset m a a.node) := by
    rw [hs4_x2, hs3_regs 16#5 (by decide), hs2_x16_val, hs3_regs 1#5 (by decide),
      hs2_regs 1#5 (by decide), hs1_regs 1#5 (by decide), harg1, hs3_x17_val]
    have hnsz_lt : blockNodeSize a.preset < 2 ^ 64 := by cases a.preset <;> decide
    have hnode_addr_lt : blockNodeAddr a.preset m a a.node < 2 ^ 64 := by
      unfold blockNodeAddr
      unfold Fits at hfit_base
      have h3 : (a.node + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : a.node * blockNodeSize a.preset + blockNodeSize a.preset =
          (a.node + 1) * blockNodeSize a.preset := (Nat.succ_mul a.node _).symm
      have hpos : 1 ≤ blockNodeSize a.preset := hsz_pos
      omega
    have hmul_lt : a.node * blockNodeSize a.preset < 2 ^ 64 := by
      unfold blockNodeAddr at hnode_addr_lt; omega
    apply BitVec.eq_of_toNat_eq
    unfold blockNodeAddr addr
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbase_lt, Nat.mod_eq_of_lt hnode_lt, Nat.mod_eq_of_lt hnsz_lt,
      Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt (by unfold blockNodeAddr at hnode_addr_lt; exact hnode_addr_lt)]
  -- word 4: ldr x3, [x2, #0x48]
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := hfetch_k s4 ⟨4, by decide⟩ hs4_mem hs4_pc
  have hea4 : s4.readReg64 (.gpr 2#5) + 0x48#64 =
      addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX) := by
    rw [hs4_x2_val, hadd_node_pi]
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hst4 := step_ldr e.prog i4 s4 3#5 2#5 0x48#64
    (addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX))
    rfl (by decide) hea4 (by rw [hs4_mem]; exact hcan_node_pi)
  rw [← hs5_eq] at hst4
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x3, hs5_regs⟩ := hst4
  have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
  have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_x3_val : s5.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (nodeProposerIndex a.preset m a a.node) := by
    rw [hs5_x3, hs4_mem]
    simpa [nodeProposerIndex, u64At] using read64_eq_u64At_bv e.state.mem m hmem_read _
  -- word 5: ldr x4, [x2, #0x40]
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := hfetch_k s5 ⟨5, by decide⟩ hs5_mem hs5_pc
  have hea5 : s5.readReg64 (.gpr 2#5) + 0x40#64 =
      addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT) := by
    rw [hs5_regs 2#5 (by decide), hs4_x2_val, hadd_node_sl]
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hst5 := step_ldr e.prog i5 s5 4#5 2#5 0x40#64
    (addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT))
    rfl (by decide) hea5 (by rw [hs5_mem]; exact hcan_node_sl)
  rw [← hs6_eq] at hst5
  obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x4, hs6_regs⟩ := hst5
  have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
  have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
  have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_x4_val : s6.readReg64 (.gpr 4#5) =
      BitVec.ofNat 64 (nodeSlot a.preset m a a.node) := by
    rw [hs6_x4, hs5_mem]
    simpa [nodeSlot, u64At] using read64_eq_u64At_bv e.state.mem m hmem_read _
  -- word 6: ldr x5, [x0, #0x108]
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := hfetch_k s6 ⟨6, by decide⟩ hs6_mem hs6_pc
  have hea6 : s6.readReg64 (.gpr 0#5) + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
    rw [hs6_regs 0#5 (by decide), hs5_regs 0#5 (by decide), hs4_regs 0#5 (by decide),
      hs3_regs 0#5 (by decide), hs2_regs 0#5 (by decide), hs1_regs 0#5 (by decide), harg0, hadd_bo]
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hst6 := step_ldr e.prog i6 s6 5#5 0#5 0x108#64
    (addr (a.store + STORE_BLOCKS_OFFSET)) rfl (by decide) hea6 (by rw [hs6_mem]; exact hcan_bo)
  rw [← hs7_eq] at hst6
  obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x5, hs7_regs⟩ := hst6
  have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
  have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
  have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
    rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs7_x5_val : s7.readReg64 (.gpr 5#5) = addr (blocksPartOffset m a) := by
    rw [hs7_x5, hs6_mem]
    simpa [blocksPartOffset, u64At] using read64_eq_u64At_bv e.state.mem m hmem_read _
  -- word 7: ldr x6, [x0, #0x110]
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := hfetch_k s7 ⟨7, by decide⟩ hs7_mem hs7_pc
  have hea7 : s7.readReg64 (.gpr 0#5) + 0x110#64 = addr (a.store + STORE_BLOCKS_COUNT) := by
    rw [hs7_regs 0#5 (by decide), hs6_regs 0#5 (by decide), hs5_regs 0#5 (by decide),
      hs4_regs 0#5 (by decide), hs3_regs 0#5 (by decide), hs2_regs 0#5 (by decide),
      hs1_regs 0#5 (by decide), harg0, hadd_bc]
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hst7 := step_ldr e.prog i7 s7 6#5 0#5 0x110#64
    (addr (a.store + STORE_BLOCKS_COUNT)) rfl (by decide) hea7 (by rw [hs7_mem]; exact hcan_bc)
  rw [← hs8_eq] at hst7
  obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x6, hs8_regs⟩ := hst7
  have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
  have hs8_mem : s8.mem = e.state.mem := by rw [hs8_mem0, hs7_mem]
  have hs8_sp : s8.sp = e.state.sp := by rw [hs8_sp0, hs7_sp]
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
    rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs8_x6_val : s8.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (blocksCount m a) := by
    rw [hs8_x6, hs7_mem]
    simpa [blocksCount, u64At] using read64_eq_u64At_bv e.state.mem m hmem_read _
  -- word 8: add x5, x0, x5
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := hfetch_k s8 ⟨8, by decide⟩ hs8_mem hs8_pc
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hst8 := step_add_rr e.prog i8 s8 5#5 0#5 5#5 rfl (by decide)
  rw [← hs9_eq] at hst8
  obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_x5, hs9_regs⟩ := hst8
  have hs9_run : s9.status = .Running := by rw [hs9_run0, hs8_run]
  have hs9_mem : s9.mem = e.state.mem := by rw [hs9_mem0, hs8_mem]
  have hs9_sp : s9.sp = e.state.sp := by rw [hs9_sp0, hs8_sp]
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs9_x5_val : s9.readReg64 (.gpr 5#5) = addr (blockNodeAddr a.preset m a 0) := by
    rw [hs9_x5, hs8_regs 0#5 (by decide), hs7_regs 0#5 (by decide), hs6_regs 0#5 (by decide),
      hs5_regs 0#5 (by decide), hs4_regs 0#5 (by decide), hs3_regs 0#5 (by decide),
      hs2_regs 0#5 (by decide), hs1_regs 0#5 (by decide), harg0,
      hs8_regs 5#5 (by decide), hs7_x5_val]
    have h0 : blockNodeAddr a.preset m a 0 = blocksBase m a := by unfold blockNodeAddr; simp
    rw [h0]
    exact addr_add_nat a.store (blocksPartOffset m a) hbase_lt
  -- word 9: mov x7, #0
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := hfetch_k s9 ⟨9, by decide⟩ hs9_mem hs9_pc
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hst9 := step_movz e.prog i9 7#5 0#16 s9 rfl (by decide)
  rw [← hs10_eq] at hst9
  obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_x7, hs10_regs⟩ := hst9
  have hs10_run : s10.status = .Running := by rw [hs10_run0, hs9_run]
  have hs10_mem : s10.mem = e.state.mem := by rw [hs10_mem0, hs9_mem]
  have hs10_sp : s10.sp = e.state.sp := by rw [hs10_sp0, hs9_sp]
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs10_pc0, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  -- run loop from s10
  have htp_lt := nodeProposerIndex_lt a.preset m a a.node
  have hts_lt := nodeSlot_lt a.preset m a a.node
  have hs10_x3 : s10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (nodeProposerIndex a.preset m a a.node) := by
    rw [hs10_regs 3#5 (by decide), hs9_regs 3#5 (by decide), hs8_regs 3#5 (by decide),
      hs7_regs 3#5 (by decide), hs6_regs 3#5 (by decide), hs5_x3_val]
  have hs10_x4 : s10.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (nodeSlot a.preset m a a.node) := by
    rw [hs10_regs 4#5 (by decide), hs9_regs 4#5 (by decide), hs8_regs 4#5 (by decide),
      hs7_regs 4#5 (by decide), hs6_x4_val]
  have hs10_x5 : s10.readReg64 (.gpr 5#5) = addr (blockNodeAddr a.preset m a 0) := by
    rw [hs10_regs 5#5 (by decide), hs9_x5_val]
  have hs10_x6 : s10.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (blocksCount m a) := by
    rw [hs10_regs 6#5 (by decide), hs9_regs 6#5 (by decide), hs8_x6_val]
  have hs10_x7 : s10.readReg64 (.gpr 7#5) = BitVec.ofNat 64 0 := hs10_x7
  have hs10_cs_hi : ∀ r, 19 ≤ r → r ≤ 29 → s10.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    intro r hr1 hr2
    have hne0 : BitVec.ofNat 5 r ≠ 0#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    have hne2 : BitVec.ofNat 5 r ≠ 2#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    have hne3 : BitVec.ofNat 5 r ≠ 3#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    have hne4 : BitVec.ofNat 5 r ≠ 4#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    have hne5 : BitVec.ofNat 5 r ≠ 5#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    have hne6 : BitVec.ofNat 5 r ≠ 6#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    have hne7 : BitVec.ofNat 5 r ≠ 7#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    have hne16 : BitVec.ofNat 5 r ≠ 16#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    have hne17 : BitVec.ofNat 5 r ≠ 17#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at this; omega
    change s10.readReg64 (.gpr (BitVec.ofNat 5 r)) = e.state.readReg64 (argReg r)
    rw [hs10_regs _ hne7, hs9_regs _ hne5, hs8_regs _ hne6, hs7_regs _ hne5,
      hs6_regs _ hne4, hs5_regs _ hne3, hs4_regs _ hne2, hs3_regs _ hne17,
      hs2_regs _ hne16, hs1_regs _ hne16]
    rfl
  have hs10_cs_18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change s10.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
    rw [hs10_regs _ (by decide), hs9_regs _ (by decide), hs8_regs _ (by decide),
      hs7_regs _ (by decide), hs6_regs _ (by decide), hs5_regs _ (by decide),
      hs4_regs _ (by decide), hs3_regs _ (by decide), hs2_regs _ (by decide),
      hs1_regs _ (by decide)]
    rfl
  have hs10_x30 : s10.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [hs10_regs _ (by decide), hs9_regs _ (by decide), hs8_regs _ (by decide),
      hs7_regs _ (by decide), hs6_regs _ (by decide), hs5_regs _ (by decide),
      hs4_regs _ (by decide), hs3_regs _ (by decide), hs2_regs _ (by decide),
      hs1_regs _ (by decide)]
  obtain ⟨f, evs_loop, hw_loop, hx0_loop, hf_mem, hret_f, hacc_loop, hlen_loop, hlow_loop⟩ :=
    eval_loop e m a (nodeProposerIndex a.preset m a a.node) (nodeSlot a.preset m a a.node)
      htp_lt hts_lt hprog hmk hadm hfit_base (blocksCount m a) 0 0 s10
      (Nat.zero_add _) (Nat.le_refl _) hs10_run hs10_mem hs10_pc hs10_sp
      hs10_x3 hs10_x4 hs10_x5 hs10_x6 hs10_x7 hs10_cs_hi hs10_cs_18 hs10_x30
  let evs0 : List Event :=
    [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent (i2 a.preset) s2,
     e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5,
     e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8, e.mkEvent i9 s9]
  have hseg : DSeg e.prog e.mkEvent e.state s10 evs0 :=
    .step hrun hf0 rfl rfl hs1_eq
      (.step hs1_run hf1 rfl rfl hs2_eq
        (.step hs2_run hf2 rfl rfl hs3_eq
          (.step hs3_run hf3 rfl rfl hs4_eq
            (.step hs4_run hf4 rfl rfl hs5_eq
              (.step hs5_run hf5 rfl rfl hs6_eq
                (.step hs6_run hf6 rfl rfl hs7_eq
                  (.step hs7_run hf7 rfl rfl hs8_eq
                    (.step hs8_run hf8 rfl rfl hs9_eq
                      (.step hs9_run hf9 rfl rfl hs10_eq (.nil s10))))))))))
  have hseg_acc : evs0.flatMap Event.accesses =
      [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
       ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
       ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_SLOT), 8⟩,
       ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
       ⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩] := by
    simp only [evs0, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      hmk, mkEv, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9,
      dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hea0, hea4, hea5, hea6, hea7]
    rfl
  have hw := hseg.toDWalk hw_loop
  have hacc_all : (evs0 ++ evs_loop).flatMap Event.accesses = expectedAccesses m a := by
    rw [List.flatMap_append, hseg_acc, hacc_loop]; rfl
  have hlen_all : (evs0 ++ evs_loop).length = expectedSteps m a := by
    simp only [evs0, List.length_append, List.length_cons, List.length_nil, hlen_loop, expectedSteps]
  have hlow_all : ∀ ev ∈ (evs0 ++ evs_loop), ev.low = e.state.sp ∧ ev.target = none := by
    intro ev hev
    dsimp only [evs0] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
    · rw [hmk]; exact ⟨rfl, rfl⟩
    · rw [hmk]; exact ⟨hs1_sp, rfl⟩
    · rw [hmk]; exact ⟨hs2_sp, rfl⟩
    · rw [hmk]; exact ⟨hs3_sp, rfl⟩
    · rw [hmk]; exact ⟨hs4_sp, rfl⟩
    · rw [hmk]; exact ⟨hs5_sp, rfl⟩
    · rw [hmk]; exact ⟨hs6_sp, rfl⟩
    · rw [hmk]; exact ⟨hs7_sp, rfl⟩
    · rw [hmk]; exact ⟨hs8_sp, rfl⟩
    · rw [hmk]; exact ⟨hs9_sp, rfl⟩
    · exact hlow_loop ev hev
  have h_all_false : ∀ acc ∈ (evs0 ++ evs_loop).flatMap Event.accesses, acc.write = false := by
    intro acc hacc
    rw [hacc_all] at hacc
    exact expectedAccesses_writes_false m a hacc
  have hwrites_nil : dataBytes e true (evs0 ++ evs_loop) = [] := dataBytes_true_nil_of_all e (evs0 ++ evs_loop) h_all_false
  have hstack_zero : stackUse e (evs0 ++ evs_loop) = 0 := stackUse_eq_zero_of_sp e (evs0 ++ evs_loop) (fun ev hev => (hlow_all ev hev).1)
  have hcalls_nil : calls e (evs0 ++ evs_loop) = [] := calls_eq_nil_of_all e (evs0 ++ evs_loop) (fun ev hev => (hlow_all ev hev).2)
  have hrd : dataBytes e false (evs0 ++ evs_loop) =
      ((expectedAccesses m a).flatMap DataAccess.addresses).filter (pubFilter e) := by
    rw [dataBytes_false_of_all e _ h_all_false, hacc_all]
  have hreads_spec : ∀ p, p ∈ dataBytes e false (evs0 ++ evs_loop) → spec.readable m a p := by
    intro p hp
    rw [hrd] at hp
    have hsub : p ∈ (expectedAccesses m a).flatMap DataAccess.addresses := (List.mem_filter.mp hp).1
    unfold expectedAccesses at hsub
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsub
    simp only [List.mem_append] at hsub
    have hin_bo : ∀ q ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
        spec.readable m a q := fun q hq => by
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      refine Or.inl ?_
      have hlt : a.store + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
        unfold Fits at hbo_fit; unfold STORE_BLOCKS_OFFSET at hbo_fit ⊢; omega
      have hfit_j : STORE_BLOCKS_OFFSET + j < STORE_FIXED := by
        unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega
      have hin := within_of_add hfit_store hfit_j
      rw [addr_add_nat a.store _ (by unfold Fits at hfit_store; omega), ← Nat.add_assoc] at hin
      rw [addr_add_nat (a.store + STORE_BLOCKS_OFFSET) j hlt]
      exact hin
    have hin_bc : ∀ q ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩,
        spec.readable m a q := fun q hq => by
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      refine Or.inl ?_
      have hlt : a.store + STORE_BLOCKS_COUNT + j < 2 ^ 64 := by
        unfold Fits at hbc_fit; unfold STORE_BLOCKS_COUNT at hbc_fit ⊢; omega
      have hfit_j : STORE_BLOCKS_COUNT + j < STORE_FIXED := by
        unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; omega
      have hin := within_of_add hfit_store hfit_j
      rw [addr_add_nat a.store _ (by unfold Fits at hfit_store; omega), ← Nat.add_assoc] at hin
      rw [addr_add_nat (a.store + STORE_BLOCKS_COUNT) j hlt]
      exact hin
    have hin_node_pi : ∀ idx, idx < blocksCount m a →
        ∀ q ∈ DataAccess.addresses ⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX), 8⟩,
        spec.readable m a q := fun idx hidx q hq => by
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      refine Or.inr ?_
      have hsz : BLOCK_NODE_PROPOSER_INDEX + 8 ≤ blockNodeSize a.preset := by
        unfold BLOCK_NODE_PROPOSER_INDEX; cases a.preset <;> decide
      have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_PROPOSER_INDEX + j) <
          blocksCount m a * blockNodeSize a.preset := by
        have h1 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : idx * blockNodeSize a.preset + blockNodeSize a.preset =
            (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        omega
      have hlt_q : blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX + j < 2 ^ 64 :=
        calc blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX + j
            = blocksBase m a + (idx * blockNodeSize a.preset + (BLOCK_NODE_PROPOSER_INDEX + j)) := by
              unfold blockNodeAddr; omega
          _ < blocksBase m a + blocksCount m a * blockNodeSize a.preset := Nat.add_lt_add_left hlt_blk _
          _ ≤ 2 ^ 64 := hfit_base
      have hin := within_of_add hfit_base hlt_blk
      rw [addr_add_nat (blocksBase m a) _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_blk _) hfit_base)] at hin
      rw [addr_add_nat (blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX) j hlt_q]
      rwa [show blocksBase m a + (idx * blockNodeSize a.preset + (BLOCK_NODE_PROPOSER_INDEX + j)) =
          blockNodeAddr a.preset m a idx + BLOCK_NODE_PROPOSER_INDEX + j by
        unfold blockNodeAddr; omega] at hin
    have hin_node_sl : ∀ idx, idx < blocksCount m a →
        ∀ q ∈ DataAccess.addresses ⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT), 8⟩,
        spec.readable m a q := fun idx hidx q hq => by
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      refine Or.inr ?_
      have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
        unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
      have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j) <
          blocksCount m a * blockNodeSize a.preset := by
        have h1 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : idx * blockNodeSize a.preset + blockNodeSize a.preset =
            (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        omega
      have hlt_q : blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT + j < 2 ^ 64 :=
        calc blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT + j
            = blocksBase m a + (idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)) := by
              unfold blockNodeAddr; omega
          _ < blocksBase m a + blocksCount m a * blockNodeSize a.preset := Nat.add_lt_add_left hlt_blk _
          _ ≤ 2 ^ 64 := hfit_base
      have hin := within_of_add hfit_base hlt_blk
      rw [addr_add_nat (blocksBase m a) _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_blk _) hfit_base)] at hin
      rw [addr_add_nat (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) j hlt_q]
      rwa [show blocksBase m a + (idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)) =
          blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT + j by
        unfold blockNodeAddr; omega] at hin
    have hin_loop : ∀ rem idx, idx + rem ≤ blocksCount m a →
        ∀ q ∈ (loopAccesses m a idx rem).flatMap DataAccess.addresses, spec.readable m a q := by
      intro rem
      induction rem with
      | zero => intro idx _ q hq; cases hq
      | succ k ih =>
        intro idx hsum q hq
        rw [loopAccesses, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] at hq
        simp only [List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · exact hin_node_pi idx (by omega) q hq
        · exact hin_node_sl idx (by omega) q hq
        · exact ih (idx + 1) (by omega) q hq
    rcases hsub with (hq | hq | hq | hq | hq) | hq
    · exact hin_bo p hq
    · exact hin_node_pi a.node hnode_lt_cnt p hq
    · exact hin_node_sl a.node hnode_lt_cnt p hq
    · exact hin_bo p hq
    · exact hin_bc p hq
    · exact hin_loop (blocksCount m a) 0 (Nat.le_of_eq (Nat.zero_add _)) p hq
  refine ⟨f, evs0 ++ evs_loop, hw, hacc_all, hlen_all, hlow_all, ?_, hret_f⟩
  refine
    { result := ⟨fun p => by dsimp only [project]; rw [hf_mem]; exact hmem_read p,
        by
          dsimp only [project]
          rw [hx0_loop, Nat.zero_add]
          unfold expectedBool
          by_cases h : 1 < countMatchingNodes m a (nodeProposerIndex a.preset m a a.node)
              (nodeSlot a.preset m a a.node) 0 (blocksCount m a) <;> simp [h]⟩
      writes := fun _ hp => by dsimp only [project] at hp; rw [hwrites_nil] at hp; cases hp
      reads := fun p hp => Or.inl (hreads_spec p (by dsimp only [project] at hp; exact hp))
      unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem]; exact hmem_read p
      rollback := fun _ p hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by dsimp only [project] at hc; rw [hcalls_nil] at hc; cases hc
      stack := by dsimp only [project]; rw [hstack_zero]; exact Nat.le_refl _
      steps := by dsimp only [project]; rw [hlen_all]; exact expectedSteps_le m a
      effects := rfl }

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm⟩, hvar⟩
  obtain ⟨f, evs, hwalk, _, _, _, hguar, hret⟩ := eval_fn e m a hent hvar hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

/-! ### Public Trace (`publicTrace`) -/

private theorem readLE_congr (m₁ m₂ : Lantern.Reference.Memory) (b : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
      readLE m₁ b w = readLE m₂ b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 := h 0 (by omega)
    have hrest : readLE m₁ (b + 1) w = readLE m₂ (b + 1) w :=
      readLE_congr m₁ m₂ (b + 1) w fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Nat.add_comm j 1, ← Nat.add_assoc] at this
    simp only [readLE, byteAt, Nat.add_zero] at *
    rw [h0, hrest]

private theorem u64At_congr {m₁ m₂ : Lantern.Reference.Memory} {b₁ b₂ : Nat}
    (hb : b₁ = b₂) (h : ∀ j < 8, m₁ (addr (b₁ + j)) = m₂ (addr (b₂ + j))) :
    u64At m₁ b₁ = u64At m₂ b₂ := by
  subst hb
  exact readLE_congr m₁ m₂ b₁ 8 h

private theorem readable_congr_params {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    blocksPartOffset m₁ a = blocksPartOffset m₂ a ∧
    blocksCount m₁ a = blocksCount m₂ a := by
  have hfit : Fits a.store STORE_FIXED := hent1.2.1
  constructor
  · apply u64At_congr rfl; intro j hj
    apply hagree; refine Or.inl ?_
    have hlt : STORE_BLOCKS_OFFSET + j < STORE_FIXED := by
      unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega
    have hin := within_of_add hfit hlt
    rwa [addr_add_nat a.store _ (by unfold Fits at hfit; omega), ← Nat.add_assoc] at hin
  · apply u64At_congr rfl; intro j hj
    apply hagree; refine Or.inl ?_
    have hlt : STORE_BLOCKS_COUNT + j < STORE_FIXED := by
      unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; omega
    have hin := within_of_add hfit hlt
    rwa [addr_add_nat a.store _ (by unfold Fits at hfit; omega), ← Nat.add_assoc] at hin

private theorem nodeFields_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a) (idx : Nat) :
    blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx := by
  simp [blockNodeAddr, blocksBase, hbo]

private theorem loop_congr (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a) :
    ∀ rem idx, loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem
  | 0, _ => rfl
  | k + 1, idx => by
    have haddr := nodeFields_congr hbo idx
    have ih := loop_congr m₁ m₂ a hbo k (idx + 1)
    unfold loopAccesses
    rw [haddr, ih]

private theorem expectedAccesses_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    expectedAccesses m₁ a = expectedAccesses m₂ a := by
  obtain ⟨hbo, hbc⟩ := readable_congr_params hent1 hagree
  have haddr_node := nodeFields_congr hbo a.node
  unfold expectedAccesses
  rw [haddr_node, ← hbc, loop_congr m₁ m₂ a hbo (blocksCount m₁ a) 0]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_, hadm1⟩, hvar1⟩ ⟨⟨_, hadm2⟩, hvar2⟩
    hsame hpub hex1 hex2
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htb_eq, _, hsb_eq, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : pubFilter e₁ = pubFilter e₂ := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq, hsb_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htb_eq])
    rw [pubFilter, pubFilter, hstk, himg]
  rcases hex1 with ⟨evs₁, hdw₁, hr₁⟩
  rcases hex2 with ⟨evs₂, hdw₂, hr₂⟩
  obtain ⟨f1', evs1', hdw1', hacc1, hlen1, hlow1, _, _⟩ := eval_fn e₁ m₁ a hent1 hvar1 hadm1
  obtain ⟨f2', evs2', hdw2', hacc2, hlen2, hlow2, _, _⟩ := eval_fn e₂ m₂ a hent2 hvar2 hadm2
  have hcu1 := DWalk.unique hdw₁ hdw1'
  have hcu2 := DWalk.unique hdw₂ hdw2'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hpub p hp id
  have hacc_eq := expectedAccesses_congr hent1 hagree
  have hbc := (readable_congr_params hent1 hagree).2
  have hall1 : ∀ acc ∈ evs₁.flatMap Event.accesses, acc.write = false := by
    intro acc ha; rw [hcu1.2, hacc1] at ha; exact expectedAccesses_writes_false m₁ a ha
  have hall2 : ∀ acc ∈ evs₂.flatMap Event.accesses, acc.write = false := by
    intro acc ha; rw [hcu2.2, hacc2] at ha; exact expectedAccesses_writes_false m₂ a ha
  have hc1 : calls e₁ evs₁ = [] := by
    rw [hcu1.2]; exact calls_eq_nil_of_all e₁ evs1' (fun ev hev => (hlow1 ev hev).2)
  have hc2 : calls e₂ evs₂ = [] := by
    rw [hcu2.2]; exact calls_eq_nil_of_all e₂ evs2' (fun ev hev => (hlow2 ev hev).2)
  rw [hr₁, hr₂]
  dsimp only [project]
  refine ⟨?_, ?_, hc1.trans hc2.symm, rfl, ?_⟩
  · rw [dataBytes_false_of_all e₁ evs₁ hall1, dataBytes_false_of_all e₂ evs₂ hall2,
      hcu1.2, hcu2.2, hacc1, hacc2, hfilt_eq, hacc_eq]
  · rw [dataBytes_true_nil_of_all e₁ evs₁ hall1, dataBytes_true_nil_of_all e₂ evs₂ hall2]
  · rw [hcu1.2, hcu2.2, hlen1, hlen2]
    unfold expectedSteps loopSteps
    rw [hbc]

/-! ### Non-Vacuity (`nonVacuity`) -/

private def nvBase : BitVec 64 := 0x10000#64
private def nvStore : Nat := 0x30000
private def nvArgs : Args := ⟨.mainnet, nvStore, 0⟩
private def nvProg : Arm64.Program := Arm64.Program.ofWords nvBase words0.toList
private def nvCodeMem : Arm64.Memory := mkCodeMem nvBase nvProg

private def nvMem0 : Arm64.Memory :=
  { cells := fun p =>
      if nvBase.toNat ≤ p.toNat ∧ p.toNat < nvBase.toNat + nvProg.code.length then
        nvCodeMem.cells p
      else if nvStore ≤ p.toNat ∧ p.toNat < nvStore + STORE_FIXED + blockNodeSize .mainnet then
        some (some Perm.ro, 0#8)
      else none }

private def nvMem1 : Arm64.Memory :=
  nvMem0.write64 (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)

private def nvMem2 : Arm64.Memory :=
  nvMem1.write64 (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64

private def nvMem3 : Arm64.Memory :=
  nvMem2.write64 (addr (nvStore + STORE_FIXED + BLOCK_NODE_ROOT)) 1#64

private def nvMem4 : Arm64.Memory :=
  nvMem3.write64 (addr (nvStore + STORE_FIXED + BLOCK_NODE_SLOT)) 7#64

private def nvMem : Arm64.Memory :=
  nvMem4.write64 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX)) 42#64



private theorem nvLoad : nvProg.CodeLoaded nvMem := by
  have hcm := mkCodeMem_codeLoaded nvBase words0 (by decide) (by decide)
  have hlen : nvProg.code.length = 4 * words0.size := by decide
  have hcode0 : nvProg.CodeLoaded nvMem0 := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hsz : words0.size = 22 := by decide
    have hi88 : i < 88 := by omega
    have hsub : (nvProg.base + BitVec.ofNat 64 i).toNat = nvBase.toNat + i := by
      change (0x10000#64 + BitVec.ofNat 64 i).toNat = 0x10000 + i
      have hb0 : (0x10000#64 : BitVec 64).toNat = 0x10000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x10000 + i < 2 ^ 64)]
    have hcond : nvBase.toNat ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < nvBase.toNat + nvProg.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi88 _⟩
    have hcell : nvMem0.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvMem0]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change nvMem0.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; dsimp only [nvCodeMem, nvProg]; exact hr
    · change nvMem0.perm _ = _; simp only [Arm64.Memory.perm, hcell]; dsimp only [nvCodeMem, nvProg]; exact hp
    · change nvMem0.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; dsimp only [nvCodeMem, nvProg]; exact hl
  have hwrite : ∀ (b : Nat) (v : BitVec 64) (mem : Arm64.Memory),
      nvStore ≤ b → Fits b 8 → nvProg.CodeLoaded mem →
      nvProg.CodeLoaded (mem.write64 (addr b) v) := by
    intro b v mem hb hfit hld
    rw [Arm64.Program.CodeLoaded] at hld ⊢
    rcases hld with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hsz : words0.size = 22 := by decide
    have hi88 : i < 88 := by rw [hlen, hsz] at hi; exact hi
    have hi_lt : i < 2 ^ 64 := by omega
    have hnot : ¬Within b 8 (nvProg.base + BitVec.ofNat 64 i) := by
      intro hw
      unfold Within at hw
      have hbase_eq : nvProg.base = 0x10000#64 := rfl
      rw [hbase_eq] at hw
      have hsub : (0x10000#64 + BitVec.ofNat 64 i).toNat = 0x10000 + i := by
        have hb0 : (0x10000#64 : BitVec 64).toNat = 0x10000 := rfl
        rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hi_lt,
          Nat.mod_eq_of_lt (by omega : 0x10000 + i < 2 ^ 64)]
      rw [hsub] at hw; unfold nvStore at hb; omega
    refine ⟨?_, ?_, ?_⟩
    · exact (read8_write64_outside mem b hfit v _ hnot).trans hr
    · rw [perm_write64]; exact hp
    · rw [isLazyFree_write64_false]; exact hl
  have h1 := hwrite (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED) nvMem0
    (by unfold STORE_BLOCKS_OFFSET; decide) (by unfold Fits STORE_BLOCKS_OFFSET; decide) hcode0
  have h2 := hwrite (nvStore + STORE_BLOCKS_COUNT) 1#64 nvMem1
    (by unfold STORE_BLOCKS_COUNT; decide) (by unfold Fits STORE_BLOCKS_COUNT; decide) h1
  have h3 := hwrite (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 1#64 nvMem2
    (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT; decide)
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT; decide) h2
  have h4 := hwrite (nvStore + STORE_FIXED + BLOCK_NODE_SLOT) 7#64 nvMem3
    (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT; decide)
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT; decide) h3
  exact hwrite (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX) 42#64 nvMem4
    (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX; decide)
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX; decide) h4

private theorem nvBo : blocksPartOffset (fun p => nvMem.read8 p) nvArgs = STORE_FIXED := by
  unfold blocksPartOffset nvArgs
  have hcongr : ∀ j < 8, nvMem.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have hadd_lt : nvStore + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
      unfold nvStore STORE_BLOCKS_OFFSET; omega
    have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_SLOT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_BLOCKS_COUNT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have heq5 : nvMem.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem4.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem4 (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX; decide) 42#64 _ h5
    have heq4 : nvMem4.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem3.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_SLOT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT; decide) 7#64 _ h4
    have heq3 : nvMem3.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem2.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem2 (nvStore + STORE_FIXED + BLOCK_NODE_ROOT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT; decide) 1#64 _ h3
    have heq2 : nvMem2.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem1.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem1 (nvStore + STORE_BLOCKS_COUNT)
        (by unfold Fits STORE_BLOCKS_COUNT; decide) 1#64 _ h2
    exact heq5.trans (heq4.trans (heq3.trans heq2))
  rw [u64At_congr rfl hcongr]
  change u64At (fun p => (nvMem0.write64 (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)).read8 p)
    (nvStore + STORE_BLOCKS_OFFSET) = STORE_FIXED
  rw [readLE_write64 nvMem0 (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold Fits STORE_BLOCKS_OFFSET; decide)]
  unfold STORE_FIXED CONFIG_SIZE; decide

private theorem nvBc : blocksCount (fun p => nvMem.read8 p) nvArgs = 1 := by
  unfold blocksCount nvArgs
  have hcongr : ∀ j < 8, nvMem.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
      nvMem2.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
    intro j hj
    have hadd_lt : nvStore + STORE_BLOCKS_COUNT + j < 2 ^ 64 := by
      unfold nvStore STORE_BLOCKS_COUNT; omega
    have h5 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_COUNT at hadd_lt; exact hadd_lt)]; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_SLOT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_COUNT at hadd_lt; exact hadd_lt)]; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_ROOT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_COUNT at hadd_lt; exact hadd_lt)]; omega
    have heq5 : nvMem.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem4.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      read8_write64_outside nvMem4 (nvStore + STORE_FIXED + BLOCK_NODE_PROPOSER_INDEX)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PROPOSER_INDEX; decide) 42#64 _ h5
    have heq4 : nvMem4.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem3.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_SLOT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_SLOT; decide) 7#64 _ h4
    have heq3 : nvMem3.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem2.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      read8_write64_outside nvMem2 (nvStore + STORE_FIXED + BLOCK_NODE_ROOT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_ROOT; decide) 1#64 _ h3
    exact heq5.trans (heq4.trans heq3)
  rw [u64At_congr rfl hcongr]
  change u64At (fun p => (nvMem1.write64 (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64).read8 p)
    (nvStore + STORE_BLOCKS_COUNT) = 1
  rw [readLE_write64 nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Fits STORE_BLOCKS_COUNT; decide)]
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let regs0 := (({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr nvArgs.store)).write 1#5 (addr nvArgs.node)
  let regs1 := regs0.write 30#5 0x4000#64
  let s : Arm64.State :=
    { regs := regs1
      pc := nvBase
      sp := 0x20000#64
      pstate := {}
      mem := nvMem
      status := .Running }
  let e : Env :=
    { state := s
      prog := nvProg
      base := nvBase
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hv : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩
  have hlen : nvProg.code.length = 4 * words0.size := by decide
  refine ⟨e, fun p => nvMem.read8 p, nvArgs, ?_, ⟨⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; unfold STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; exact Nat.le_refl _,
      by unfold blocksBase; rw [nvBo, nvBc]; unfold Fits blockNodeSize STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBc]; decide,
      fun i j hi hj hne => by rw [nvBc] at hi hj; omega⟩
  · refine
      { loaded := nvLoad
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, s, regs1, regs0, argReg, argsList, IsProposerEquivocation.argsList,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          dsimp only [argsList, IsProposerEquivocation.argsList] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by simp [stack, e, s] at hp; omega
        dataApart := fun _ hw => False.elim hw
        stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
        readPerm := fun p hp => by
          have hp_range : nvStore ≤ p.toNat ∧ p.toNat < nvStore + STORE_FIXED + blockNodeSize .mainnet := by
            rcases hp with h1 | h2
            · change Within nvStore STORE_FIXED p at h1
              unfold Within at h1
              unfold nvStore STORE_FIXED CONFIG_SIZE at h1 ⊢
              dsimp only [blockNodeSize]; omega
            · change Within (blocksBase (fun p => nvMem.read8 p) nvArgs)
                (blocksCount (fun p => nvMem.read8 p) nvArgs * blockNodeSize .mainnet) p at h2
              unfold blocksBase at h2; rw [nvBo, nvBc] at h2
              unfold Within at h2
              unfold nvArgs at h2
              unfold nvStore STORE_FIXED CONFIG_SIZE at h2 ⊢
              dsimp only [blockNodeSize] at h2 ⊢; omega
          have hnot_code : ¬(nvBase.toNat ≤ p.toNat ∧ p.toNat < nvBase.toNat + nvProg.code.length) := by
            rw [hlen]; change ¬(0x10000 ≤ p.toNat ∧ p.toNat < 0x10000 + 4 * words0.size)
            have hsz : words0.size = 22 := by decide
            rw [hsz]
            unfold nvStore STORE_FIXED CONFIG_SIZE at hp_range
            dsimp only [blockNodeSize] at hp_range; omega
          have hcell0 : nvMem0.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [nvMem0]
            simp only [hnot_code, ↓reduceIte, hp_range, and_self]
          have hperm : nvMem.perm p = some Perm.ro := by
            unfold nvMem nvMem4 nvMem3 nvMem2 nvMem1
            rw [perm_write64, perm_write64, perm_write64, perm_write64, perm_write64]
            dsimp only [Arm64.Memory.perm]; rw [hcell0]; rfl
          have hnlf : nvMem.isLazyFree p = false := by
            unfold nvMem nvMem4 nvMem3 nvMem2 nvMem1
            apply isLazyFree_write64_false
            apply isLazyFree_write64_false
            apply isLazyFree_write64_false
            apply isLazyFree_write64_false
            apply isLazyFree_write64_false
            dsimp only [Arm64.Memory.isLazyFree]; rw [hcell0]; rfl
          dsimp only [e, s]
          unfold Arm64.Memory.canRead Arm64.Memory.allPerm Arm64.Memory.allNoLazyFree
          rw [hperm, hnlf]
          rfl
        writePerm := fun _ hw => False.elim hw }

end Lantern.ARM64.lantern_is_proposer_equivocation
