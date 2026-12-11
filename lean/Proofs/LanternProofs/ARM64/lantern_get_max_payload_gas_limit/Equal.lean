import LanternReference.GetMaxPayloadGasLimit
import LanternModels.ARM64.lantern_get_max_payload_gas_limitImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_get_max_payload_gas_limit` on ARM64 (`Armv8.0-A`, AAPCS64)
across `gloas` and both presets (`mainnet`, `minimal`), covering all 7 guarantee groups of
`ARCHITECTURE.md` §8 plus `return_limit` for the second return register (`x1`).
-/
namespace Lantern.ARM64.lantern_get_max_payload_gas_limit

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_max_payload_gas_limit
open Lantern.Reference
open Lantern.Reference.GetMaxPayloadGasLimit
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetMaxPayloadGasLimit.spec
abbrev argsList := Lantern.Reference.GetMaxPayloadGasLimit.argsList

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 * a.node + 26

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, none⟩

/-! ### Instructions & Variant Dispatch -/

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x108#64)
private def i1  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 16#5) (.gpr 0#5) (.gpr 16#5) .LSL 0
private def i2 (p : Preset) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 17#5) (BitVec.ofNat 16 (blockNodeSize p)) 0
private def i3  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 1#5) (.gpr 17#5) (.gpr 16#5)
private def i4  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 2#5) 0x118#64)
private def i5  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 2#5) 0x50#64)
private def i6  : Arm64.Instr := .addSubImm .W64 .ADDS .xzr (.gpr 4#5) 1#12 false
private def i7  : Arm64.Instr := .bCond .EQ 0x40#64
private def i8  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 2#5) 0x100#64)
private def i9  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x108#64)
private def i10 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 16#5) (.gpr 0#5) (.gpr 16#5) .LSL 0
private def i11 (p : Preset) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 17#5) (BitVec.ofNat 16 (blockNodeSize p)) 0
private def i12 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 4#5) (.gpr 17#5) (.gpr 16#5)
private def i13 : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 5#5) 1#12 false
private def i14 : Arm64.Instr := .bCond .NE 0xffffffffffffffdc#64
private def i15 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 2#5) 0x110#64)
private def i16 : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x28#64
private def i17 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 2#5) 0x118#64)
private def i18 : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 4#5) (.gpr 3#5) 10 63
private def i19 : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 4#5) (.gpr 4#5) 1#12 false
private def i20 : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 4#5) (.gpr 4#5) .xzr .CS
private def i21 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0
private def i22 : Arm64.Instr := .bCond .CS 0x18#64
private def i23 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 3#5) .LSL 0
private def i24 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i25 : Arm64.Instr := .ret (.gpr 30#5)
private def i26 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0x2b#16 0
private def i27 : Arm64.Instr := .ret (.gpr 30#5)
private def i28 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i29 : Arm64.Instr := .ret (.gpr 30#5)

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def variantWords : Variant → Array (BitVec 32)
  | ⟨_, .mainnet, _, _⟩ => words0
  | ⟨_, .minimal, _, _⟩ => words1

private theorem presetWords_size (p : Preset) : (presetWords p).size = 30 := by
  cases p <;> decide

private theorem variantWords_eq {v : Variant} (hv : v ∈ variants) (hp : v.preset = p) :
    variantWords v = presetWords p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> cases hp <;> rfl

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
private theorem dec11_w0 : Arm64.decode words0[11] = some (i11 .mainnet) := by decide
private theorem dec12_w0 : Arm64.decode words0[12] = some i12 := by decide
private theorem dec13_w0 : Arm64.decode words0[13] = some i13 := by decide
private theorem dec14_w0 : Arm64.decode words0[14] = some i14 := by decide
private theorem dec15_w0 : Arm64.decode words0[15] = some i15 := by decide
private theorem dec16_w0 : Arm64.decode words0[16] = some i16 := by decide
private theorem dec17_w0 : Arm64.decode words0[17] = some i17 := by decide
private theorem dec18_w0 : Arm64.decode words0[18] = some i18 := by decide
private theorem dec19_w0 : Arm64.decode words0[19] = some i19 := by decide
private theorem dec20_w0 : Arm64.decode words0[20] = some i20 := by decide
private theorem dec21_w0 : Arm64.decode words0[21] = some i21 := by decide
private theorem dec22_w0 : Arm64.decode words0[22] = some i22 := by decide
private theorem dec23_w0 : Arm64.decode words0[23] = some i23 := by decide
private theorem dec24_w0 : Arm64.decode words0[24] = some i24 := by decide
private theorem dec25_w0 : Arm64.decode words0[25] = some i25 := by decide
private theorem dec26_w0 : Arm64.decode words0[26] = some i26 := by decide
private theorem dec27_w0 : Arm64.decode words0[27] = some i27 := by decide
private theorem dec28_w0 : Arm64.decode words0[28] = some i28 := by decide
private theorem dec29_w0 : Arm64.decode words0[29] = some i29 := by decide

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
private theorem dec11_w1 : Arm64.decode words1[11] = some (i11 .minimal) := by decide
private theorem dec12_w1 : Arm64.decode words1[12] = some i12 := by decide
private theorem dec13_w1 : Arm64.decode words1[13] = some i13 := by decide
private theorem dec14_w1 : Arm64.decode words1[14] = some i14 := by decide
private theorem dec15_w1 : Arm64.decode words1[15] = some i15 := by decide
private theorem dec16_w1 : Arm64.decode words1[16] = some i16 := by decide
private theorem dec17_w1 : Arm64.decode words1[17] = some i17 := by decide
private theorem dec18_w1 : Arm64.decode words1[18] = some i18 := by decide
private theorem dec19_w1 : Arm64.decode words1[19] = some i19 := by decide
private theorem dec20_w1 : Arm64.decode words1[20] = some i20 := by decide
private theorem dec21_w1 : Arm64.decode words1[21] = some i21 := by decide
private theorem dec22_w1 : Arm64.decode words1[22] = some i22 := by decide
private theorem dec23_w1 : Arm64.decode words1[23] = some i23 := by decide
private theorem dec24_w1 : Arm64.decode words1[24] = some i24 := by decide
private theorem dec25_w1 : Arm64.decode words1[25] = some i25 := by decide
private theorem dec26_w1 : Arm64.decode words1[26] = some i26 := by decide
private theorem dec27_w1 : Arm64.decode words1[27] = some i27 := by decide
private theorem dec28_w1 : Arm64.decode words1[28] = some i28 := by decide
private theorem dec29_w1 : Arm64.decode words1[29] = some i29 := by decide

private def instrAt (p : Preset) : Fin 30 → Arm64.Instr
  | ⟨0, _⟩ => i0 | ⟨1, _⟩ => i1 | ⟨2, _⟩ => i2 p | ⟨3, _⟩ => i3 | ⟨4, _⟩ => i4
  | ⟨5, _⟩ => i5 | ⟨6, _⟩ => i6 | ⟨7, _⟩ => i7 | ⟨8, _⟩ => i8 | ⟨9, _⟩ => i9
  | ⟨10, _⟩ => i10 | ⟨11, _⟩ => i11 p | ⟨12, _⟩ => i12 | ⟨13, _⟩ => i13
  | ⟨14, _⟩ => i14 | ⟨15, _⟩ => i15 | ⟨16, _⟩ => i16 | ⟨17, _⟩ => i17
  | ⟨18, _⟩ => i18 | ⟨19, _⟩ => i19 | ⟨20, _⟩ => i20 | ⟨21, _⟩ => i21
  | ⟨22, _⟩ => i22 | ⟨23, _⟩ => i23 | ⟨24, _⟩ => i24 | ⟨25, _⟩ => i25
  | ⟨26, _⟩ => i26 | ⟨27, _⟩ => i27 | ⟨28, _⟩ => i28 | ⟨29, _⟩ => i29
  | ⟨n + 30, h⟩ => absurd h (by omega)

private theorem decode_presetWord (p : Preset) (k : Fin 30) :
    Arm64.decode ((presetWords p)[k.val]'(by rw [presetWords_size]; exact k.isLt)) = some (instrAt p k) := by
  cases p
  · rcases k with ⟨k, hk⟩
    rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact dec22_w0
    · exact dec23_w0
    · exact dec24_w0
    · exact dec25_w0
    · exact dec26_w0
    · exact dec27_w0
    · exact dec28_w0
    · exact dec29_w0
  · rcases k with ⟨k, hk⟩
    rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact dec22_w1
    · exact dec23_w1
    · exact dec24_w1
    · exact dec25_w1
    · exact dec26_w1
    · exact dec27_w1
    · exact dec28_w1
    · exact dec29_w1

/-! ### Arithmetic, Bitfield, Flag, and Instruction-Step Helpers -/

private theorem advancePC_readReg64 (s : Arm64.State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s) (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1; exact dwalk_flat_step hrun hfetch hret hcall hrest

private inductive DSeg (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Arm64.State → Arm64.State → List Event → Prop
  | nil (s : Arm64.State) : DSeg prog mkEv s s []
  | step {s t u : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
      (hret : isReturn i = false) (hcall : isCall i = false)
      (hs1 : t = prog.evalInst i s)
      (rest : DSeg prog mkEv t u evs) :
      DSeg prog mkEv s u (mkEv i s :: evs)

private theorem DSeg.append {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t u : Arm64.State} {e1 e2 : List Event}
    (a : DSeg prog mkEv s t e1) (b : DSeg prog mkEv t u e2) :
    DSeg prog mkEv s u (e1 ++ e2) := by
  induction a with
  | nil _ => exact b
  | step hr hf hnr hnc hs _ ih => exact .step hr hf hnr hnc hs (ih b)

private theorem DSeg.toDWalk {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t u : Arm64.State} {e1 e2 : List Event}
    (a : DSeg prog mkEv s t e1) (b : DWalk prog mkEv 0 t u e2) :
    DWalk prog mkEv 0 s u (e1 ++ e2) := by
  induction a with
  | nil _ => exact b
  | step hr hf hnr hnc hs _ ih => exact dwalk_flat_step_eq hr hf hnr hnc hs (ih b)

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

private theorem sub_carry64_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y
  have hx := x.isLt; have hy := y.isLt
  apply BitVec.eq_of_toNat_eq
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]

private theorem add_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.z = decide (x + y = 0#64) := by
  unfold AddWithCarry64
  dsimp only
  have hsum : (0#65 + (y.setWidth 65 + x.setWidth 65)).truncate 64 = x + y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    have hx := x.isLt; have hy := y.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 65),
        Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
        Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ 65)]
    have h0 : (0#65 : BitVec 65).toNat = 0 := rfl
    rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ 65),
        BitVec.toNat_add, Nat.add_comm]
  change ((0#65 + (y.setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x + y = 0#64)
  rw [hsum]
  by_cases h : x + y = 0#64 <;> simp [h]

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
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  have heval : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes,
      Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.State.writeReg, Arm64.State.advancePC]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrt]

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
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, addWithCarry64_false_res,
      Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd]

private theorem step_movz (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rd : BitVec 5) (imm : BitVec 16)
    (hins : ins = .moveWide .W64 .MOVZ (.gpr rd) imm 0)
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s =
      (s.writeReg64 (.gpr rd) (imm.zeroExtend 64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execMoveWide
    simp [Arm64.State.writeReg, Arm64.State.advancePC]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd]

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

private theorem step_cmn_1 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 4#5)
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = decide (x + 1#64 = 0#64) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i6 s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr 4#5)) 1#64 false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 4#5)) 1#64 false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i6 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, add_carry64_z _ _, ?_⟩
  intro k
  simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64]

private theorem step_cmp_1_x5 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 5#5)
    let s' := prog.evalInst i13 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = decide (x = 1#64) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i13 s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr 5#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 5#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i13 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Arm64.State.advancePC, Arm64.State.setPState]
    simpa using sub_carry64_z (s.readReg64 (.gpr 5#5)) 1#64
  · intro k
    simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64]

private theorem step_ubfm_lsr10 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i18 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 3#5) >>> 10 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hbit : evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr 4#5)) (s.readReg .W64 (.gpr 3#5)) 10 63 =
      s.readReg64 (.gpr 3#5) >>> 10 := by
    simp only [evalBitfield]
    have h1 : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
    rw [h1]; simp [Arm64.State.readReg]
  have heq : prog.evalInst i18 s =
      (s.writeReg64 (.gpr 4#5) (s.readReg64 (.gpr 3#5) >>> 10)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, i18, execBitfield, hbit, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide)]

private theorem step_subs_1_x4 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 4#5)
    let s' := prog.evalInst i19 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = x - 1#64 ∧
    s'.pstate.c = decide (1 ≤ x.toNat) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i19 s =
      ((s.writeReg64 (.gpr 4#5) (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i19 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun k hk => ?_⟩
  · rw [advancePC_readReg64]
    change (s.writeReg64 (.gpr 4#5) (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).1).readReg64 (.gpr 4#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
    simpa using sub_carry64_res (s.readReg64 (.gpr 4#5)) 1#64
  · simp only [Arm64.State.advancePC, Arm64.State.setPState]
    simpa using sub_carry64_c (s.readReg64 (.gpr 4#5)) 1#64
  · rw [advancePC_readReg64]
    change ((s.writeReg64 (.gpr 4#5) _).setPState _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    simp only [Arm64.State.setPState]
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_csel_hs_xzr_x4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i20 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = (if s.pstate.c then s.readReg64 (.gpr 4#5) else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i20 s =
      (s.writeReg64 (.gpr 4#5) (if s.pstate.c then s.readReg64 (.gpr 4#5) else 0#64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i20 Arm64.execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg, Arm64.State.readReg]
    by_cases hc : s.pstate.c = true <;> simp [hc, Arm64.State.readReg64]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide)]

private theorem step_adds_x3_x4 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 3#5)
    let y := s.readReg64 (.gpr 4#5)
    let s' := prog.evalInst i21 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = x + y ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i21 s =
      ((s.writeReg64 (.gpr 3#5) (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 4#5)) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 4#5)) false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i21 Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun k hk => ?_⟩
  · rw [advancePC_readReg64]
    change (s.writeReg64 (.gpr 3#5) (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 4#5)) false).1).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
    exact addWithCarry64_false_res _ _
  · simp only [Arm64.State.advancePC, Arm64.State.setPState]
    exact addWithCarry64_false_c _ _
  · rw [advancePC_readReg64]
    change ((s.writeReg64 (.gpr 3#5) _).setPState _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    simp only [Arm64.State.setPState]
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_mov_orr_x1_x3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i23 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 3#5) ∧
    (∀ k : BitVec 5, k ≠ 1#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i23 s =
      (s.writeReg64 (.gpr 1#5) (s.readReg64 (.gpr 3#5))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i23 Arm64.execLogicalShift Arm64.evalLogical
    simp [Arm64.shiftVal, Arm64.shift64, Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.readReg64]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide)]

private theorem step_bcond_eq (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .EQ off) s
    s'.pc = (if s.pstate.z then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.pstate.z = true
  · have heq : prog.evalInst (.bCond .EQ off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hz]
    rw [heq]; simp only [hz, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hzf : s.pstate.z = false := Bool.eq_false_iff.mpr hz
    have heq : prog.evalInst (.bCond .EQ off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hzf]
    rw [heq]; simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bcond_ne (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .NE off) s
    s'.pc = (if !s.pstate.z then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.pstate.z = true
  · have heq : prog.evalInst (.bCond .NE off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hz]
    rw [heq]; simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hzf : s.pstate.z = false := Bool.eq_false_iff.mpr hz
    have heq : prog.evalInst (.bCond .NE off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hzf]
    rw [heq]; simp only [hzf, Bool.not_false, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bcond_cs (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst (.bCond .CS off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have heq : prog.evalInst (.bCond .CS off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hcf]
    rw [heq]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State) (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) = 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s =
      if (s.readReg64 (.gpr rt) == 0#64) = true then s.setPC (s.pc + off) else s.advancePC := by
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg]
  rw [heq]
  by_cases hz : s.readReg64 (.gpr rt) = 0#64
  · simp [hz]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hbf : (s.readReg64 (.gpr rt) == 0#64) = false := beq_false_of_ne hz
    simp [hz, hbf]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (hins : ins = .ret (.gpr 30#5)) :
    let s' := prog.evalInst ins s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem read64_eq_u64At_bv (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (k : Nat) :
    mem.read64 (addr k) = BitVec.ofNat 64 (u64At m k) := by
  have hlt : u64At m k < 2 ^ 64 := by
    rw [← read64_toNat_eq_u64At mem m hm k]
    exact (mem.read64 (addr k)).isLt
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm k, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ### Expected Trace Shapes (`expectedAccesses`, `expectedSteps`) & Congruence -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List DataAccess
  | 0, _ => []
  | fuel + 1, cur =>
    let par := nodeParent a.preset m a cur
    [⟨false, addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT), 8⟩] ++
    if par = NODE_NONE then
      []
    else
      [⟨false, addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD), 8⟩,
       ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] ++
      if nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL then
        [⟨false, addr (blockNodeAddr a.preset m a par + BLOCK_NODE_PAYLOAD_VERIFIED), 8⟩] ++
        if nodePayloadVerified a.preset m a par = 0 then []
        else [⟨false, addr (blockNodeAddr a.preset m a par + BLOCK_NODE_GAS_LIMIT), 8⟩]
      else
        loopAccesses m a fuel par

private def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
   ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT), 8⟩] ++
  loopAccesses m a (a.node + 1) a.node

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | 0, _ => 6
  | fuel + 1, cur =>
    let par := nodeParent a.preset m a cur
    if par = NODE_NONE then
      6
    else if nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL then
      if nodePayloadVerified a.preset m a par = 0 then
        14
      else
        match maxGasLimitAfterNat (nodeGasLimit a.preset m a par) with
        | .ok _ => 21
        | .error _ => 20
    else
      10 + loopSteps m a fuel par

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  5 + loopSteps m a (a.node + 1) a.node

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) (hent : spec.entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
      loopSteps m a fuel cur ≤ 10 * cur + 21 := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      unfold loopSteps
      by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp [hpar_none]
      · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp only [hpar_none, hpp, ↓reduceIte]
          by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
          · simp [hv]
          · simp only [hv, ↓reduceIte]
            cases maxGasLimitAfterNat (nodeGasLimit a.preset m a (nodeParent a.preset m a cur)) <;>
              dsimp only <;> omega
        · simp only [hpar_none, hpp, ↓reduceIte]
          have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
          have hpar_cnt := Nat.lt_trans hpar_lt hcur
          have hsub := ih _ hpar_lt hpar_cnt k (by omega)
          omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) (hent : spec.entry m a) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  have h := loopSteps_le m a hent a.node hent.2.2.2.2.2.1 (a.node + 1) (Nat.lt_succ_self _)
  omega

private theorem loopAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args) :
    ∀ fuel cur acc, acc ∈ loopAccesses m a fuel cur → acc.write = false
  | 0, _, _, h => by cases h
  | k + 1, cur, acc, h => by
    unfold loopAccesses at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | hrest
    · rfl
    · by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp [hpar_none] at hrest
      · simp only [hpar_none, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrest
        rcases hrest with (rfl | rfl) | htail
        · rfl
        · rfl
        · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
          · simp only [hpp, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htail
            rcases htail with rfl | hgl
            · rfl
            · by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
              · simp [hv] at hgl
              · simp only [hv, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hgl
                subst hgl; rfl
          · simp only [hpp, ↓reduceIte] at htail
            exact loopAccesses_writes_false m a k (nodeParent a.preset m a cur) acc htail

private theorem expectedAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args)
    {acc : DataAccess} (h : acc ∈ expectedAccesses m a) : acc.write = false := by
  unfold expectedAccesses at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl) | hloop
  · rfl
  · rfl
  · exact loopAccesses_writes_false m a (a.node + 1) a.node acc hloop

private theorem loopAccesses_fuel_ge {m : Lantern.Reference.Memory} {a : Args} (hent : spec.entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
      loopAccesses m a fuel cur = loopAccesses m a (cur + 1) cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      unfold loopAccesses
      by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp [hpar_none]
      · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp [hpar_none, hpp]
        · simp only [hpar_none, hpp, ↓reduceIte]
          have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
          have hpar_cnt := Nat.lt_trans hpar_lt hcur
          let par := nodeParent a.preset m a cur
          have h1 := ih par hpar_lt hpar_cnt k (by omega)
          have h2 := ih par hpar_lt hpar_cnt cur hpar_lt
          rw [h1, h2]

private theorem loopSteps_fuel_ge {m : Lantern.Reference.Memory} {a : Args} (hent : spec.entry m a) :
    ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
      loopSteps m a fuel cur = loopSteps m a (cur + 1) cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      unfold loopSteps
      by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
      · simp [hpar_none]
      · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp [hpar_none, hpp]
        · simp only [hpar_none, hpp, ↓reduceIte]
          have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
          have hpar_cnt := Nat.lt_trans hpar_lt hcur
          let par := nodeParent a.preset m a cur
          have h1 := ih par hpar_lt hpar_cnt k (by omega)
          have h2 := ih par hpar_lt hpar_cnt cur hpar_lt
          rw [h1, h2]

private theorem loopAccesses_congr_gen {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    ∀ cur, cur < blocksCount m₁ a → ∀ fuel, cur < fuel →
      loopAccesses m₂ a fuel cur = loopAccesses m₁ a fuel cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      have hbase := blocksBase_congr hent hagree
      have hpar_eq := nodeParent_congr hent hagree hcur
      have hpp_eq := nodeParentPayload_congr hent hagree hcur
      have hna_cur : blockNodeAddr a.preset m₂ a cur = blockNodeAddr a.preset m₁ a cur := by
        unfold blockNodeAddr; rw [hbase]
      unfold loopAccesses
      rw [hpar_eq, hna_cur]
      by_cases hpar_none : nodeParent a.preset m₁ a cur = NODE_NONE
      · simp [hpar_none]
      · have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
        have hpar_cnt := Nat.lt_trans hpar_lt hcur
        have hpa : blockNodeAddr a.preset m₂ a (nodeParent a.preset m₁ a cur) =
            blockNodeAddr a.preset m₁ a (nodeParent a.preset m₁ a cur) := by
          unfold blockNodeAddr; rw [hbase]
        have hver_eq := nodePayloadVerified_congr hent hagree hpar_cnt
        have hrec := ih _ hpar_lt hpar_cnt k (by omega)
        by_cases hpp : nodeParentPayload a.preset m₁ a cur = PAYLOAD_STATUS_FULL
        · simp only [hpar_none, ↓reduceIte, hpa, hpp_eq, hpp, hver_eq]
        · simp only [hpar_none, ↓reduceIte, hpp_eq, hpp, hrec]

private theorem expectedAccesses_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    expectedAccesses m₂ a = expectedAccesses m₁ a := by
  unfold expectedAccesses
  have hna : blockNodeAddr a.preset m₂ a a.node = blockNodeAddr a.preset m₁ a a.node := by
    unfold blockNodeAddr; rw [blocksBase_congr hent hagree]
  rw [hna, loopAccesses_congr_gen hent hagree a.node hent.2.2.2.2.2.1 (a.node + 1) (Nat.lt_succ_self _)]

private theorem loopSteps_congr_gen {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    ∀ cur, cur < blocksCount m₁ a → ∀ fuel, cur < fuel →
      loopSteps m₂ a fuel cur = loopSteps m₁ a fuel cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur fuel hfuel
    cases fuel with
    | zero => omega
    | succ k =>
      have hpar_eq := nodeParent_congr hent hagree hcur
      have hpp_eq := nodeParentPayload_congr hent hagree hcur
      unfold loopSteps
      rw [hpar_eq]
      by_cases hpar_none : nodeParent a.preset m₁ a cur = NODE_NONE
      · simp [hpar_none]
      · have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
        have hpar_cnt := Nat.lt_trans hpar_lt hcur
        have hver_eq := nodePayloadVerified_congr hent hagree hpar_cnt
        have hgl_eq := nodeGasLimit_congr hent hagree hpar_cnt
        have hrec := ih _ hpar_lt hpar_cnt k (by omega)
        by_cases hpp : nodeParentPayload a.preset m₁ a cur = PAYLOAD_STATUS_FULL
        · simp only [hpar_none, ↓reduceIte, hpp_eq, hpp, hver_eq, hgl_eq]
        · simp only [hpar_none, ↓reduceIte, hpp_eq, hpp, hrec]

private theorem expectedSteps_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    expectedSteps m₂ a = expectedSteps m₁ a := by
  unfold expectedSteps
  rw [loopSteps_congr_gen hent hagree a.node hent.2.2.2.2.2.1 (a.node + 1) (Nat.lt_succ_self _)]

private theorem pubFilter_eq {e₁ e₂ : Env}
    (hsame : SamePublic e₁ e₂) :
    (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
    (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
  rcases hsame with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
    decide_eq_decide.mpr (by simp [stack, hsp, hsb])
  have himg : decide (image e₁ p) = decide (image e₂ p) :=
    decide_eq_decide.mpr (by simp [image, hbase, htb])
  rw [hstk, himg]

private theorem dataBytes_false_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e false evs =
      ((evs.flatMap Event.accesses).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == false) =
      evs.flatMap Event.accesses := by
    rw [List.filter_eq_self]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]

private theorem dataBytes_true_nil_of_all (e : Env) (evs : List Event)
    (hall : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = false) :
    dataBytes e true evs = [] := by
  dsimp only [dataBytes]
  have hf : (evs.flatMap Event.accesses).filter (fun acc => acc.write == true) = [] := by
    rw [List.filter_eq_nil_iff]
    intro acc hacc
    simp [hall acc hacc]
  rw [hf]; rfl

/-! ### Fits & Address Helpers -/

private theorem fits_bo {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_BLOCKS_OFFSET) 8 := by
  unfold Fits STORE_FIXED CONFIG_SIZE at h
  unfold Fits STORE_BLOCKS_OFFSET; omega

private theorem fits_node_field {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    {i off : Nat} (hi : i < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize p) :
    Fits (blockNodeAddr p m a i + off) 8 := by
  unfold Fits at hfit ⊢; unfold blockNodeAddr
  have hmul : i * blockNodeSize p + blockNodeSize p ≤ blocksCount m a * blockNodeSize p := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  omega

private theorem within_bo {a : Args} (h : Fits a.store STORE_FIXED) {p : Lantern.Reference.Address}
    (hp : Within (a.store + STORE_BLOCKS_OFFSET) 8 p) :
    Within a.store STORE_FIXED p := by
  unfold Fits at h; unfold Within at *
  unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE at *; have _ := h; omega

private theorem within_node_field {prs : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits (blocksBase m a) (blocksCount m a * blockNodeSize prs))
    {idx off : Nat} (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize prs)
    {p : Lantern.Reference.Address} (hp : Within (blockNodeAddr prs m a idx + off) 8 p) :
    Within (blocksBase m a) (blocksCount m a * blockNodeSize prs) p := by
  unfold Fits at hfit; unfold Within at *; unfold blockNodeAddr at hp
  have h1 : (idx + 1) * blockNodeSize prs ≤ blocksCount m a * blockNodeSize prs :=
    Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at h1
  have _ := hfit
  omega

private theorem canRead_store_field {m : Lantern.Reference.Memory} {a : Args}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfit_s : Fits a.store STORE_FIXED) {off : Nat} (hoff : off + 8 ≤ STORE_FIXED)
    (hfit : Fits (a.store + off) 8) :
    e.state.mem.canRead (addr (a.store + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hadm.readPerm
  refine Or.inl ?_
  unfold Fits at hfit_s hfit; unfold Within addr
  rw [addr_add_nat (a.store + off) j (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.store + off + j < 2 ^ 64)]
  have _ := hfit_s; omega

private theorem canRead_node_field {m : Lantern.Reference.Memory} {a : Args}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfit_b : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    {idx off : Nat} (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize a.preset)
    (hfit : Fits (blockNodeAddr a.preset m a idx + off) 8) :
    e.state.mem.canRead (addr (blockNodeAddr a.preset m a idx + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hadm.readPerm
  refine Or.inr ?_
  unfold Fits at hfit_b hfit; unfold Within addr blockNodeAddr
  have hmul : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at hmul
  rw [addr_add_nat (blocksBase m a + idx * blockNodeSize a.preset + off) j (by unfold blockNodeAddr at hfit; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold blockNodeAddr at hfit; omega)]
  omega

private theorem nodePtr_eq {p : Preset} {m : Lantern.Reference.Memory} {a : Args}
    (hfit_s : Fits a.store STORE_FIXED)
    (hfit_b : Fits (blocksBase m a) (blocksCount m a * blockNodeSize p))
    (hbo_lt : blocksPartOffset m a < 2 ^ 64)
    {idx : Nat} (hidx : idx < blocksCount m a) :
    addr a.store + BitVec.ofNat 64 (blocksPartOffset m a) +
      BitVec.ofNat 64 idx * BitVec.ofNat 64 (blockNodeSize p) =
    addr (blockNodeAddr p m a idx) := by
  have hmul : (idx + 1) * blockNodeSize p ≤ blocksCount m a * blockNodeSize p :=
    Nat.mul_le_mul_right _ hidx
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hpos : 0 < blockNodeSize p := by cases p <;> decide
  unfold Fits blocksBase at hfit_b
  have hst : a.store < 2 ^ 64 := by unfold Fits STORE_FIXED CONFIG_SIZE at hfit_s; omega
  have hsz_lt : blockNodeSize p < 2 ^ 64 := by cases p <;> decide
  have hmul_lt : idx * blockNodeSize p < 2 ^ 64 := by omega
  have hidx_le_mul : idx ≤ idx * blockNodeSize p := Nat.le_mul_of_pos_right idx hpos
  have hidx_lt : idx < 2 ^ 64 := by omega
  have hsum : a.store + blocksPartOffset m a + idx * blockNodeSize p < 2 ^ 64 := by
    have hle : a.store + blocksPartOffset m a + idx * blockNodeSize p <
        a.store + blocksPartOffset m a + blocksCount m a * blockNodeSize p := by omega
    exact Nat.lt_of_lt_of_le hle hfit_b
  unfold blockNodeAddr blocksBase addr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt hbo_lt,
      Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hsz_lt,
      Nat.mod_eq_of_lt hmul_lt,
      Nat.mod_eq_of_lt (by omega : a.store + blocksPartOffset m a < 2 ^ 64),
      Nat.mod_eq_of_lt hsum]

private theorem mem_calleeSaved_ne_2 {k : Nat} (hcs : 19 ≤ k ∧ k ≤ 29) : BitVec.ofNat 5 k ≠ 2#5 := by
  intro h; have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
private theorem mem_calleeSaved_ne_3 {k : Nat} (hcs : 19 ≤ k ∧ k ≤ 29) : BitVec.ofNat 5 k ≠ 3#5 := by
  intro h; have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
private theorem mem_calleeSaved_ne_4 {k : Nat} (hcs : 19 ≤ k ∧ k ≤ 29) : BitVec.ofNat 5 k ≠ 4#5 := by
  intro h; have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
private theorem mem_calleeSaved_ne_5 {k : Nat} (hcs : 19 ≤ k ∧ k ≤ 29) : BitVec.ofNat 5 k ≠ 5#5 := by
  intro h; have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
private theorem mem_calleeSaved_ne_16 {k : Nat} (hcs : 19 ≤ k ∧ k ≤ 29) : BitVec.ofNat 5 k ≠ 16#5 := by
  intro h; have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
private theorem mem_calleeSaved_ne_17 {k : Nat} (hcs : 19 ≤ k ∧ k ≤ 29) : BitVec.ofNat 5 k ≠ 17#5 := by
  intro h; have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
private theorem mem_calleeSaved_ne_0 {k : Nat} (hcs : 19 ≤ k ∧ k ≤ 29) : BitVec.ofNat 5 k ≠ 0#5 := by
  intro h; have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
private theorem mem_calleeSaved_ne_1 {k : Nat} (hcs : 19 ≤ k ∧ k ≤ 29) : BitVec.ofNat 5 k ≠ 1#5 := by
  intro h; have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega

/-! ### Loop & Full Execution -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv) (hload : e.prog.CodeLoaded e.state.mem)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ cur, cur < blocksCount m a →
    ∀ (s : Arm64.State) (bid : Nat),
      bid < 2 ^ 64 →
      s.status = .Running →
      s.mem = e.state.mem →
      s.pc = e.base + BitVec.ofNat 64 (4 * 5) →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 0#5) = addr a.store →
      s.readReg64 (.gpr 2#5) = addr (blockNodeAddr a.preset m a cur) →
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 bid →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        (f.readReg64 (argReg 0)).toNat = (match walkGasLimit m a bid (cur + 1) cur with
          | .ok _ => Status.OK | .error code => code) ∧
        (∀ limit, walkGasLimit m a bid (cur + 1) cur = .ok limit →
          f.readReg64 (argReg 1) = BitVec.ofNat 64 limit) ∧
        f.mem = e.state.mem ∧
        Returned e f ∧
        evs.flatMap Event.accesses = loopAccesses m a (cur + 1) cur ∧
        evs.length = loopSteps m a (cur + 1) cur ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur s bid hbid_lt hrun hmem hpc hsp hx0 hx2 hx3 hcs_hi hcs_18 hx30
    have hfetch_k : ∀ (st : Arm64.State) (n : Fin 30),
        st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * n.val) →
        e.prog.fetchMem st.mem st.pc = some (instrAt a.preset n) := by
      intro st n hm hp
      rw [hm, hp, hprog]
      have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
        (by rw [← hprog]; exact hload) ⟨n.val, by rw [presetWords_size]; exact n.isLt⟩
      rw [hf, decode_presetWord a.preset n]
    have hfit_s : Fits a.store STORE_FIXED := hent.2.1
    have hfit_b : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) := hent.2.2.2.2.1
    have hbo_lt := blocksPartOffset_lt m a
    have hbo_fit : Fits (a.store + STORE_BLOCKS_OFFSET) 8 := fits_bo hfit_s
    have hcan_bo : e.state.mem.canRead (addr (a.store + STORE_BLOCKS_OFFSET)) 8 = true :=
      canRead_store_field hadm hfit_s (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega) hbo_fit
    have hbo_add_lt : a.store + 0x108 < 2 ^ 64 := by
      unfold Fits STORE_BLOCKS_OFFSET at hbo_fit; omega
    have hadd_bo : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
      simpa [STORE_BLOCKS_OFFSET] using addr_add_nat a.store 0x108 hbo_add_lt
    -- Word 5: ldr x4, [x2, #0x50]
    have hpar_fit : Fits (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT) 8 :=
      fits_node_field hfit_b hcur (by unfold BLOCK_NODE_PARENT; cases a.preset <;> decide)
    have hcan_par : e.state.mem.canRead (addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT)) 8 = true :=
      canRead_node_field hadm hfit_b hcur (by unfold BLOCK_NODE_PARENT; cases a.preset <;> decide) hpar_fit
    have hpar_add_lt : blockNodeAddr a.preset m a cur + 0x50 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_PARENT at hpar_fit; omega
    have hadd_par : addr (blockNodeAddr a.preset m a cur) + 0x50#64 =
        addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT) := by
      simpa [BLOCK_NODE_PARENT] using addr_add_nat (blockNodeAddr a.preset m a cur) 0x50 hpar_add_lt
    have hf5 : e.prog.fetchMem s.mem s.pc = some i5 := hfetch_k s ⟨5, by decide⟩ hmem hpc
    have hea5 : s.readReg64 (.gpr 2#5) + 0x50#64 = addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT) := by
      rw [hx2, hadd_par]
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i5 s := ⟨_, rfl⟩
    have hst5 := step_ldr e.prog i5 s 4#5 2#5 0x50#64
      (addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT)) rfl (by decide) hea5 (hmem ▸ hcan_par)
    rw [← hs1_eq] at hst5
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x4, hs1_regs⟩ := hst5
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs1_pc0, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_x4_val : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (nodeParent a.preset m a cur) := by
      rw [hs1_x4, hmem]
      simpa [nodeParent] using read64_eq_u64At_bv e.state.mem m hadm.memory _
    -- Word 6: cmn x4, #1
    have hf6 : e.prog.fetchMem s1.mem s1.pc = some i6 := hfetch_k s1 ⟨6, by decide⟩ hs1_mem hs1_pc
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i6 s1 := ⟨_, rfl⟩
    have hst6 := step_cmn_1 e.prog s1
    rw [← hs2_eq] at hst6
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_z, hs2_regs⟩ := hst6
    have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hpar_z : s2.pstate.z = decide (nodeParent a.preset m a cur = NODE_NONE) := by
      rw [hs2_z, hs1_x4_val]
      have hlt1 := nodeParent_lt a.preset m a cur
      have hlt2 : NODE_NONE < 2 ^ 64 := by unfold NODE_NONE; decide
      by_cases h : nodeParent a.preset m a cur = NODE_NONE
      · have heq : BitVec.ofNat 64 NODE_NONE + 1#64 = 0#64 := by unfold NODE_NONE; decide
        simp [h, heq]
      · have hne : BitVec.ofNat 64 (nodeParent a.preset m a cur) + 1#64 ≠ 0#64 := by
          intro heq
          have hn := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hlt1] at hn
          change (nodeParent a.preset m a cur + 1) % 2 ^ 64 = 0 at hn
          have hnn : nodeParent a.preset m a cur = 2 ^ 64 - 1 := by omega
          exact h (by unfold NODE_NONE; exact hnn)
        simp [h, hne]
    -- Word 7: b.eq +0x40 (word 23)
    have hf7 : e.prog.fetchMem s2.mem s2.pc = some i7 := hfetch_k s2 ⟨7, by decide⟩ hs2_mem hs2_pc
    by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
    · -- Exit at word 23: mov x1, x3; mov x0, #0; ret
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i7 s2 := ⟨_, rfl⟩
      have hst7 := step_bcond_eq e.prog s2 0x40#64
      dsimp only [i7] at hs3_eq; rw [← hs3_eq] at hst7
      obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_regs⟩ := hst7
      have hzt : s2.pstate.z = true := by simp [hpar_z, hpar_none]
      have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 23) := by
        simp only [hs3_pc0, hzt, ↓reduceIte]; rw [hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 bid := by
        rw [hs3_regs, hs2_regs, hs1_regs _ (by decide), hx3]
      have hf23 : e.prog.fetchMem s3.mem s3.pc = some i23 := hfetch_k s3 ⟨23, by decide⟩ hs3_mem hs3_pc
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i23 s3 := ⟨_, rfl⟩
      have hst23 := step_mov_orr_x1_x3 e.prog s3
      rw [← hs4_eq] at hst23
      obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x1, hs4_regs⟩ := hst23
      have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 24) := by
        rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_x1' : s4.readReg64 (.gpr 1#5) = BitVec.ofNat 64 bid := by rw [hs4_x1, hs3_x3]
      have hf24 : e.prog.fetchMem s4.mem s4.pc = some i24 := hfetch_k s4 ⟨24, by decide⟩ hs4_mem hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i24 s4 := ⟨_, rfl⟩
      have hst24 := step_movz e.prog i24 s4 0#5 0#16 rfl (by decide)
      rw [← hs5_eq] at hst24
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x0, hs5_regs⟩ := hst24
      have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 25) := by
        rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hf25 : e.prog.fetchMem s5.mem s5.pc = some i25 := hfetch_k s5 ⟨25, by decide⟩ hs5_mem hs5_pc
      obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i25 s5 := ⟨_, rfl⟩
      have hst25 := step_ret e.prog i25 s5 rfl
      rw [← hf_eq] at hst25
      obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst25
      have hf_run : f.status = .Running := by rw [hf_run0, hs5_run]
      have hf_mem : f.mem = e.state.mem := by rw [hf_mem0, hs5_mem]
      have hf_sp : f.sp = e.state.sp := by rw [hf_sp0, hs5_sp]
      have hf_ret : Returned e f := by
        refine ⟨?_, hf_sp, ?_, ?_⟩
        · rw [hf_pc, hs5_regs _ (by decide), hs4_regs _ (by decide),
              hs3_regs, hs2_regs, hs1_regs _ (by decide), hx30]; rfl
        · intro k hk1 hk2
          change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
          rw [hf_regs, hs5_regs _ (mem_calleeSaved_ne_0 ⟨hk1, hk2⟩),
              hs4_regs _ (mem_calleeSaved_ne_1 ⟨hk1, hk2⟩),
              hs3_regs, hs2_regs, hs1_regs _ (mem_calleeSaved_ne_4 ⟨hk1, hk2⟩)]
          exact hcs_hi k hk1 hk2
        · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
          rw [hf_regs, hs5_regs _ (by decide), hs4_regs _ (by decide),
              hs3_regs, hs2_regs, hs1_regs _ (by decide)]
          exact hcs_18
      let evs : List Event :=
        [e.mkEvent i5 s, e.mkEvent i6 s1, e.mkEvent i7 s2,
         e.mkEvent i23 s3, e.mkEvent i24 s4, e.mkEvent i25 s5]
      have hw : DWalk e.prog e.mkEvent 0 s f evs :=
        dwalk_flat_step_eq hrun hf5 rfl rfl hs1_eq
          (dwalk_flat_step_eq hs1_run hf6 rfl rfl hs2_eq
            (dwalk_flat_step_eq hs2_run hf7 rfl rfl hs3_eq
              (dwalk_flat_step_eq hs3_run hf23 rfl rfl hs4_eq
                (dwalk_flat_step_eq hs4_run hf24 rfl rfl hs5_eq
                  (by rw [hf_eq]; exact .last hs5_run hf25 rfl (by rw [← hf_eq]; exact hf_run))))))
      refine ⟨f, evs, hw, ?_, ?_, hf_mem, hf_ret, ?_, ?_, ?_⟩
      · change (f.readReg64 (.gpr 0#5)).toNat = _
        rw [hf_regs, hs5_x0]
        simp [walkGasLimit, hpar_none, Status.OK]
      · intro limit hlim
        simp only [walkGasLimit, hpar_none, ↓reduceIte, Except.ok.injEq] at hlim
        subst hlim
        change f.readReg64 (.gpr 1#5) = _
        rw [hf_regs, hs5_regs _ (by decide), hs4_x1']
      · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hmk, mkEv, i5, i6, i7, i23, i24, i25,
          dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hea5]
        simp [loopAccesses, hpar_none]
      · simp [evs, loopSteps, hpar_none]
      · intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hmk]; exact ⟨hsp, rfl⟩
        · rw [hmk]; exact ⟨hs1_sp, rfl⟩
        · rw [hmk]; exact ⟨hs2_sp, rfl⟩
        · rw [hmk]; exact ⟨hs3_sp, rfl⟩
        · rw [hmk]; exact ⟨hs4_sp, rfl⟩
        · rw [hmk]; exact ⟨hs5_sp, rfl⟩
    · -- par ≠ NODE_NONE
      have hpar_lt : nodeParent a.preset m a cur < cur := hent.2.2.2.2.2.2 cur hcur hpar_none
      have hpar_cnt : nodeParent a.preset m a cur < blocksCount m a := Nat.lt_trans hpar_lt hcur
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i7 s2 := ⟨_, rfl⟩
      have hst7 := step_bcond_eq e.prog s2 0x40#64
      dsimp only [i7] at hs3_eq; rw [← hs3_eq] at hst7
      obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_regs⟩ := hst7
      have hzf : s2.pstate.z = false := by simp [hpar_z, hpar_none]
      have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
      have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
      have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs3_pc0, hzf]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by
        rw [hs3_regs, hs2_regs, hs1_regs _ (by decide), hx0]
      have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr (blockNodeAddr a.preset m a cur) := by
        rw [hs3_regs, hs2_regs, hs1_regs _ (by decide), hx2]
      have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 bid := by
        rw [hs3_regs, hs2_regs, hs1_regs _ (by decide), hx3]
      have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (nodeParent a.preset m a cur) := by
        rw [hs3_regs, hs2_regs, hs1_x4_val]
      -- Word 8: ldr x5, [x2, #0x100]
      have hpp_fit : Fits (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD) 8 :=
        fits_node_field hfit_b hcur (by unfold BLOCK_NODE_PARENT_PAYLOAD; cases a.preset <;> decide)
      have hcan_pp : e.state.mem.canRead (addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD)) 8 = true :=
        canRead_node_field hadm hfit_b hcur (by unfold BLOCK_NODE_PARENT_PAYLOAD; cases a.preset <;> decide) hpp_fit
      have hpp_add_lt : blockNodeAddr a.preset m a cur + 0x100 < 2 ^ 64 := by
        unfold Fits BLOCK_NODE_PARENT_PAYLOAD at hpp_fit; omega
      have hadd_pp : addr (blockNodeAddr a.preset m a cur) + 0x100#64 =
          addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD) := by
        simpa [BLOCK_NODE_PARENT_PAYLOAD] using addr_add_nat (blockNodeAddr a.preset m a cur) 0x100 hpp_add_lt
      have hf8 : e.prog.fetchMem s3.mem s3.pc = some i8 := hfetch_k s3 ⟨8, by decide⟩ hs3_mem hs3_pc
      have hea8 : s3.readReg64 (.gpr 2#5) + 0x100#64 = addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD) := by
        rw [hs3_x2, hadd_pp]
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i8 s3 := ⟨_, rfl⟩
      have hst8 := step_ldr e.prog i8 s3 5#5 2#5 0x100#64
        (addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD)) rfl (by decide) hea8 (hs3_mem ▸ hcan_pp)
      rw [← hs4_eq] at hst8
      obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x5, hs4_regs⟩ := hst8
      have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
      have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_x5_val : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (nodeParentPayload a.preset m a cur) := by
        rw [hs4_x5, hs3_mem]
        simpa [nodeParentPayload] using read64_eq_u64At_bv e.state.mem m hadm.memory _
      -- Word 9: ldr x16, [x0, #0x108]
      have hf9 : e.prog.fetchMem s4.mem s4.pc = some i9 := hfetch_k s4 ⟨9, by decide⟩ hs4_mem hs4_pc
      have hea9 : s4.readReg64 (.gpr 0#5) + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
        rw [hs4_regs _ (by decide), hs3_x0, hadd_bo]
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i9 s4 := ⟨_, rfl⟩
      have hst9 := step_ldr e.prog i9 s4 16#5 0#5 0x108#64
        (addr (a.store + STORE_BLOCKS_OFFSET)) rfl (by decide) hea9 (hs4_mem ▸ hcan_bo)
      rw [← hs5_eq] at hst9
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x16, hs5_regs⟩ := hst9
      have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
        rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_x16_val : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (blocksPartOffset m a) := by
        rw [hs5_x16, hs4_mem]
        simpa [blocksPartOffset] using read64_eq_u64At_bv e.state.mem m hadm.memory _
      -- Word 10: add x16, x0, x16
      have hf10 : e.prog.fetchMem s5.mem s5.pc = some i10 := hfetch_k s5 ⟨10, by decide⟩ hs5_mem hs5_pc
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i10 s5 := ⟨_, rfl⟩
      have hst10 := step_add_rr e.prog i10 s5 16#5 0#5 16#5 rfl (by decide)
      rw [← hs6_eq] at hst10
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x16, hs6_regs⟩ := hst10
      have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
        rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_x16_val : s6.readReg64 (.gpr 16#5) = addr a.store + BitVec.ofNat 64 (blocksPartOffset m a) := by
        rw [hs6_x16, hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_x0, hs5_x16_val]
      -- Word 11: mov x17, #blockNodeSize
      have hf11 : e.prog.fetchMem s6.mem s6.pc = some (i11 a.preset) := hfetch_k s6 ⟨11, by decide⟩ hs6_mem hs6_pc
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst (i11 a.preset) s6 := ⟨_, rfl⟩
      have hst11 := step_movz e.prog (i11 a.preset) s6 17#5 (BitVec.ofNat 16 (blockNodeSize a.preset)) rfl (by decide)
      rw [← hs7_eq] at hst11
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x17, hs7_regs⟩ := hst11
      have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
        rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs7_x17_val : s7.readReg64 (.gpr 17#5) = BitVec.ofNat 64 (blockNodeSize a.preset) := by
        rw [hs7_x17]; cases a.preset <;> decide
      -- Word 12: madd x2, x4, x17, x16
      have hf12 : e.prog.fetchMem s7.mem s7.pc = some i12 := hfetch_k s7 ⟨12, by decide⟩ hs7_mem hs7_pc
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i12 s7 := ⟨_, rfl⟩
      have hst12 := step_madd e.prog i12 s7 2#5 4#5 17#5 16#5 rfl (by decide)
      rw [← hs8_eq] at hst12
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x2, hs8_regs⟩ := hst12
      have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
      have hs8_mem : s8.mem = e.state.mem := by rw [hs8_mem0, hs7_mem]
      have hs8_sp : s8.sp = e.state.sp := by rw [hs8_sp0, hs7_sp]
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
        rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs8_x2_val : s8.readReg64 (.gpr 2#5) = addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) := by
        rw [hs8_x2, hs7_regs _ (by decide), hs6_x16_val,
            hs7_regs _ (by decide), hs6_regs _ (by decide), hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_x4,
            hs7_x17_val]
        exact nodePtr_eq hfit_s hfit_b hbo_lt hpar_cnt
      -- Word 13: cmp x5, #1
      have hf13 : e.prog.fetchMem s8.mem s8.pc = some i13 := hfetch_k s8 ⟨13, by decide⟩ hs8_mem hs8_pc
      obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = e.prog.evalInst i13 s8 := ⟨_, rfl⟩
      have hst13 := step_cmp_1_x5 e.prog s8
      rw [← hs9_eq] at hst13
      obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_z, hs9_regs⟩ := hst13
      have hs9_run : s9.status = .Running := by rw [hs9_run0, hs8_run]
      have hs9_mem : s9.mem = e.state.mem := by rw [hs9_mem0, hs8_mem]
      have hs9_sp : s9.sp = e.state.sp := by rw [hs9_sp0, hs8_sp]
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
        rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hpp_z : s9.pstate.z = decide (nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL) := by
        rw [hs9_z, hs8_regs _ (by decide), hs7_regs _ (by decide), hs6_regs _ (by decide),
            hs5_regs _ (by decide), hs4_x5_val]
        have hlt1 := nodeParentPayload_lt a.preset m a cur
        have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 PAYLOAD_STATUS_FULL := rfl
        rw [h1]
        by_cases h : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
        · simp [h]
        · have hne : BitVec.ofNat 64 (nodeParentPayload a.preset m a cur) ≠ BitVec.ofNat 64 PAYLOAD_STATUS_FULL := by
            intro heq
            have hn := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at hn
            exact h hn
          simp [h, hne]
      -- Common pre-segment s..s9 (words 5..14)
      have hf14 : e.prog.fetchMem s9.mem s9.pc = some i14 := hfetch_k s9 ⟨14, by decide⟩ hs9_mem hs9_pc
      have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.store := by
        rw [hs9_regs, hs8_regs _ (by decide), hs7_regs _ (by decide), hs6_regs _ (by decide),
            hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_x0]
      have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) := by
        rw [hs9_regs, hs8_x2_val]
      have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 bid := by
        rw [hs9_regs, hs8_regs _ (by decide), hs7_regs _ (by decide), hs6_regs _ (by decide),
            hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_x3]
      have hs9_cs_hi : ∀ k, 19 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
        rw [hs9_regs, hs8_regs _ (mem_calleeSaved_ne_2 ⟨hk1, hk2⟩),
            hs7_regs _ (mem_calleeSaved_ne_17 ⟨hk1, hk2⟩),
            hs6_regs _ (mem_calleeSaved_ne_16 ⟨hk1, hk2⟩),
            hs5_regs _ (mem_calleeSaved_ne_16 ⟨hk1, hk2⟩),
            hs4_regs _ (mem_calleeSaved_ne_5 ⟨hk1, hk2⟩),
            hs3_regs, hs2_regs, hs1_regs _ (mem_calleeSaved_ne_4 ⟨hk1, hk2⟩)]
        exact hcs_hi k hk1 hk2
      have hs9_cs_18 : s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        change s9.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
        rw [hs9_regs, hs8_regs _ (by decide), hs7_regs _ (by decide), hs6_regs _ (by decide),
            hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_regs, hs2_regs, hs1_regs _ (by decide)]
        exact hcs_18
      have hs9_x30 : s9.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        rw [hs9_regs, hs8_regs _ (by decide), hs7_regs _ (by decide), hs6_regs _ (by decide),
            hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_regs, hs2_regs, hs1_regs _ (by decide)]
        exact hx30
      let evs9 : List Event :=
        [e.mkEvent i5 s, e.mkEvent i6 s1, e.mkEvent i7 s2,
         e.mkEvent i8 s3, e.mkEvent i9 s4, e.mkEvent i10 s5,
         e.mkEvent (i11 a.preset) s6, e.mkEvent i12 s7, e.mkEvent i13 s8]
      have hseg9 : DSeg e.prog e.mkEvent s s9 evs9 :=
        .step hrun hf5 rfl rfl hs1_eq (.step hs1_run hf6 rfl rfl hs2_eq (.step hs2_run hf7 rfl rfl hs3_eq (.step hs3_run hf8 rfl rfl hs4_eq (.step hs4_run hf9 rfl rfl hs5_eq (.step hs5_run hf10 rfl rfl hs6_eq (.step hs6_run hf11 rfl rfl hs7_eq (.step hs7_run hf12 rfl rfl hs8_eq (.step hs8_run hf13 rfl rfl hs9_eq (.nil s9)))))))))
      have hseg9_acc : evs9.flatMap Event.accesses =
          [⟨false, addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT), 8⟩,
           ⟨false, addr (blockNodeAddr a.preset m a cur + BLOCK_NODE_PARENT_PAYLOAD), 8⟩,
           ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] := by
        simp only [evs9, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
          hmk, mkEv, i5, i6, i7, i8, i9, i10, i11, i12, i13,
          dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hea5, hea8, hea9]
        rfl
      have hseg9_low : ∀ ev ∈ evs9, ev.low = e.state.sp ∧ ev.target = none := by
        intro ev hev
        simp only [evs9, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hmk]; exact ⟨hsp, rfl⟩
        · rw [hmk]; exact ⟨hs1_sp, rfl⟩
        · rw [hmk]; exact ⟨hs2_sp, rfl⟩
        · rw [hmk]; exact ⟨hs3_sp, rfl⟩
        · rw [hmk]; exact ⟨hs4_sp, rfl⟩
        · rw [hmk]; exact ⟨hs5_sp, rfl⟩
        · rw [hmk]; exact ⟨hs6_sp, rfl⟩
        · rw [hmk]; exact ⟨hs7_sp, rfl⟩
        · rw [hmk]; exact ⟨hs8_sp, rfl⟩
      by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
      · -- Fall through at word 14 to word 15
        obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = e.prog.evalInst i14 s9 := ⟨_, rfl⟩
        have hst14 := step_bcond_ne e.prog s9 0xffffffffffffffdc#64
        dsimp only [i14] at hs10_eq; rw [← hs10_eq] at hst14
        obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_regs⟩ := hst14
        have hzt : s9.pstate.z = true := by simp [hpp_z, hpp]
        have hs10_run : s10.status = .Running := by rw [hs10_run0, hs9_run]
        have hs10_mem : s10.mem = e.state.mem := by rw [hs10_mem0, hs9_mem]
        have hs10_sp : s10.sp = e.state.sp := by rw [hs10_sp0, hs9_sp]
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
          rw [hs10_pc0, hzt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hs9_pc, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        -- Word 15: ldr x5, [x2, #0x110]
        have hver_fit : Fits (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_PAYLOAD_VERIFIED) 8 :=
          fits_node_field hfit_b hpar_cnt (by unfold BLOCK_NODE_PAYLOAD_VERIFIED; cases a.preset <;> decide)
        have hcan_ver : e.state.mem.canRead
            (addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_PAYLOAD_VERIFIED)) 8 = true :=
          canRead_node_field hadm hfit_b hpar_cnt (by unfold BLOCK_NODE_PAYLOAD_VERIFIED; cases a.preset <;> decide) hver_fit
        have hver_add_lt : blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + 0x110 < 2 ^ 64 := by
          unfold Fits BLOCK_NODE_PAYLOAD_VERIFIED at hver_fit; omega
        have hadd_ver : addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) + 0x110#64 =
            addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_PAYLOAD_VERIFIED) := by
          simpa [BLOCK_NODE_PAYLOAD_VERIFIED] using
            addr_add_nat (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) 0x110 hver_add_lt
        have hf15 : e.prog.fetchMem s10.mem s10.pc = some i15 := hfetch_k s10 ⟨15, by decide⟩ hs10_mem hs10_pc
        have hea15 : s10.readReg64 (.gpr 2#5) + 0x110#64 =
            addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_PAYLOAD_VERIFIED) := by
          rw [hs10_regs, hs9_x2, hadd_ver]
        obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = e.prog.evalInst i15 s10 := ⟨_, rfl⟩
        have hst15 := step_ldr e.prog i15 s10 5#5 2#5 0x110#64
          (addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_PAYLOAD_VERIFIED))
          rfl (by decide) hea15 (hs10_mem ▸ hcan_ver)
        rw [← hs11_eq] at hst15
        obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_x5, hs11_regs⟩ := hst15
        have hs11_run : s11.status = .Running := by rw [hs11_run0, hs10_run]
        have hs11_mem : s11.mem = e.state.mem := by rw [hs11_mem0, hs10_mem]
        have hs11_sp : s11.sp = e.state.sp := by rw [hs11_sp0, hs10_sp]
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
          rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs11_x5_val : s11.readReg64 (.gpr 5#5) =
            BitVec.ofNat 64 (nodePayloadVerified a.preset m a (nodeParent a.preset m a cur)) := by
          rw [hs11_x5, hs10_mem]
          simpa [nodePayloadVerified] using read64_eq_u64At_bv e.state.mem m hadm.memory _
        have hx5_zero : decide (s11.readReg64 (.gpr 5#5) = 0#64) =
            decide (nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0) := by
          rw [hs11_x5_val]
          have hlt1 := nodePayloadVerified_lt a.preset m a (nodeParent a.preset m a cur)
          by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
          · simp [hv]
          · have hne : BitVec.ofNat 64 (nodePayloadVerified a.preset m a (nodeParent a.preset m a cur)) ≠ 0#64 := by
              intro heq
              have hn := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at hn
              exact hv hn
            simp [hv, hne]
        have hf16 : e.prog.fetchMem s11.mem s11.pc = some i16 := hfetch_k s11 ⟨16, by decide⟩ hs11_mem hs11_pc
        by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
        · -- Taken at word 16 -> word 26: mov x0, #0x2b; ret
          obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = e.prog.evalInst i16 s11 := ⟨_, rfl⟩
          have hst16 := step_cbz e.prog s11 5#5 0x28#64
          dsimp only [i16] at hs12_eq; rw [← hs12_eq] at hst16
          obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, hs12_regs⟩ := hst16
          have hz5 : s11.readReg64 (.gpr 5#5) = 0#64 := by
            have : decide (s11.readReg64 (.gpr 5#5) = 0#64) = true := by simp [hx5_zero, hv]
            exact of_decide_eq_true this
          have hs12_run : s12.status = .Running := by rw [hs12_run0, hs11_run]
          have hs12_mem : s12.mem = e.state.mem := by rw [hs12_mem0, hs11_mem]
          have hs12_sp : s12.sp = e.state.sp := by rw [hs12_sp0, hs11_sp]
          have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 26) := by
            rw [hs12_pc0, ite_eq_left hz5, hs11_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hf26 : e.prog.fetchMem s12.mem s12.pc = some i26 := hfetch_k s12 ⟨26, by decide⟩ hs12_mem hs12_pc
          obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = e.prog.evalInst i26 s12 := ⟨_, rfl⟩
          have hst26 := step_movz e.prog i26 s12 0#5 0x2b#16 rfl (by decide)
          rw [← hs13_eq] at hst26
          obtain ⟨hs13_pc0, hs13_mem0, hs13_run0, hs13_sp0, hs13_x0, hs13_regs⟩ := hst26
          have hs13_run : s13.status = .Running := by rw [hs13_run0, hs12_run]
          have hs13_mem : s13.mem = e.state.mem := by rw [hs13_mem0, hs12_mem]
          have hs13_sp : s13.sp = e.state.sp := by rw [hs13_sp0, hs12_sp]
          have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 27) := by
            rw [hs13_pc0, hs12_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hf27 : e.prog.fetchMem s13.mem s13.pc = some i27 := hfetch_k s13 ⟨27, by decide⟩ hs13_mem hs13_pc
          obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i27 s13 := ⟨_, rfl⟩
          have hst27 := step_ret e.prog i27 s13 rfl
          rw [← hf_eq] at hst27
          obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst27
          have hf_run : f.status = .Running := by rw [hf_run0, hs13_run]
          have hf_mem : f.mem = e.state.mem := by rw [hf_mem0, hs13_mem]
          have hf_sp : f.sp = e.state.sp := by rw [hf_sp0, hs13_sp]
          have hf_ret : Returned e f := by
            refine ⟨?_, hf_sp, ?_, ?_⟩
            · rw [hf_pc, hs13_regs _ (by decide), hs12_regs, hs11_regs _ (by decide),
                  hs10_regs]; exact hs9_x30
            · intro k hk1 hk2
              change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
              rw [hf_regs, hs13_regs _ (mem_calleeSaved_ne_0 ⟨hk1, hk2⟩), hs12_regs,
                  hs11_regs _ (mem_calleeSaved_ne_5 ⟨hk1, hk2⟩), hs10_regs]
              exact hs9_cs_hi k hk1 hk2
            · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
              rw [hf_regs, hs13_regs _ (by decide), hs12_regs, hs11_regs _ (by decide), hs10_regs]
              exact hs9_cs_18
          let evsTail : List Event :=
            [e.mkEvent i14 s9, e.mkEvent i15 s10, e.mkEvent i16 s11,
             e.mkEvent i26 s12, e.mkEvent i27 s13]
          have hsegTail : DWalk e.prog e.mkEvent 0 s9 f evsTail :=
            dwalk_flat_step_eq hs9_run hf14 rfl rfl hs10_eq (dwalk_flat_step_eq hs10_run hf15 rfl rfl hs11_eq (dwalk_flat_step_eq hs11_run hf16 rfl rfl hs12_eq (dwalk_flat_step_eq hs12_run hf26 rfl rfl hs13_eq (by rw [hf_eq]; exact .last hs13_run hf27 rfl (by rw [← hf_eq]; exact hf_run)))))
          have hw := hseg9.toDWalk hsegTail
          refine ⟨f, evs9 ++ evsTail, hw, ?_, ?_, hf_mem, hf_ret, ?_, ?_, ?_⟩
          · change (f.readReg64 (.gpr 0#5)).toNat = _
            rw [hf_regs, hs13_x0]
            simp [walkGasLimit, hpar_none, hpp, hv, Status.INVALID_PARENT_PAYLOAD]
          · intro limit hlim
            simp [walkGasLimit, hpar_none, hpp, hv] at hlim
          · rw [List.flatMap_append, hseg9_acc]
            have htail_acc : evsTail.flatMap Event.accesses =
                [⟨false, addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_PAYLOAD_VERIFIED), 8⟩] := by
              simp only [evsTail, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
                hmk, mkEv, i14, i15, i16, i26, i27, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hea15]
            rw [htail_acc]
            simp [loopAccesses, hpar_none, hpp, hv]
          · simp [evs9, evsTail, loopSteps, hpar_none, hpp, hv]
          · intro ev hev
            rw [List.mem_append] at hev
            rcases hev with h9 | ht
            · exact hseg9_low ev h9
            · simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl
              · rw [hmk]; exact ⟨hs9_sp, rfl⟩
              · rw [hmk]; exact ⟨hs10_sp, rfl⟩
              · rw [hmk]; exact ⟨hs11_sp, rfl⟩
              · rw [hmk]; exact ⟨hs12_sp, rfl⟩
              · rw [hmk]; exact ⟨hs13_sp, rfl⟩
        · -- Verified ≠ 0: word 16..22 -> overflow (28..29) or ok (23..25)
          obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = e.prog.evalInst i16 s11 := ⟨_, rfl⟩
          have hst16 := step_cbz e.prog s11 5#5 0x28#64
          dsimp only [i16] at hs12_eq; rw [← hs12_eq] at hst16
          obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, hs12_regs⟩ := hst16
          have hnz5 : s11.readReg64 (.gpr 5#5) ≠ 0#64 := by
            have : decide (s11.readReg64 (.gpr 5#5) = 0#64) = false := by simp [hx5_zero, hv]
            exact of_decide_eq_false this
          have hs12_run : s12.status = .Running := by rw [hs12_run0, hs11_run]
          have hs12_mem : s12.mem = e.state.mem := by rw [hs12_mem0, hs11_mem]
          have hs12_sp : s12.sp = e.state.sp := by rw [hs12_sp0, hs11_sp]
          have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
            rw [hs12_pc0, ite_eq_right hnz5, hs11_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          -- Word 17: ldr x3, [x2, #0x118]
          let p := nodeGasLimit a.preset m a (nodeParent a.preset m a cur)
          have hgl_fit : Fits (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_GAS_LIMIT) 8 :=
            fits_node_field hfit_b hpar_cnt (by unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide)
          have hcan_gl : e.state.mem.canRead
              (addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_GAS_LIMIT)) 8 = true :=
            canRead_node_field hadm hfit_b hpar_cnt (by unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide) hgl_fit
          have hgl_add_lt : blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + 0x118 < 2 ^ 64 := by
            unfold Fits BLOCK_NODE_GAS_LIMIT at hgl_fit; omega
          have hadd_gl : addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) + 0x118#64 =
              addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_GAS_LIMIT) := by
            simpa [BLOCK_NODE_GAS_LIMIT] using
              addr_add_nat (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) 0x118 hgl_add_lt
          have hf17 : e.prog.fetchMem s12.mem s12.pc = some i17 := hfetch_k s12 ⟨17, by decide⟩ hs12_mem hs12_pc
          have hea17 : s12.readReg64 (.gpr 2#5) + 0x118#64 =
              addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_GAS_LIMIT) := by
            rw [hs12_regs, hs11_regs _ (by decide), hs10_regs, hs9_x2, hadd_gl]
          obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = e.prog.evalInst i17 s12 := ⟨_, rfl⟩
          have hst17 := step_ldr e.prog i17 s12 3#5 2#5 0x118#64
            (addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_GAS_LIMIT))
            rfl (by decide) hea17 (hs12_mem ▸ hcan_gl)
          rw [← hs13_eq] at hst17
          obtain ⟨hs13_pc0, hs13_mem0, hs13_run0, hs13_sp0, hs13_x3, hs13_regs⟩ := hst17
          have hs13_run : s13.status = .Running := by rw [hs13_run0, hs12_run]
          have hs13_mem : s13.mem = e.state.mem := by rw [hs13_mem0, hs12_mem]
          have hs13_sp : s13.sp = e.state.sp := by rw [hs13_sp0, hs12_sp]
          have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
            rw [hs13_pc0, hs12_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs13_x3_val : s13.readReg64 (.gpr 3#5) = BitVec.ofNat 64 p := by
            rw [hs13_x3, hs12_mem]
            simpa [p, nodeGasLimit] using read64_eq_u64At_bv e.state.mem m hadm.memory _
          have hp_lt : p < 2 ^ 64 := nodeGasLimit_lt a.preset m a (nodeParent a.preset m a cur)
          -- Word 18: lsr x4, x3, #10
          have hf18 : e.prog.fetchMem s13.mem s13.pc = some i18 := hfetch_k s13 ⟨18, by decide⟩ hs13_mem hs13_pc
          obtain ⟨s14, hs14_eq⟩ : ∃ s14, s14 = e.prog.evalInst i18 s13 := ⟨_, rfl⟩
          have hst18 := step_ubfm_lsr10 e.prog s13
          rw [← hs14_eq] at hst18
          obtain ⟨hs14_pc0, hs14_mem0, hs14_run0, hs14_sp0, hs14_x4, hs14_regs⟩ := hst18
          have hs14_run : s14.status = .Running := by rw [hs14_run0, hs13_run]
          have hs14_mem : s14.mem = e.state.mem := by rw [hs14_mem0, hs13_mem]
          have hs14_sp : s14.sp = e.state.sp := by rw [hs14_sp0, hs13_sp]
          have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
            rw [hs14_pc0, hs13_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hs14_x4_val : s14.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (p / 1024) := by
            rw [hs14_x4, hs13_x3_val]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hp_lt, Nat.shiftRight_eq_div_pow,
                Nat.mod_eq_of_lt (by omega : p / 2 ^ 10 < 2 ^ 64)]
          -- Word 19: subs x4, x4, #1
          have hf19 : e.prog.fetchMem s14.mem s14.pc = some i19 := hfetch_k s14 ⟨19, by decide⟩ hs14_mem hs14_pc
          obtain ⟨s15, hs15_eq⟩ : ∃ s15, s15 = e.prog.evalInst i19 s14 := ⟨_, rfl⟩
          have hst19 := step_subs_1_x4 e.prog s14
          rw [← hs15_eq] at hst19
          obtain ⟨hs15_pc0, hs15_mem0, hs15_run0, hs15_sp0, hs15_x4, hs15_c, hs15_regs⟩ := hst19
          have hs15_run : s15.status = .Running := by rw [hs15_run0, hs14_run]
          have hs15_mem : s15.mem = e.state.mem := by rw [hs15_mem0, hs14_mem]
          have hs15_sp : s15.sp = e.state.sp := by rw [hs15_sp0, hs14_sp]
          have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 20) := by
            rw [hs15_pc0, hs14_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          -- Word 20: csel x4, x4, xzr, hs
          have hf20 : e.prog.fetchMem s15.mem s15.pc = some i20 := hfetch_k s15 ⟨20, by decide⟩ hs15_mem hs15_pc
          obtain ⟨s16, hs16_eq⟩ : ∃ s16, s16 = e.prog.evalInst i20 s15 := ⟨_, rfl⟩
          have hst20 := step_csel_hs_xzr_x4 e.prog s15
          rw [← hs16_eq] at hst20
          obtain ⟨hs16_pc0, hs16_mem0, hs16_run0, hs16_sp0, hs16_x4, hs16_regs⟩ := hst20
          have hs16_run : s16.status = .Running := by rw [hs16_run0, hs15_run]
          have hs16_mem : s16.mem = e.state.mem := by rw [hs16_mem0, hs15_mem]
          have hs16_sp : s16.sp = e.state.sp := by rw [hs16_sp0, hs15_sp]
          have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
            rw [hs16_pc0, hs15_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          have hsub_nat_lt : p / 1024 < 2 ^ 64 := by omega
          have hsat_lt : saturatingSub1 (p / 1024) < 2 ^ 64 := by
            unfold saturatingSub1; split <;> omega
          have hs16_x4_val : s16.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (saturatingSub1 (p / 1024)) := by
            rw [hs16_x4, hs15_c, hs15_x4, hs14_x4_val]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_nat_lt]
            unfold saturatingSub1
            by_cases hq : p / 1024 = 0
            · simp [hq]
            · have hle : 1 ≤ p / 1024 := by omega
              simp only [hq, hle, ↓reduceIte, decide_true]
              apply BitVec.eq_of_toNat_eq
              have h1t : (1#64 : BitVec 64).toNat = 1 := rfl
              rw [BitVec.toNat_sub, h1t, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hsub_nat_lt,
                  Nat.mod_eq_of_lt (by omega : p / 1024 - 1 < 2 ^ 64)]
              omega
          have hs16_x3_val : s16.readReg64 (.gpr 3#5) = BitVec.ofNat 64 p := by
            rw [hs16_regs _ (by decide), hs15_regs _ (by decide), hs14_regs _ (by decide), hs13_x3_val]
          -- Word 21: adds x3, x3, x4
          have hf21 : e.prog.fetchMem s16.mem s16.pc = some i21 := hfetch_k s16 ⟨21, by decide⟩ hs16_mem hs16_pc
          obtain ⟨s17, hs17_eq⟩ : ∃ s17, s17 = e.prog.evalInst i21 s16 := ⟨_, rfl⟩
          have hst21 := step_adds_x3_x4 e.prog s16
          rw [← hs17_eq] at hst21
          obtain ⟨hs17_pc0, hs17_mem0, hs17_run0, hs17_sp0, hs17_x3, hs17_c, hs17_regs⟩ := hst21
          have hs17_run : s17.status = .Running := by rw [hs17_run0, hs16_run]
          have hs17_mem : s17.mem = e.state.mem := by rw [hs17_mem0, hs16_mem]
          have hs17_sp : s17.sp = e.state.sp := by rw [hs17_sp0, hs16_sp]
          have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * 22) := by
            rw [hs17_pc0, hs16_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
          let lim := p + saturatingSub1 (p / 1024)
          have hadd_c : s17.pstate.c = decide (2 ^ 64 ≤ lim) := by
            rw [hs17_c, hs16_x3_val, hs16_x4_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hsat_lt]
          have hs17_x3_val : s17.readReg64 (.gpr 3#5) = BitVec.ofNat 64 lim := by
            rw [hs17_x3, hs16_x3_val, hs16_x4_val, BitVec.ofNat_add]
          have hf22 : e.prog.fetchMem s17.mem s17.pc = some i22 := hfetch_k s17 ⟨22, by decide⟩ hs17_mem hs17_pc
          have hs17_cs_hi : ∀ k, 19 ≤ k → k ≤ 29 → s17.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
            intro k hk1 hk2
            change s17.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
            rw [hs17_regs _ (mem_calleeSaved_ne_3 ⟨hk1, hk2⟩),
                hs16_regs _ (mem_calleeSaved_ne_4 ⟨hk1, hk2⟩),
                hs15_regs _ (mem_calleeSaved_ne_4 ⟨hk1, hk2⟩),
                hs14_regs _ (mem_calleeSaved_ne_4 ⟨hk1, hk2⟩),
                hs13_regs _ (mem_calleeSaved_ne_3 ⟨hk1, hk2⟩),
                hs12_regs, hs11_regs _ (mem_calleeSaved_ne_5 ⟨hk1, hk2⟩), hs10_regs]
            exact hs9_cs_hi k hk1 hk2
          have hs17_cs_18 : s17.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
            change s17.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
            rw [hs17_regs _ (by decide), hs16_regs _ (by decide), hs15_regs _ (by decide),
                hs14_regs _ (by decide), hs13_regs _ (by decide), hs12_regs,
                hs11_regs _ (by decide), hs10_regs]
            exact hs9_cs_18
          have hs17_x30 : s17.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
            rw [hs17_regs _ (by decide), hs16_regs _ (by decide), hs15_regs _ (by decide),
                hs14_regs _ (by decide), hs13_regs _ (by decide), hs12_regs,
                hs11_regs _ (by decide), hs10_regs]
            exact hs9_x30
          let evsMid : List Event :=
            [e.mkEvent i14 s9, e.mkEvent i15 s10, e.mkEvent i16 s11, e.mkEvent i17 s12,
             e.mkEvent i18 s13, e.mkEvent i19 s14, e.mkEvent i20 s15, e.mkEvent i21 s16]
          have hsegMid : DSeg e.prog e.mkEvent s9 s17 evsMid :=
            .step hs9_run hf14 rfl rfl hs10_eq (.step hs10_run hf15 rfl rfl hs11_eq (.step hs11_run hf16 rfl rfl hs12_eq (.step hs12_run hf17 rfl rfl hs13_eq (.step hs13_run hf18 rfl rfl hs14_eq (.step hs14_run hf19 rfl rfl hs15_eq (.step hs15_run hf20 rfl rfl hs16_eq (.step hs16_run hf21 rfl rfl hs17_eq (.nil s17))))))))
          have hsegMid_acc : evsMid.flatMap Event.accesses =
              [⟨false, addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_PAYLOAD_VERIFIED), 8⟩,
               ⟨false, addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur) + BLOCK_NODE_GAS_LIMIT), 8⟩] := by
            simp only [evsMid, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
              hmk, mkEv, i14, i15, i16, i17, i18, i19, i20, i21,
              dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hea15, hea17]
            rfl
          have hsegMid_low : ∀ ev ∈ evsMid, ev.low = e.state.sp ∧ ev.target = none := by
            intro ev hev
            simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hmk]; exact ⟨hs9_sp, rfl⟩
            · rw [hmk]; exact ⟨hs10_sp, rfl⟩
            · rw [hmk]; exact ⟨hs11_sp, rfl⟩
            · rw [hmk]; exact ⟨hs12_sp, rfl⟩
            · rw [hmk]; exact ⟨hs13_sp, rfl⟩
            · rw [hmk]; exact ⟨hs14_sp, rfl⟩
            · rw [hmk]; exact ⟨hs15_sp, rfl⟩
            · rw [hmk]; exact ⟨hs16_sp, rfl⟩
          by_cases hfit_lim : lim < 2 ^ 64
          · -- No overflow: fall through at word 22 to word 23 (mov x1, x3; mov x0, #0; ret)
            obtain ⟨s18, hs18_eq⟩ : ∃ s18, s18 = e.prog.evalInst i22 s17 := ⟨_, rfl⟩
            have hst22 := step_bcond_cs e.prog s17 0x18#64
            have hs18_eq' : s18 = e.prog.evalInst (.bCond .CS 0x18#64) s17 := hs18_eq
            rw [← hs18_eq'] at hst22
            obtain ⟨hs18_pc0, hs18_mem0, hs18_run0, hs18_sp0, hs18_regs⟩ := hst22
            have hcf : s17.pstate.c = false := by
              rw [hadd_c]; exact decide_eq_false (by omega)
            have hs18_run : s18.status = .Running := by rw [hs18_run0, hs17_run]
            have hs18_mem : s18.mem = e.state.mem := by rw [hs18_mem0, hs17_mem]
            have hs18_sp : s18.sp = e.state.sp := by rw [hs18_sp0, hs17_sp]
            have hs18_pc : s18.pc = e.base + BitVec.ofNat 64 (4 * 23) := by
              rw [hs18_pc0, hcf]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hs17_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hf23 : e.prog.fetchMem s18.mem s18.pc = some i23 := hfetch_k s18 ⟨23, by decide⟩ hs18_mem hs18_pc
            obtain ⟨s19, hs19_eq⟩ : ∃ s19, s19 = e.prog.evalInst i23 s18 := ⟨_, rfl⟩
            have hst23 := step_mov_orr_x1_x3 e.prog s18
            rw [← hs19_eq] at hst23
            obtain ⟨hs19_pc0, hs19_mem0, hs19_run0, hs19_sp0, hs19_x1, hs19_regs⟩ := hst23
            have hs19_run : s19.status = .Running := by rw [hs19_run0, hs18_run]
            have hs19_mem : s19.mem = e.state.mem := by rw [hs19_mem0, hs18_mem]
            have hs19_sp : s19.sp = e.state.sp := by rw [hs19_sp0, hs18_sp]
            have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (4 * 24) := by
              rw [hs19_pc0, hs18_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hs19_x1' : s19.readReg64 (.gpr 1#5) = BitVec.ofNat 64 lim := by
              rw [hs19_x1, hs18_regs, hs17_x3_val]
            have hf24 : e.prog.fetchMem s19.mem s19.pc = some i24 := hfetch_k s19 ⟨24, by decide⟩ hs19_mem hs19_pc
            obtain ⟨s20, hs20_eq⟩ : ∃ s20, s20 = e.prog.evalInst i24 s19 := ⟨_, rfl⟩
            have hst24 := step_movz e.prog i24 s19 0#5 0#16 rfl (by decide)
            rw [← hs20_eq] at hst24
            obtain ⟨hs20_pc0, hs20_mem0, hs20_run0, hs20_sp0, hs20_x0, hs20_regs⟩ := hst24
            have hs20_run : s20.status = .Running := by rw [hs20_run0, hs19_run]
            have hs20_mem : s20.mem = e.state.mem := by rw [hs20_mem0, hs19_mem]
            have hs20_sp : s20.sp = e.state.sp := by rw [hs20_sp0, hs19_sp]
            have hs20_pc : s20.pc = e.base + BitVec.ofNat 64 (4 * 25) := by
              rw [hs20_pc0, hs19_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hf25 : e.prog.fetchMem s20.mem s20.pc = some i25 := hfetch_k s20 ⟨25, by decide⟩ hs20_mem hs20_pc
            obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i25 s20 := ⟨_, rfl⟩
            have hst25 := step_ret e.prog i25 s20 rfl
            rw [← hf_eq] at hst25
            obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst25
            have hf_run : f.status = .Running := by rw [hf_run0, hs20_run]
            have hf_mem : f.mem = e.state.mem := by rw [hf_mem0, hs20_mem]
            have hf_sp : f.sp = e.state.sp := by rw [hf_sp0, hs20_sp]
            have hf_ret : Returned e f := by
              refine ⟨?_, hf_sp, ?_, ?_⟩
              · rw [hf_pc, hs20_regs _ (by decide), hs19_regs _ (by decide), hs18_regs]
                exact hs17_x30
              · intro k hk1 hk2
                change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
                rw [hf_regs, hs20_regs _ (mem_calleeSaved_ne_0 ⟨hk1, hk2⟩),
                    hs19_regs _ (mem_calleeSaved_ne_1 ⟨hk1, hk2⟩), hs18_regs]
                exact hs17_cs_hi k hk1 hk2
              · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
                rw [hf_regs, hs20_regs _ (by decide), hs19_regs _ (by decide), hs18_regs]
                exact hs17_cs_18
            let evsEnd : List Event :=
              [e.mkEvent i22 s17, e.mkEvent i23 s18, e.mkEvent i24 s19, e.mkEvent i25 s20]
            have hsegEnd : DWalk e.prog e.mkEvent 0 s17 f evsEnd :=
              dwalk_flat_step_eq hs17_run hf22 rfl rfl hs18_eq (dwalk_flat_step_eq hs18_run hf23 rfl rfl hs19_eq (dwalk_flat_step_eq hs19_run hf24 rfl rfl hs20_eq (by rw [hf_eq]; exact .last hs20_run hf25 rfl (by rw [← hf_eq]; exact hf_run))))
            have hw := (hseg9.append hsegMid).toDWalk hsegEnd
            refine ⟨f, (evs9 ++ evsMid) ++ evsEnd, hw, ?_, ?_, hf_mem, hf_ret, ?_, ?_, ?_⟩
            · change (f.readReg64 (.gpr 0#5)).toNat = _
              rw [hf_regs, hs20_x0]
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim, Status.OK]
            · intro limit hlim
              simp only [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim,
                ↓reduceIte, Except.ok.injEq] at hlim
              subst hlim
              change f.readReg64 (.gpr 1#5) = _
              rw [hf_regs, hs20_regs _ (by decide), hs19_x1']
            · rw [List.flatMap_append, List.flatMap_append, hseg9_acc, hsegMid_acc]
              have hend_acc : evsEnd.flatMap Event.accesses = [] := by
                simp only [evsEnd, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  hmk, mkEv, i22, i23, i24, i25, dataAccesses]
              rw [hend_acc, List.append_nil]
              simp [loopAccesses, hpar_none, hpp, hv]
            · simp [evs9, evsMid, evsEnd, loopSteps, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim]
            · intro ev hev
              rw [List.mem_append, List.mem_append] at hev
              rcases hev with (h9 | hm) | he
              · exact hseg9_low ev h9
              · exact hsegMid_low ev hm
              · simp only [evsEnd, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl
                · rw [hmk]; exact ⟨hs17_sp, rfl⟩
                · rw [hmk]; exact ⟨hs18_sp, rfl⟩
                · rw [hmk]; exact ⟨hs19_sp, rfl⟩
                · rw [hmk]; exact ⟨hs20_sp, rfl⟩
          · -- Overflow: taken at word 22 -> word 28 (mov x0, #4; ret)
            obtain ⟨s18, hs18_eq⟩ : ∃ s18, s18 = e.prog.evalInst i22 s17 := ⟨_, rfl⟩
            have hst22 := step_bcond_cs e.prog s17 0x18#64
            dsimp only [i22] at hs18_eq; rw [← hs18_eq] at hst22
            obtain ⟨hs18_pc0, hs18_mem0, hs18_run0, hs18_sp0, hs18_regs⟩ := hst22
            have hct : s17.pstate.c = true := by
              rw [hadd_c]; exact decide_eq_true (by omega)
            have hs18_run : s18.status = .Running := by rw [hs18_run0, hs17_run]
            have hs18_mem : s18.mem = e.state.mem := by rw [hs18_mem0, hs17_mem]
            have hs18_sp : s18.sp = e.state.sp := by rw [hs18_sp0, hs17_sp]
            have hs18_pc : s18.pc = e.base + BitVec.ofNat 64 (4 * 28) := by
              simp only [hs18_pc0, hct, ↓reduceIte]; rw [hs17_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hf28 : e.prog.fetchMem s18.mem s18.pc = some i28 := hfetch_k s18 ⟨28, by decide⟩ hs18_mem hs18_pc
            obtain ⟨s19, hs19_eq⟩ : ∃ s19, s19 = e.prog.evalInst i28 s18 := ⟨_, rfl⟩
            have hst28 := step_movz e.prog i28 s18 0#5 4#16 rfl (by decide)
            rw [← hs19_eq] at hst28
            obtain ⟨hs19_pc0, hs19_mem0, hs19_run0, hs19_sp0, hs19_x0, hs19_regs⟩ := hst28
            have hs19_run : s19.status = .Running := by rw [hs19_run0, hs18_run]
            have hs19_mem : s19.mem = e.state.mem := by rw [hs19_mem0, hs18_mem]
            have hs19_sp : s19.sp = e.state.sp := by rw [hs19_sp0, hs18_sp]
            have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (4 * 29) := by
              rw [hs19_pc0, hs18_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
            have hf29 : e.prog.fetchMem s19.mem s19.pc = some i29 := hfetch_k s19 ⟨29, by decide⟩ hs19_mem hs19_pc
            obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i29 s19 := ⟨_, rfl⟩
            have hst29 := step_ret e.prog i29 s19 rfl
            rw [← hf_eq] at hst29
            obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst29
            have hf_run : f.status = .Running := by rw [hf_run0, hs19_run]
            have hf_mem : f.mem = e.state.mem := by rw [hf_mem0, hs19_mem]
            have hf_sp : f.sp = e.state.sp := by rw [hf_sp0, hs19_sp]
            have hf_ret : Returned e f := by
              refine ⟨?_, hf_sp, ?_, ?_⟩
              · rw [hf_pc, hs19_regs _ (by decide), hs18_regs]
                exact hs17_x30
              · intro k hk1 hk2
                change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
                rw [hf_regs, hs19_regs _ (mem_calleeSaved_ne_0 ⟨hk1, hk2⟩), hs18_regs]
                exact hs17_cs_hi k hk1 hk2
              · change f.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
                rw [hf_regs, hs19_regs _ (by decide), hs18_regs]
                exact hs17_cs_18
            let evsEnd : List Event := [e.mkEvent i22 s17, e.mkEvent i28 s18, e.mkEvent i29 s19]
            have hsegEnd : DWalk e.prog e.mkEvent 0 s17 f evsEnd :=
              dwalk_flat_step_eq hs17_run hf22 rfl rfl hs18_eq (dwalk_flat_step_eq hs18_run hf28 rfl rfl hs19_eq (by rw [hf_eq]; exact .last hs19_run hf29 rfl (by rw [← hf_eq]; exact hf_run)))
            have hw := (hseg9.append hsegMid).toDWalk hsegEnd
            refine ⟨f, (evs9 ++ evsMid) ++ evsEnd, hw, ?_, ?_, hf_mem, hf_ret, ?_, ?_, ?_⟩
            · change (f.readReg64 (.gpr 0#5)).toNat = _
              rw [hf_regs, hs19_x0]
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim, Status.INVALID_OVERFLOW]
            · intro limit hlim
              simp [walkGasLimit, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim] at hlim
            · rw [List.flatMap_append, List.flatMap_append, hseg9_acc, hsegMid_acc]
              have hend_acc : evsEnd.flatMap Event.accesses = [] := by
                simp only [evsEnd, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  hmk, mkEv, i22, i28, i29, dataAccesses]
              rw [hend_acc, List.append_nil]
              simp [loopAccesses, hpar_none, hpp, hv]
            · simp [evs9, evsMid, evsEnd, loopSteps, hpar_none, hpp, hv, maxGasLimitAfterNat, p, lim, hfit_lim]
            · intro ev hev
              rw [List.mem_append, List.mem_append] at hev
              rcases hev with (h9 | hm) | he
              · exact hseg9_low ev h9
              · exact hsegMid_low ev hm
              · simp only [evsEnd, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl
                · rw [hmk]; exact ⟨hs17_sp, rfl⟩
                · rw [hmk]; exact ⟨hs18_sp, rfl⟩
                · rw [hmk]; exact ⟨hs19_sp, rfl⟩
      · -- Taken at word 14 -> word 5: loop step to par < cur
        obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = e.prog.evalInst i14 s9 := ⟨_, rfl⟩
        have hst14 := step_bcond_ne e.prog s9 0xffffffffffffffdc#64
        dsimp only [i14] at hs10_eq; rw [← hs10_eq] at hst14
        obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_regs⟩ := hst14
        have hzf : s9.pstate.z = false := by simp [hpp_z, hpp]
        have hs10_run : s10.status = .Running := by rw [hs10_run0, hs9_run]
        have hs10_mem : s10.mem = e.state.mem := by rw [hs10_mem0, hs9_mem]
        have hs10_sp : s10.sp = e.state.sp := by rw [hs10_sp0, hs9_sp]
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
          rw [hs10_pc0, hzf]; simp only [Bool.not_false, ↓reduceIte]; rw [hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.store := by rw [hs10_regs, hs9_x0]
        have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr (blockNodeAddr a.preset m a (nodeParent a.preset m a cur)) := by
          rw [hs10_regs, hs9_x2]
        have hs10_x3 : s10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 bid := by rw [hs10_regs, hs9_x3]
        have hs10_cs_hi : ∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2; dsimp only [argReg]; rw [hs10_regs]; exact hs9_cs_hi k hk1 hk2
        have hs10_cs_18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
          dsimp only [argReg]; rw [hs10_regs]; exact hs9_cs_18
        have hs10_x30 : s10.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
          rw [hs10_regs]; exact hs9_x30
        obtain ⟨f, evsRest, hwRest, hf_x0, hf_x1, hf_mem, hf_ret, hacc_rest, hlen_rest, hlow_rest⟩ :=
          ih _ hpar_lt hpar_cnt s10 bid hbid_lt hs10_run hs10_mem hs10_pc hs10_sp
            hs10_x0 hs10_x2 hs10_x3 hs10_cs_hi hs10_cs_18 hs10_x30
        have hstep14 : DSeg e.prog e.mkEvent s9 s10 [e.mkEvent i14 s9] :=
          .step hs9_run hf14 rfl rfl hs10_eq (.nil s10)
        have hw := (hseg9.append hstep14).toDWalk hwRest
        have hfuel_walk : walkGasLimit m a bid cur (nodeParent a.preset m a cur) =
            walkGasLimit m a bid (nodeParent a.preset m a cur + 1) (nodeParent a.preset m a cur) :=
          walkGasLimit_fuel_ge hent _ hpar_cnt cur hpar_lt
        have hla : loopAccesses m a cur (nodeParent a.preset m a cur) =
            loopAccesses m a (nodeParent a.preset m a cur + 1) (nodeParent a.preset m a cur) :=
          loopAccesses_fuel_ge hent _ hpar_cnt cur hpar_lt
        have hls : loopSteps m a cur (nodeParent a.preset m a cur) =
            loopSteps m a (nodeParent a.preset m a cur + 1) (nodeParent a.preset m a cur) :=
          loopSteps_fuel_ge hent _ hpar_cnt cur hpar_lt
        refine ⟨f, (evs9 ++ [e.mkEvent i14 s9]) ++ evsRest, hw, ?_, ?_, hf_mem, hf_ret, ?_, ?_, ?_⟩
        · simpa [walkGasLimit, hpar_none, hpp, hfuel_walk] using hf_x0
        · intro limit hlim
          simp only [walkGasLimit, hpar_none, hpp, ↓reduceIte, hfuel_walk] at hlim
          exact hf_x1 limit hlim
        · rw [List.flatMap_append, List.flatMap_append, hseg9_acc, hacc_rest]
          have h14_acc : [e.mkEvent i14 s9].flatMap Event.accesses = [] := by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEv, i14, dataAccesses]
          rw [h14_acc, List.append_nil]
          simp only [loopAccesses, hpar_none, hpp, ↓reduceIte, hla, List.cons_append, List.nil_append]
        · simp only [evs9, List.length_append, List.length_cons, List.length_nil, hlen_rest, loopSteps,
            hpar_none, hpp, ↓reduceIte, hls]
        · intro ev hev
          rw [List.mem_append, List.mem_append] at hev
          rcases hev with (h9 | h14m) | hr
          · exact hseg9_low ev h9
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h14m
            subst h14m; rw [hmk]; exact ⟨hs9_sp, rfl⟩
          · exact hlow_rest ev hr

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
      (∀ limit, expectedResult m a = .ok limit → f.readReg64 (argReg 1) = BitVec.ofNat 64 limit) ∧
      Returned e f := by
  obtain ⟨_, hv, hp, hprog, htb, hmk, hent0⟩ := hvar
  rw [variantWords_eq hv hp] at hprog htb
  have hload := hadm.loaded
  have hrun := hadm.running
  have hmem_read : ∀ p, e.state.mem.read8 p = m p := hadm.memory
  have hpc0 : e.state.pc = e.base := by
    have := hadm.pc; rw [hent0, BitVec.add_zero] at this; exact this
  have harg0 : e.state.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argReg, argsList, GetMaxPayloadGasLimit.argsList] using
      hadm.argRegs 0 (by simp [argsList, GetMaxPayloadGasLimit.argsList])
  have harg1 : e.state.readReg64 (.gpr 1#5) = addr a.node := by
    simpa [argReg, argsList, GetMaxPayloadGasLimit.argsList] using
      hadm.argRegs 1 (by simp [argsList, GetMaxPayloadGasLimit.argsList])
  have hfit_s : Fits a.store STORE_FIXED := hent.2.1
  have hfit_b : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) := hent.2.2.2.2.1
  have hnode_lt : a.node < blocksCount m a := hent.2.2.2.2.2.1
  have hbo_lt := blocksPartOffset_lt m a
  have hbo_fit : Fits (a.store + STORE_BLOCKS_OFFSET) 8 := fits_bo hfit_s
  have hcan_bo : e.state.mem.canRead (addr (a.store + STORE_BLOCKS_OFFSET)) 8 = true :=
    canRead_store_field hadm hfit_s (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega) hbo_fit
  have hbo_add_lt : a.store + 0x108 < 2 ^ 64 := by
    unfold Fits STORE_BLOCKS_OFFSET at hbo_fit; omega
  have hadd_bo : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
    simpa [STORE_BLOCKS_OFFSET] using addr_add_nat a.store 0x108 hbo_add_lt
  have hgl_fit : Fits (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT) 8 :=
    fits_node_field hfit_b hnode_lt (by unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide)
  have hcan_gl : e.state.mem.canRead (addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT)) 8 = true :=
    canRead_node_field hadm hfit_b hnode_lt (by unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide) hgl_fit
  have hgl_add_lt : blockNodeAddr a.preset m a a.node + 0x118 < 2 ^ 64 := by
    unfold Fits BLOCK_NODE_GAS_LIMIT at hgl_fit; omega
  have hadd_gl : addr (blockNodeAddr a.preset m a a.node) + 0x118#64 =
      addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT) := by
    simpa [BLOCK_NODE_GAS_LIMIT] using addr_add_nat (blockNodeAddr a.preset m a a.node) 0x118 hgl_add_lt
  have hfetch_k : ∀ (st : Arm64.State) (n : Fin 30),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * n.val) →
      e.prog.fetchMem st.mem st.pc = some (instrAt a.preset n) := by
    intro st n hm hp
    rw [hm, hp, hprog]
    have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
      (by rw [← hprog]; exact hload) ⟨n.val, by rw [presetWords_size]; exact n.isLt⟩
    rw [hf, decode_presetWord a.preset n]
  -- Word 0: ldr x16, [x0, #0x108]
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
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_x16_val : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (blocksPartOffset m a) := by
    rw [hs1_x16]; simpa [blocksPartOffset] using read64_eq_u64At_bv e.state.mem m hmem_read _
  -- Word 1: add x16, x0, x16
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
  have hs2_x16_val : s2.readReg64 (.gpr 16#5) = addr a.store + BitVec.ofNat 64 (blocksPartOffset m a) := by
    rw [hs2_x16, hs1_regs _ (by decide), harg0, hs1_x16_val]
  -- Word 2: mov x17, #blockNodeSize
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some (i2 a.preset) := hfetch_k s2 ⟨2, by decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst (i2 a.preset) s2 := ⟨_, rfl⟩
  have hst2 := step_movz e.prog (i2 a.preset) s2 17#5 (BitVec.ofNat 16 (blockNodeSize a.preset)) rfl (by decide)
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x17, hs3_regs⟩ := hst2
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x17_val : s3.readReg64 (.gpr 17#5) = BitVec.ofNat 64 (blockNodeSize a.preset) := by
    rw [hs3_x17]; cases a.preset <;> decide
  -- Word 3: madd x2, x1, x17, x16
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
    rw [hs4_x2, hs3_regs _ (by decide), hs2_x16_val,
        hs3_regs _ (by decide), hs2_regs _ (by decide), hs1_regs _ (by decide), harg1, hs3_x17_val]
    exact nodePtr_eq hfit_s hfit_b hbo_lt hnode_lt
  -- Word 4: ldr x3, [x2, #0x118]
  let bid := nodeGasLimit a.preset m a a.node
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := hfetch_k s4 ⟨4, by decide⟩ hs4_mem hs4_pc
  have hea4 : s4.readReg64 (.gpr 2#5) + 0x118#64 =
      addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT) := by
    rw [hs4_x2_val, hadd_gl]
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hst4 := step_ldr e.prog i4 s4 3#5 2#5 0x118#64
    (addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT)) rfl (by decide) hea4 (hs4_mem ▸ hcan_gl)
  rw [← hs5_eq] at hst4
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x3, hs5_regs⟩ := hst4
  have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
  have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by
    rw [hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_regs _ (by decide),
        hs2_regs _ (by decide), hs1_regs _ (by decide), harg0]
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr (blockNodeAddr a.preset m a a.node) := by
    rw [hs5_regs _ (by decide), hs4_x2_val]
  have hs5_x3_val : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 bid := by
    rw [hs5_x3, hs4_mem]
    simpa [bid, nodeGasLimit] using read64_eq_u64At_bv e.state.mem m hmem_read _
  have hs5_cs_hi : ∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    change s5.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (argReg k)
    rw [hs5_regs _ (mem_calleeSaved_ne_3 ⟨hk1, hk2⟩),
        hs4_regs _ (mem_calleeSaved_ne_2 ⟨hk1, hk2⟩),
        hs3_regs _ (mem_calleeSaved_ne_17 ⟨hk1, hk2⟩),
        hs2_regs _ (mem_calleeSaved_ne_16 ⟨hk1, hk2⟩),
        hs1_regs _ (mem_calleeSaved_ne_16 ⟨hk1, hk2⟩)]
    rfl
  have hs5_cs_18 : s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    change s5.readReg64 (.gpr 18#5) = e.state.readReg64 (argReg 18)
    rw [hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_regs _ (by decide),
        hs2_regs _ (by decide), hs1_regs _ (by decide)]
    rfl
  have hs5_x30 : s5.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [hs5_regs _ (by decide), hs4_regs _ (by decide), hs3_regs _ (by decide),
        hs2_regs _ (by decide), hs1_regs _ (by decide)]
  obtain ⟨f, evsLoop, hwLoop, hf_x0, hf_x1, hf_mem, hf_ret, hacc_loop, hlen_loop, hlow_loop⟩ :=
    eval_loop e m a hent hprog hmk hload hadm a.node hnode_lt s5 bid
      (nodeGasLimit_lt a.preset m a a.node)
      hs5_run hs5_mem hs5_pc hs5_sp hs5_x0 hs5_x2 hs5_x3_val hs5_cs_hi hs5_cs_18 hs5_x30
  let evs0 : List Event :=
    [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent (i2 a.preset) s2,
     e.mkEvent i3 s3, e.mkEvent i4 s4]
  have hseg0 : DSeg e.prog e.mkEvent e.state s5 evs0 :=
    .step hrun hf0 rfl rfl hs1_eq (.step hs1_run hf1 rfl rfl hs2_eq (.step hs2_run hf2 rfl rfl hs3_eq (.step hs3_run hf3 rfl rfl hs4_eq (.step hs4_run hf4 rfl rfl hs5_eq (.nil s5)))))
  have hseg0_acc : evs0.flatMap Event.accesses =
      [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
       ⟨false, addr (blockNodeAddr a.preset m a a.node + BLOCK_NODE_GAS_LIMIT), 8⟩] := by
    simp only [evs0, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      hmk, mkEv, i0, i1, i2, i3, i4, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hea0, hea4]
    rfl
  have hw := hseg0.toDWalk hwLoop
  have hacc_all : (evs0 ++ evsLoop).flatMap Event.accesses = expectedAccesses m a := by
    rw [List.flatMap_append, hseg0_acc, hacc_loop]; rfl
  have hlen_all : (evs0 ++ evsLoop).length = expectedSteps m a := by
    simp only [evs0, List.length_append, List.length_cons, List.length_nil, hlen_loop, expectedSteps]
  have hlow_all : ∀ ev ∈ (evs0 ++ evsLoop), ev.low = e.state.sp ∧ ev.target = none := by
    intro ev hev
    dsimp only [evs0] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl) | hev
    · rw [hmk]; exact ⟨rfl, rfl⟩
    · rw [hmk]; exact ⟨hs1_sp, rfl⟩
    · rw [hmk]; exact ⟨hs2_sp, rfl⟩
    · rw [hmk]; exact ⟨hs3_sp, rfl⟩
    · rw [hmk]; exact ⟨hs4_sp, rfl⟩
    · exact hlow_loop ev hev
  have h_all_false : ∀ acc ∈ (evs0 ++ evsLoop).flatMap Event.accesses, acc.write = false := by
    intro acc hacc
    rw [hacc_all] at hacc
    exact expectedAccesses_writes_false m a hacc
  have hwrites_nil : dataBytes e true (evs0 ++ evsLoop) = [] :=
    dataBytes_true_nil_of_all e (evs0 ++ evsLoop) h_all_false
  have hstack_zero : stackUse e (evs0 ++ evsLoop) = 0 :=
    stackUse_eq_zero_of_sp e (evs0 ++ evsLoop) (fun ev hev => (hlow_all ev hev).1)
  have hcalls_nil : calls e (evs0 ++ evsLoop) = [] :=
    calls_eq_nil_of_all e (evs0 ++ evsLoop) (fun ev hev => (hlow_all ev hev).2)
  have hrd : dataBytes e false (evs0 ++ evsLoop) =
      ((expectedAccesses m a).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    rw [dataBytes_false_of_all e _ h_all_false, hacc_all]
  have hreads_spec : ∀ p, p ∈ dataBytes e false (evs0 ++ evsLoop) → spec.readable m a p := by
    intro p hp
    rw [hrd] at hp
    have hsub : p ∈ (expectedAccesses m a).flatMap DataAccess.addresses := (List.mem_filter.mp hp).1
    have hin_bo : ∀ q ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
        spec.readable m a q := fun q hq => by
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      refine Or.inl ?_
      have hlt : a.store + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
        unfold Fits at hbo_fit; unfold STORE_BLOCKS_OFFSET at hbo_fit ⊢; omega
      have hfit_j : STORE_BLOCKS_OFFSET + j < STORE_FIXED := by
        unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega
      have hin := within_of_add hfit_s hfit_j
      rw [addr_add_nat a.store _ (by unfold Fits at hfit_s; omega), ← Nat.add_assoc] at hin
      rw [addr_add_nat (a.store + STORE_BLOCKS_OFFSET) j hlt]
      exact hin
    have hin_node_field : ∀ idx, idx < blocksCount m a → ∀ off, off + 8 ≤ blockNodeSize a.preset →
        ∀ q ∈ DataAccess.addresses ⟨false, addr (blockNodeAddr a.preset m a idx + off), 8⟩,
        spec.readable m a q := fun idx hidx off hoff q hq => by
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      refine Or.inr ?_
      have hlt_blk : idx * blockNodeSize a.preset + (off + j) <
          blocksCount m a * blockNodeSize a.preset := by
        have h1 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
          Nat.mul_le_mul_right _ hidx
        have h2 : idx * blockNodeSize a.preset + blockNodeSize a.preset =
            (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        omega
      have hlt_q : blockNodeAddr a.preset m a idx + off + j < 2 ^ 64 :=
        calc blockNodeAddr a.preset m a idx + off + j
            = blocksBase m a + (idx * blockNodeSize a.preset + (off + j)) := by
              unfold blockNodeAddr; omega
          _ < blocksBase m a + blocksCount m a * blockNodeSize a.preset := Nat.add_lt_add_left hlt_blk _
          _ ≤ 2 ^ 64 := hfit_b
      have hin := within_of_add hfit_b hlt_blk
      rw [addr_add_nat (blocksBase m a) _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_blk _) hfit_b)] at hin
      rw [addr_add_nat (blockNodeAddr a.preset m a idx + off) j hlt_q]
      unfold Within at hin ⊢
      have heq : blocksBase m a + (idx * blockNodeSize a.preset + (off + j)) =
          blockNodeAddr a.preset m a idx + off + j := by unfold blockNodeAddr; omega
      rwa [← heq]
    have hin_loop : ∀ cur, cur < blocksCount m a → ∀ fuel, cur < fuel →
        ∀ q ∈ (loopAccesses m a fuel cur).flatMap DataAccess.addresses, spec.readable m a q := by
      intro cur
      induction cur using Nat.strongRecOn with
      | ind cur ihc =>
        intro hcur fuel hfuel q hq
        cases fuel with
        | zero => omega
        | succ k =>
          unfold loopAccesses at hq
          rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
          rw [List.mem_append] at hq
          rcases hq with hpar | hrest
          · exact hin_node_field cur hcur BLOCK_NODE_PARENT
              (by unfold BLOCK_NODE_PARENT; cases a.preset <;> decide) q hpar
          · by_cases hpar_none : nodeParent a.preset m a cur = NODE_NONE
            · simp [hpar_none] at hrest
            · simp only [hpar_none, ↓reduceIte, List.flatMap_append, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.mem_append] at hrest
              have hpar_lt := hent.2.2.2.2.2.2 cur hcur hpar_none
              have hpar_cnt := Nat.lt_trans hpar_lt hcur
              rcases hrest with (hpp_mem | hbo_mem) | htail
              · exact hin_node_field cur hcur BLOCK_NODE_PARENT_PAYLOAD
                  (by unfold BLOCK_NODE_PARENT_PAYLOAD; cases a.preset <;> decide) q hpp_mem
              · exact hin_bo q hbo_mem
              · by_cases hpp : nodeParentPayload a.preset m a cur = PAYLOAD_STATUS_FULL
                · simp only [hpp, ↓reduceIte, List.flatMap_append, List.flatMap_cons,
                    List.flatMap_nil, List.append_nil, List.mem_append] at htail
                  rcases htail with hver_mem | hgl_mem
                  · exact hin_node_field _ hpar_cnt BLOCK_NODE_PAYLOAD_VERIFIED
                      (by unfold BLOCK_NODE_PAYLOAD_VERIFIED; cases a.preset <;> decide) q hver_mem
                  · by_cases hv : nodePayloadVerified a.preset m a (nodeParent a.preset m a cur) = 0
                    · simp [hv] at hgl_mem
                    · simp only [hv, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hgl_mem
                      exact hin_node_field _ hpar_cnt BLOCK_NODE_GAS_LIMIT
                        (by unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide) q hgl_mem
                · simp only [hpp, ↓reduceIte] at htail
                  exact ihc _ hpar_lt hpar_cnt k (by omega) q htail
    unfold expectedAccesses at hsub
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsub
    simp only [List.mem_append] at hsub
    rcases hsub with (hbo_mem | hgl_mem) | hloop_mem
    · exact hin_bo p hbo_mem
    · exact hin_node_field a.node hnode_lt BLOCK_NODE_GAS_LIMIT
        (by unfold BLOCK_NODE_GAS_LIMIT; cases a.preset <;> decide) p hgl_mem
    · exact hin_loop a.node hnode_lt (a.node + 1) (Nat.lt_succ_self _) p hloop_mem
  have hok_x1 : ∀ limit, expectedResult m a = .ok limit → f.readReg64 (argReg 1) = BitVec.ofNat 64 limit := by
    intro limit hlim
    dsimp only [expectedResult] at hlim
    rw [show bid = nodeGasLimit a.preset m a a.node from rfl] at hf_x1
    exact hf_x1 limit hlim
  refine ⟨f, evs0 ++ evsLoop, hw, hacc_all, hlen_all, hlow_all, ?_, hok_x1, hf_ret⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    change f.mem.read8 p = m p
    rw [hf_mem]; exact hadm.memory p
  · change (f.readReg64 (argReg 0)).toNat = expectedStatus m a
    unfold expectedStatus expectedResult
    rw [show bid = nodeGasLimit a.preset m a a.node from rfl] at hf_x0
    generalize walkGasLimit m a (nodeGasLimit a.preset m a a.node) (a.node + 1) a.node = res at hf_x0 ⊢
    cases res <;> exact hf_x0
  · intro p hp
    change p ∈ dataBytes e true (evs0 ++ evsLoop) at hp
    rw [hwrites_nil] at hp; cases hp
  · intro p hp
    exact Or.inl (hreads_spec p hp)
  · intro p _ _ _
    change f.mem.read8 p = m p
    rw [hf_mem]; exact hadm.memory p
  · intro _ p _
    change f.mem.read8 p = m p
    rw [hf_mem]; exact hadm.memory p
  · intro _; rfl
  · intro c hc
    change c ∈ calls e (evs0 ++ evsLoop) at hc
    rw [hcalls_nil] at hc; cases hc
  · change stackUse e (evs0 ++ evsLoop) ≤ spec.stackBound .arm64 m a
    rw [hstack_zero]; exact Nat.zero_le _
  · change (evs0 ++ evsLoop).length ≤ stepBound m a
    rw [hlen_all]; exact expectedSteps_le m a hent
  · rfl

/-! ### Top-Level Theorems (`equal`, `return_limit`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm⟩, hvar⟩
  obtain ⟨f, evs, hw, _, _, _, hguar, _, hret⟩ := eval_fn e m a hent hvar hadm
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem return_limit :
    ∀ e m a f run limit, spec.entry m a → machine.admissible e m a →
      machine.exec e f run → expectedResult m a = .ok limit →
      f.readReg64 (argReg 1) = BitVec.ofNat 64 limit := by
  intro e m a f run limit hent ⟨⟨_, hadm⟩, hvar⟩ hexec hok
  obtain ⟨f0, evs0, hw0, _, _, _, _, hlim0, _⟩ := eval_fn e m a hent hvar hadm
  rcases hexec with ⟨evs', hw', _⟩
  obtain ⟨rfl, _⟩ := DWalk.unique hw' hw0
  exact hlim0 limit hok

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_, hadm1⟩, hvar1⟩ ⟨⟨_, hadm2⟩, hvar2⟩
    hsame hpub hex1 hex2
  change Env at e₁ e₂
  have hfilt_eq := pubFilter_eq hsame
  rcases hex1 with ⟨evs₁, hw₁, hr₁⟩
  rcases hex2 with ⟨evs₂, hw₂, hr₂⟩
  obtain ⟨f1', evs1', hw1', hacc1, hlen1, hlow1, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hvar1 hadm1
  obtain ⟨f2', evs2', hw2', hacc2, hlen2, hlow2, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hvar2 hadm2
  have hcu1 := DWalk.unique hw₁ hw1'
  have hcu2 := DWalk.unique hw₂ hw2'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hpub p hp id
  have hacc_eq := expectedAccesses_congr hent1 hagree
  have hst_eq := expectedSteps_congr hent1 hagree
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
  · rw [hcu1.2, hcu2.2, hlen1, hlen2, hst_eq]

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
  nvMem2.write64 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) (BitVec.ofNat 64 NODE_NONE)

private def nvMem : Arm64.Memory :=
  nvMem3.write64 (addr (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)) 30000000#64

private theorem nvLoad : nvProg.CodeLoaded nvMem := by
  have hcm := mkCodeMem_codeLoaded nvBase words0 (by decide) (by decide)
  have hlen : nvProg.code.length = 4 * words0.size := by decide
  have hcode0 : nvProg.CodeLoaded nvMem0 := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hsz : words0.size = 30 := by decide
    have hi120 : i < 120 := by omega
    have hsub : (nvProg.base + BitVec.ofNat 64 i).toNat = nvBase.toNat + i := by
      change (0x10000#64 + BitVec.ofNat 64 i).toNat = 0x10000 + i
      have hb0 : (0x10000#64 : BitVec 64).toNat = 0x10000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x10000 + i < 2 ^ 64)]
    have hcond : nvBase.toNat ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < nvBase.toNat + nvProg.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi120 _⟩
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
    have hsz : words0.size = 30 := by decide
    have hi120 : i < 120 := by rw [hlen, hsz] at hi; exact hi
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
    (by unfold nvStore STORE_BLOCKS_OFFSET; decide) (by unfold Fits STORE_BLOCKS_OFFSET; decide) hcode0
  have h2 := hwrite (nvStore + STORE_BLOCKS_COUNT) 1#64 nvMem1
    (by unfold nvStore STORE_BLOCKS_COUNT; decide) (by unfold Fits STORE_BLOCKS_COUNT; decide) h1
  have h3 := hwrite (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) (BitVec.ofNat 64 NODE_NONE) nvMem2
    (by unfold nvStore STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide)
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) h2
  exact hwrite (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 30000000#64 nvMem3
    (by unfold nvStore STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide)
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) h3

private theorem nvBo : blocksPartOffset (fun p => nvMem.read8 p) nvArgs = STORE_FIXED := by
  unfold blocksPartOffset nvArgs
  have hcongr : ∀ j < 8, nvMem.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have hadd_lt : nvStore + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
      unfold nvStore STORE_BLOCKS_OFFSET; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_BLOCKS_COUNT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have heq4 : nvMem.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem3.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) 30000000#64 _ h4
    have heq3 : nvMem3.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem2.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem2 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) (BitVec.ofNat 64 NODE_NONE) _ h3
    have heq2 : nvMem2.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem1.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem1 (nvStore + STORE_BLOCKS_COUNT)
        (by unfold Fits STORE_BLOCKS_COUNT; decide) 1#64 _ h2
    exact heq4.trans (heq3.trans heq2)
  dsimp only [nvArgs]; rw [u64At_congr hcongr]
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
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_COUNT at hadd_lt; exact hadd_lt)]; omega
    have h3 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_COUNT at hadd_lt; exact hadd_lt)]; omega
    have heq4 : nvMem.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem3.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) 30000000#64 _ h4
    have heq3 : nvMem3.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem2.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      read8_write64_outside nvMem2 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) (BitVec.ofNat 64 NODE_NONE) _ h3
    exact heq4.trans heq3
  dsimp only [nvArgs]; rw [u64At_congr hcongr]
  change u64At (fun p => (nvMem1.write64 (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64).read8 p)
    (nvStore + STORE_BLOCKS_COUNT) = 1
  rw [readLE_write64 nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Fits STORE_BLOCKS_COUNT; decide)]
  decide

private theorem nvPar0 : nodeParent .mainnet (fun p => nvMem.read8 p) nvArgs 0 = NODE_NONE := by
  unfold nodeParent blockNodeAddr blocksBase nvArgs
  have hbo' : blocksPartOffset (fun p => nvMem.read8 p) nvArgs = STORE_FIXED := nvBo
  dsimp only [nvArgs] at hbo'
  rw [hbo', Nat.zero_mul, Nat.add_zero]
  have hcongr : ∀ j < 8, nvMem.read8 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) =
      nvMem3.read8 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) := by
    intro j hj
    have hadd_lt : nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j < 2 ^ 64 := by
      unfold nvStore STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT) 8
        (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT + j)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT BLOCK_NODE_PARENT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT at hadd_lt; exact hadd_lt)]
      omega
    exact read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_GAS_LIMIT)
      (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_GAS_LIMIT; decide) 30000000#64 _ h4
  dsimp only [nvArgs]; rw [u64At_congr hcongr]
  change u64At (fun p => (nvMem2.write64 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) (BitVec.ofNat 64 NODE_NONE)).read8 p)
    (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) = NODE_NONE
  rw [readLE_write64 nvMem2 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) (BitVec.ofNat 64 NODE_NONE)
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide)]
  unfold NODE_NONE; decide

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
  have hv : ⟨none, .mainnet, some .gloas, 0⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .mainnet, some .gloas, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩
  have hlen : nvProg.code.length = 4 * words0.size := by decide
  refine ⟨e, fun p => nvMem.read8 p, nvArgs, ?_, ⟨⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; unfold STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; exact Nat.le_refl _,
      by unfold blocksBase; rw [nvBo, nvBc]; unfold Fits blockNodeSize STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBc]; decide,
      fun i hi hne => by
        rw [nvBc] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        dsimp only [nvArgs] at hne
        exact absurd nvPar0 hne⟩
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
            simp [e, s, regs1, regs0, argReg, argsList, GetMaxPayloadGasLimit.argsList,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          dsimp only [argsList, GetMaxPayloadGasLimit.argsList] at hx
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
            have hsz : words0.size = 30 := by decide
            rw [hsz]
            unfold nvStore STORE_FIXED CONFIG_SIZE at hp_range
            dsimp only [blockNodeSize] at hp_range; omega
          have hcell0 : nvMem0.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [nvMem0]
            simp only [hnot_code, ↓reduceIte, hp_range, and_self]
          have hperm : nvMem.perm p = some Perm.ro := by
            unfold nvMem nvMem3 nvMem2 nvMem1
            rw [perm_write64, perm_write64, perm_write64, perm_write64]
            dsimp only [Arm64.Memory.perm]; rw [hcell0]; rfl
          have hnlf : nvMem.isLazyFree p = false := by
            unfold nvMem nvMem3 nvMem2 nvMem1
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

end Lantern.ARM64.lantern_get_max_payload_gas_limit
