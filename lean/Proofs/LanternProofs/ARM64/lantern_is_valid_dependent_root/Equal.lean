import LanternReference.IsValidDependentRoot
import LanternModels.ARM64.lantern_is_valid_dependent_rootImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_valid_dependent_root` on ARM64 (`Armv8.0-A`, AAPCS64)
across `fulu` and `gloas` and both presets (`mainnet`, `minimal`), covering
all 7 guarantee groups of `ARCHITECTURE.md` §8.
-/
namespace Lantern.ARM64.lantern_is_valid_dependent_root

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_valid_dependent_root
open Lantern.Reference
open Lantern.Reference.IsValidDependentRoot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsValidDependentRoot.spec
abbrev argsList := Lantern.Reference.IsValidDependentRoot.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 * blocksCount m a + 8

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, none⟩

/-! ### Instructions & Variant Dispatch -/

private def i0  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 3#5) .LSL 0
private def i1  : Arm64.Instr := .bCond .EQ 0x40#64
private def i2  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x108#64)
private def i3  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x110#64)
private def i4  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 4#5) .LSL 0
private def i5  : Arm64.Instr := .cbz .W64 false (.gpr 5#5) 0x28#64
private def i6  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x50#64)
private def i7  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 1#5) .LSL 0
private def i8  : Arm64.Instr := .bCond .NE 0x10#64
private def i9  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 4#5) 0x40#64)
private def i10 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 2#5) .LSL 0
private def i11 : Arm64.Instr := .bCond .HI 0x18#64
private def i12 (p : Preset) : Arm64.Instr :=
  .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) (BitVec.ofNat 12 (blockNodeSize p)) false
private def i13 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 5#5) (.gpr 5#5) 1#12 false
private def i14 : Arm64.Instr := .b 0xffffffffffffffdc#64
private def i15 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i16 : Arm64.Instr := .ret (.gpr 30#5)
private def i17 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0
private def i18 : Arm64.Instr := .ret (.gpr 30#5)

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def variantWords : Variant → Array (BitVec 32)
  | ⟨_, .mainnet, _, _⟩ => words0
  | ⟨_, .minimal, _, _⟩ => words1

private theorem presetWords_size (p : Preset) : (presetWords p).size = 19 := by
  cases p <;> decide

private theorem variantWords_eq {v : Variant} (hv : v ∈ variants) (hp : v.preset = p) :
    variantWords v = presetWords p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases hp <;> rfl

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
private theorem dec2_w0  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3_w0  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4_w0  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5_w0  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6_w0  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7_w0  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8_w0  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9_w0  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10_w0 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11_w0 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec12_w0 : Arm64.decode words0[12] = some (i12 .mainnet) := by decide
private theorem dec13_w0 : Arm64.decode words0[13] = some i13 := by decide
private theorem dec14_w0 : Arm64.decode words0[14] = some i14 := by decide
private theorem dec15_w0 : Arm64.decode words0[15] = some i15 := by decide
private theorem dec16_w0 : Arm64.decode words0[16] = some i16 := by decide
private theorem dec17_w0 : Arm64.decode words0[17] = some i17 := by decide
private theorem dec18_w0 : Arm64.decode words0[18] = some i18 := by decide

private theorem dec0_w1  : Arm64.decode words1[0]  = some i0  := by decide
private theorem dec1_w1  : Arm64.decode words1[1]  = some i1  := by decide
private theorem dec2_w1  : Arm64.decode words1[2]  = some i2  := by decide
private theorem dec3_w1  : Arm64.decode words1[3]  = some i3  := by decide
private theorem dec4_w1  : Arm64.decode words1[4]  = some i4  := by decide
private theorem dec5_w1  : Arm64.decode words1[5]  = some i5  := by decide
private theorem dec6_w1  : Arm64.decode words1[6]  = some i6  := by decide
private theorem dec7_w1  : Arm64.decode words1[7]  = some i7  := by decide
private theorem dec8_w1  : Arm64.decode words1[8]  = some i8  := by decide
private theorem dec9_w1  : Arm64.decode words1[9]  = some i9  := by decide
private theorem dec10_w1 : Arm64.decode words1[10] = some i10 := by decide
private theorem dec11_w1 : Arm64.decode words1[11] = some i11 := by decide
private theorem dec12_w1 : Arm64.decode words1[12] = some (i12 .minimal) := by decide
private theorem dec13_w1 : Arm64.decode words1[13] = some i13 := by decide
private theorem dec14_w1 : Arm64.decode words1[14] = some i14 := by decide
private theorem dec15_w1 : Arm64.decode words1[15] = some i15 := by decide
private theorem dec16_w1 : Arm64.decode words1[16] = some i16 := by decide
private theorem dec17_w1 : Arm64.decode words1[17] = some i17 := by decide
private theorem dec18_w1 : Arm64.decode words1[18] = some i18 := by decide

private def instrAt (p : Preset) : Fin 19 → Arm64.Instr
  | ⟨0, _⟩ => i0 | ⟨1, _⟩ => i1 | ⟨2, _⟩ => i2 | ⟨3, _⟩ => i3 | ⟨4, _⟩ => i4
  | ⟨5, _⟩ => i5 | ⟨6, _⟩ => i6 | ⟨7, _⟩ => i7 | ⟨8, _⟩ => i8 | ⟨9, _⟩ => i9
  | ⟨10, _⟩ => i10 | ⟨11, _⟩ => i11 | ⟨12, _⟩ => i12 p | ⟨13, _⟩ => i13
  | ⟨14, _⟩ => i14 | ⟨15, _⟩ => i15 | ⟨16, _⟩ => i16 | ⟨17, _⟩ => i17 | ⟨18, _⟩ => i18 | ⟨n + 19, h⟩ => absurd h (by omega)

private theorem decode_presetWord (p : Preset) (k : Fin 19) :
    Arm64.decode ((presetWords p)[k.val]'(by rw [presetWords_size]; exact k.isLt)) = some (instrAt p k) := by
  cases p
  · rcases k with ⟨k, hk⟩
    rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · rcases k with ⟨k, hk⟩
    rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem step_sub_imm1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i13 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 5#5) - 1#64 ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i13 s =
      (s.writeReg64 (.gpr 5#5) (AddWithCarry64 (s.readReg64 (.gpr 5#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).1).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i13 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  have hsub : (AddWithCarry64 (s.readReg64 (.gpr 5#5)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).1 =
      s.readReg64 (.gpr 5#5) - 1#64 := by
    unfold AddWithCarry64
    dsimp only
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    have hx := (s.readReg64 (.gpr 5#5)).isLt
    have h1 : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
    rw [h1]; simp only [↓reduceIte]
    change ((1#65 + ((~~~(1#64)).setWidth 65 + (s.readReg64 (.gpr 5#5)).setWidth 65)).setWidth 64).toNat =
      (s.readReg64 (.gpr 5#5) - 1#64).toNat
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide), hsub]

private theorem step_bCond (prog : Arm64.Program) (ins : Arm64.Instr) (c : CondCode) (off : BitVec 64)
    (s : Arm64.State) (hins : ins = .bCond c off) :
    let s' := prog.evalInst ins s
    s'.pc = (if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.bCond c off) s =
      if ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl
  rw [heval]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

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
  unfold Fits STORE_FIXED CONFIG_SIZE at h
  unfold Fits STORE_BLOCKS_OFFSET; omega

private theorem fits_bc {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_BLOCKS_COUNT) 8 := by
  unfold Fits STORE_FIXED CONFIG_SIZE at h
  unfold Fits STORE_BLOCKS_COUNT; omega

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

private theorem canRead_store_field {m : Lantern.Reference.Memory} {a : Args} {e : Env}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hstore : Fits a.store STORE_FIXED)
    {off : Nat} (hfit : Fits (a.store + off) 8) (hoff : off + 8 ≤ STORE_FIXED) :
    e.state.mem.canRead (addr (a.store + off)) 8 = true := by
  apply canRead_within hadm hfit
  intro j hj
  refine Or.inl ?_
  change Within a.store STORE_FIXED (addr (a.store + off + j))
  dsimp only [Within, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstore; omega)]
  omega

private theorem canRead_node_field {m : Lantern.Reference.Memory} {a : Args} {e : Env}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfit_base : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    {idx off : Nat} (hidx : idx < blocksCount m a) (hoff : off + 8 ≤ blockNodeSize a.preset)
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

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (k : Nat) :
    mem.read64 (addr k) = BitVec.ofNat 64 (u64At m k) := by
  have hlt : u64At m k < 2 ^ 64 := by
    rw [← read64_toNat_eq_u64At mem m hm k]
    exact (mem.read64 (addr k)).isLt
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm k, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ### Expected Trace Shapes (`expectedAccesses`, `expectedSteps`) -/

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) :
    Nat → List DataAccess
  | 0 => []
  | k + 1 =>
      [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT), 8⟩] ++
      (if nodeParent a.preset m a idx == a.node then
         [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT), 8⟩] ++
         (if a.dependent_slot < nodeSlot a.preset m a idx then [] else loopAccesses m a (idx + 1) k)
       else loopAccesses m a (idx + 1) k)

private def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if a.node == a.head then []
  else
    [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
     ⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩] ++
    loopAccesses m a 0 (blocksCount m a)

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat → Nat
  | 0 => 3
  | k + 1 =>
      if nodeParent a.preset m a idx == a.node then
        if a.dependent_slot < nodeSlot a.preset m a idx then 9
        else 10 + loopSteps m a (idx + 1) k
      else 7 + loopSteps m a (idx + 1) k

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.node == a.head then 4
  else 5 + loopSteps m a 0 (blocksCount m a)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, loopSteps m a idx rem ≤ 10 * rem + 3
  | 0, _ => by simp [loopSteps]
  | k + 1, idx => by
    have ih := loopSteps_le m a k (idx + 1)
    unfold loopSteps
    split
    · split <;> omega
    · omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  split
  · omega
  · have h := loopSteps_le m a (blocksCount m a) 0; omega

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
    simp only [loopAccesses, List.mem_append] at h
    rcases h with h0 | hrest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0; subst h0; rfl
    · split at hrest
      · simp only [List.mem_append] at hrest
        rcases hrest with h1 | hrest2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1; rfl
        · split at hrest2
          · cases hrest2
          · exact loopAccesses_writes_false m a k (idx + 1) acc hrest2
      · exact loopAccesses_writes_false m a k (idx + 1) acc hrest

private theorem expectedAccesses_writes_false (m : Lantern.Reference.Memory) (a : Args)
    {acc : DataAccess} (h : acc ∈ expectedAccesses m a) : acc.write = false := by
  unfold expectedAccesses at h
  split at h
  · cases h
  · simp only [List.mem_append] at h
    rcases h with h0 | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
      rcases h0 with rfl | rfl <;> rfl
    · exact loopAccesses_writes_false m a (blocksCount m a) 0 acc h1

/-! ### Exit Blocks (`word 15` False Exit, `word 17` True Exit) -/

private theorem eval_ret_false (e : Env) (a : Args) (s : Arm64.State)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv) (hload : e.prog.CodeLoaded e.state.mem)
    (hrun : s.status = .Running) (hmem : s.mem = e.state.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 15)) (hsp : s.sp = e.state.sp)
    (hcs_hi : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hcs_18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = 0 ∧
      f.mem = e.state.mem ∧
      Returned e f ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hfetch_15 : e.prog.fetchMem s.mem s.pc = some i15 := by
    rw [hmem, hpc, hprog]
    have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
      (by rw [← hprog]; exact hload) ⟨15, by rw [presetWords_size]; decide⟩
    rw [hf, decode_presetWord a.preset ⟨15, by decide⟩]; rfl
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i15 s := ⟨_, rfl⟩
  have hst0 := step_movz e.prog i15 0#5 0#16 s rfl (by decide)
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
    rw [hs1_pc0, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hfetch_16 : e.prog.fetchMem s1.mem s1.pc = some i16 := by
    rw [hs1_mem, hs1_pc, hprog]
    have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
      (by rw [← hprog]; exact hload) ⟨16, by rw [presetWords_size]; decide⟩
    rw [hf, decode_presetWord a.preset ⟨16, by decide⟩]; rfl
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i16 s1 := ⟨_, rfl⟩
  have hst1 := step_ret e.prog i16 s1 rfl
  rw [← hf_eq] at hst1
  obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst1
  have hf_run : f.status = .Running := by rw [hf_run0, hs1_run]
  have hw : DWalk e.prog e.mkEvent 0 s f [e.mkEvent i15 s, e.mkEvent i16 s1] :=
    dwalk_flat_step_eq hrun hfetch_15 rfl rfl hs1_eq
      (by rw [hf_eq]; exact .last hs1_run hfetch_16 rfl (by rw [← hf_eq]; exact hf_run))
  refine ⟨f, [e.mkEvent i15 s, e.mkEvent i16 s1], hw, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
  · change (f.readReg64 (.gpr 0#5)).toNat = 0
    rw [hf_regs 0#5, hs1_x0]; decide
  · rw [hf_mem0, hs1_mem]
  · change f.pc = e.state.readReg64 (.gpr 30#5)
    rw [hf_pc0, hs1_regs 30#5 (by decide), hx30]
  · rw [hf_sp0, hs1_sp]
  · intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 0#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
      omega
    exact (hf_regs _).trans ((hs1_regs _ hne).trans (hcs_hi k hk1 hk2))
  · exact (hf_regs _).trans ((hs1_regs 18#5 (by decide)).trans hcs_18)
  · simp [hmk, mkEv, i15, i16, dataAccesses]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
    · exact ⟨hsp, rfl⟩
    · exact ⟨hs1_sp, rfl⟩

private theorem eval_ret_true (e : Env) (a : Args) (s : Arm64.State)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv) (hload : e.prog.CodeLoaded e.state.mem)
    (hrun : s.status = .Running) (hmem : s.mem = e.state.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 17)) (hsp : s.sp = e.state.sp)
    (hcs_hi : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hcs_18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = 1 ∧
      f.mem = e.state.mem ∧
      Returned e f ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  have hfetch_17 : e.prog.fetchMem s.mem s.pc = some i17 := by
    rw [hmem, hpc, hprog]
    have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
      (by rw [← hprog]; exact hload) ⟨17, by rw [presetWords_size]; decide⟩
    rw [hf, decode_presetWord a.preset ⟨17, by decide⟩]; rfl
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i17 s := ⟨_, rfl⟩
  have hst0 := step_movz e.prog i17 0#5 1#16 s rfl (by decide)
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
    rw [hs1_pc0, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hfetch_18 : e.prog.fetchMem s1.mem s1.pc = some i18 := by
    rw [hs1_mem, hs1_pc, hprog]
    have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
      (by rw [← hprog]; exact hload) ⟨18, by rw [presetWords_size]; decide⟩
    rw [hf, decode_presetWord a.preset ⟨18, by decide⟩]; rfl
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i18 s1 := ⟨_, rfl⟩
  have hst1 := step_ret e.prog i18 s1 rfl
  rw [← hf_eq] at hst1
  obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst1
  have hf_run : f.status = .Running := by rw [hf_run0, hs1_run]
  have hw : DWalk e.prog e.mkEvent 0 s f [e.mkEvent i17 s, e.mkEvent i18 s1] :=
    dwalk_flat_step_eq hrun hfetch_17 rfl rfl hs1_eq
      (by rw [hf_eq]; exact .last hs1_run hfetch_18 rfl (by rw [← hf_eq]; exact hf_run))
  refine ⟨f, [e.mkEvent i17 s, e.mkEvent i18 s1], hw, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
  · change (f.readReg64 (.gpr 0#5)).toNat = 1
    rw [hf_regs 0#5, hs1_x0]; decide
  · rw [hf_mem0, hs1_mem]
  · change f.pc = e.state.readReg64 (.gpr 30#5)
    rw [hf_pc0, hs1_regs 30#5 (by decide), hx30]
  · rw [hf_sp0, hs1_sp]
  · intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 0#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
      omega
    exact (hf_regs _).trans ((hs1_regs _ hne).trans (hcs_hi k hk1 hk2))
  · exact (hf_regs _).trans ((hs1_regs 18#5 (by decide)).trans hcs_18)
  · simp [hmk, mkEv, i17, i18, dataAccesses]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
    · exact ⟨hsp, rfl⟩
    · exact ⟨hs1_sp, rfl⟩

/-! ### Loop Evaluation (`word 5`) -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hmk : e.mkEvent = mkEv)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfit_base : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    (hnode_lt : a.node < 2 ^ 64) (hdep_lt : a.dependent_slot < 2 ^ 64) :
    ∀ (rem idx : Nat) (s : Arm64.State),
      idx + rem = blocksCount m a →
      s.status = .Running → s.mem = e.state.mem →
      s.pc = e.base + BitVec.ofNat 64 (4 * 5) → s.sp = e.state.sp →
      s.readReg64 (.gpr 1#5) = addr a.node →
      s.readReg64 (.gpr 2#5) = addr a.dependent_slot →
      s.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a idx) →
      s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 rem →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        (f.readReg64 (argReg 0)).toNat = (if hasChildAfter m a idx rem then 1 else 0) ∧
        f.mem = e.state.mem ∧
        Returned e f ∧
        evs.flatMap Event.accesses = loopAccesses m a idx rem ∧
        evs.length = loopSteps m a idx rem ∧
        (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none)
  | 0, idx, s, _, hrun, hmem, hpc, hsp, _, _, _, hx5, hcs_hi, hcs_18, hx30 => by
    have hload := hadm.loaded
    have hf5 : e.prog.fetchMem s.mem s.pc = some i5 := by
      rw [hmem, hpc, hprog]
      have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
        (by rw [← hprog]; exact hload) ⟨5, by rw [presetWords_size]; decide⟩
      rw [hf, decode_presetWord a.preset ⟨5, by decide⟩]; rfl
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i5 s := ⟨_, rfl⟩
    have hst5 := step_cbz e.prog i5 5#5 0x28#64 s rfl
    rw [← hs1_eq] at hst5
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst5
    have hcond : (s.readReg64 (.gpr 5#5) == 0#64) = true := by rw [hx5]; decide
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
      have hpc_ite : (if (s.readReg64 (.gpr 5#5) == 0#64) = true then s.pc + 0x28#64 else s.pc + 4#64) = s.pc + 0x28#64 := by rw [hcond]; rfl
      rw [hs1_pc0, hpc_ite, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    obtain ⟨f, evs_ret, hw_ret, hx0_ret, hf_mem, hret_f, hacc_ret, hlen_ret, hlow_ret⟩ :=
      eval_ret_false e a s1 hprog hmk hload hs1_run hs1_mem hs1_pc hs1_sp
        (fun k hk1 hk2 => (hs1_regs _).trans (hcs_hi k hk1 hk2))
        ((hs1_regs _).trans hcs_18) ((hs1_regs _).trans hx30)
    have hw : DWalk e.prog e.mkEvent 0 s f (e.mkEvent i5 s :: evs_ret) :=
      dwalk_flat_step_eq hrun hf5 rfl rfl hs1_eq hw_ret
    refine ⟨f, e.mkEvent i5 s :: evs_ret, hw, hx0_ret, hf_mem, hret_f, ?_, ?_, ?_⟩
    · simp [hmk, mkEv, i5, dataAccesses, hacc_ret, loopAccesses]
    · simp [hlen_ret, loopSteps]
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hev
      · rw [hmk]; exact ⟨hsp, rfl⟩
      · exact hlow_ret ev hev
  | k + 1, idx, s, hsum, hrun, hmem, hpc, hsp, hx1, hx2, hx4, hx5, hcs_hi, hcs_18, hx30 => by
    have hload := hadm.loaded
    have hmem_read : ∀ p, e.state.mem.read8 p = m p := hadm.memory
    have hcnt_lt := blocksCount_lt m a
    have hidx_lt : idx < blocksCount m a := by omega
    have hpar_fit : Fits (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT) 8 := by
      unfold Fits blockNodeAddr BLOCK_NODE_PARENT
      have hsz : 88 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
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
    have hpar_add_lt : blockNodeAddr a.preset m a idx + 0x50 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_PARENT at hpar_fit; omega
    have hsl_add_lt : blockNodeAddr a.preset m a idx + 0x40 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_SLOT at hsl_fit; omega
    have hadd_par : addr (blockNodeAddr a.preset m a idx) + 0x50#64 =
        addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT) := by
      simpa [BLOCK_NODE_PARENT] using addr_add_nat (blockNodeAddr a.preset m a idx) 0x50 hpar_add_lt
    have hadd_sl : addr (blockNodeAddr a.preset m a idx) + 0x40#64 =
        addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) := by
      simpa [BLOCK_NODE_SLOT] using addr_add_nat (blockNodeAddr a.preset m a idx) 0x40 hsl_add_lt
    have hcan_par : e.state.mem.canRead (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT)) 8 = true :=
      canRead_node_field hadm hfit_base hidx_lt
        (by unfold BLOCK_NODE_PARENT; cases a.preset <;> decide) hpar_fit
    have hcan_sl : e.state.mem.canRead (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)) 8 = true :=
      canRead_node_field hadm hfit_base hidx_lt
        (by unfold BLOCK_NODE_SLOT; cases a.preset <;> decide) hsl_fit
    have hfetch_k : ∀ (st : Arm64.State) (n : Fin 19),
        st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * n.val) →
        e.prog.fetchMem st.mem st.pc = some (instrAt a.preset n) := by
      intro st n hm hp
      rw [hm, hp, hprog]
      have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
        (by rw [← hprog]; exact hload) ⟨n.val, by rw [presetWords_size]; exact n.isLt⟩
      rw [hf, decode_presetWord a.preset n]
    -- word 5: cbz x5, +0x28 (not taken)
    have hf5 : e.prog.fetchMem s.mem s.pc = some i5 := hfetch_k s ⟨5, by decide⟩ hmem hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i5 s := ⟨_, rfl⟩
    have hst5 := step_cbz e.prog i5 5#5 0x28#64 s rfl
    rw [← hs1_eq] at hst5
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst5
    have hx5_ne : (s.readReg64 (.gpr 5#5) == 0#64) = false := by
      rw [hx5]
      apply beq_false_of_ne
      intro h0
      have h0' := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h0'
      change k + 1 = 0 at h0'
      omega
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      have hpc_ite : (if (s.readReg64 (.gpr 5#5) == 0#64) = true then s.pc + 0x28#64 else s.pc + 4#64) = s.pc + 4#64 := by simp [hx5_ne]
      rw [hs1_pc0, hpc_ite, hpc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.node := by rw [hs1_regs, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs1_regs, hx2]
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a idx) := by rw [hs1_regs, hx4]
    have hs1_x5 : s1.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs1_regs, hx5]
    -- word 6: ldr x6, [x4, #0x50]
    have hf6 : e.prog.fetchMem s1.mem s1.pc = some i6 := hfetch_k s1 ⟨6, by decide⟩ hs1_mem hs1_pc
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i6 s1 := ⟨_, rfl⟩
    have hst6 := step_ldr e.prog i6 s1 6#5 4#5 0x50#64
      (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT)) rfl (by decide)
      (by rw [hs1_x4, hadd_par]) (by rw [hs1_mem]; exact hcan_par)
    rw [← hs2_eq] at hst6
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x6_0, hs2_regs⟩ := hst6
    have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_x6 : s2.readReg64 (.gpr 6#5) = addr (nodeParent a.preset m a idx) := by
      rw [hs2_x6_0, hs1_mem]
      exact read64_eq_ofNat_u64At e.state.mem m hmem_read (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT)
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.node := by rw [hs2_regs 1#5 (by decide), hs1_x1]
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs2_regs 2#5 (by decide), hs1_x2]
    have hs2_x4 : s2.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a idx) := by rw [hs2_regs 4#5 (by decide), hs1_x4]
    have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs2_regs 5#5 (by decide), hs1_x5]
    have hev6_acc : (e.mkEvent i6 s1).accesses =
        [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT), 8⟩] := by
      rw [hmk]; simp only [mkEv, i6, dataAccesses_ldr, hs1_x4, hadd_par]
    -- word 7: cmp x6, x1
    have hf7 : e.prog.fetchMem s2.mem s2.pc = some i7 := hfetch_k s2 ⟨7, by decide⟩ hs2_mem hs2_pc
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i7 s2 := ⟨_, rfl⟩
    have hst7 := step_cmp_rr e.prog i7 s2 6#5 1#5 rfl
    rw [← hs3_eq] at hst7
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_z0, hs3_regs⟩ := hst7
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_z : s3.pstate.z = decide (nodeParent a.preset m a idx = a.node) := by
      rw [hs3_z0, hs2_x6, hs2_x1, decide_eq_decide]
      constructor
      · intro heq
        have h' := congrArg BitVec.toNat heq
        rw [addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (nodeParent_lt _ _ _ _), Nat.mod_eq_of_lt hnode_lt] at h'
        exact h'
      · intro heq; rw [heq]
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.node := by rw [hs3_regs, hs2_x1]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs3_regs, hs2_x2]
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a idx) := by rw [hs3_regs, hs2_x4]
    have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs3_regs, hs2_x5]
    have hs3_cs : (∀ j, 19 ≤ j → j ≤ 29 → s3.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
        s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s3.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      have hreg : ∀ g : BitVec 5, g ≠ 6#5 → s3.readReg64 (.gpr g) = s.readReg64 (.gpr g) := fun g hg => by
        rw [hs3_regs, hs2_regs g hg, hs1_regs]
      refine ⟨fun j hj1 hj2 => ?_,
        (hreg 18#5 (by decide)).trans hcs_18, (hreg 30#5 (by decide)).trans hx30⟩
      have hne : BitVec.ofNat 5 j ≠ 6#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 32)] at this
        omega
      exact (hreg _ hne).trans (hcs_hi j hj1 hj2)
    -- word 8: b.ne +0x10
    have hf8 : e.prog.fetchMem s3.mem s3.pc = some i8 := hfetch_k s3 ⟨8, by decide⟩ hs3_mem hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i8 s3 := ⟨_, rfl⟩
    have hst8 := step_bCond e.prog i8 .NE 0x10#64 s3 rfl
    rw [← hs4_eq] at hst8
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst8
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.node := by rw [hs4_regs, hs3_x1]
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs4_regs, hs3_x2]
    have hs4_x4 : s4.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a idx) := by rw [hs4_regs, hs3_x4]
    have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs4_regs, hs3_x5]
    have hs4_cs : (∀ j, 19 ≤ j → j ≤ 29 → s4.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
        s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s4.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
      ⟨fun j hj1 hj2 => (hs4_regs _).trans (hs3_cs.1 j hj1 hj2),
       (hs4_regs _).trans hs3_cs.2.1, (hs4_regs _).trans hs3_cs.2.2⟩
    by_cases hpar_eq : nodeParent a.preset m a idx = a.node
    · -- Parent matches: b.ne falls through to word 9
      have hz_t : s3.pstate.z = true := by rw [hs3_z]; simp [hpar_eq]
      have hcond_ne : ConditionHolds .NE s3.pstate = false := by simp [ConditionHolds, hz_t]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        have hpc_ite : (if ConditionHolds .NE s3.pstate then s3.pc + 0x10#64 else s3.pc + 4#64) = s3.pc + 4#64 := by simp [hcond_ne]
        rw [hs4_pc0, hpc_ite, hs3_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- word 9: ldr x6, [x4, #0x40]
      have hf9 : e.prog.fetchMem s4.mem s4.pc = some i9 := hfetch_k s4 ⟨9, by decide⟩ hs4_mem hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i9 s4 := ⟨_, rfl⟩
      have hst9 := step_ldr e.prog i9 s4 6#5 4#5 0x40#64
        (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)) rfl (by decide)
        (by rw [hs4_x4, hadd_sl]) (by rw [hs4_mem]; exact hcan_sl)
      rw [← hs5_eq] at hst9
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x6_0, hs5_regs⟩ := hst9
      have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
        rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_x6 : s5.readReg64 (.gpr 6#5) = addr (nodeSlot a.preset m a idx) := by
        rw [hs5_x6_0, hs4_mem]
        exact read64_eq_ofNat_u64At e.state.mem m hmem_read (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)
      have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.node := by rw [hs5_regs 1#5 (by decide), hs4_x1]
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs5_regs 2#5 (by decide), hs4_x2]
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a idx) := by rw [hs5_regs 4#5 (by decide), hs4_x4]
      have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs5_regs 5#5 (by decide), hs4_x5]
      have hs5_cs : (∀ j, 19 ≤ j → j ≤ 29 → s5.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
          s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          s5.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        refine ⟨fun j hj1 hj2 => ?_,
          (hs5_regs 18#5 (by decide)).trans hs4_cs.2.1, (hs5_regs 30#5 (by decide)).trans hs4_cs.2.2⟩
        have hne : BitVec.ofNat 5 j ≠ 6#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 32)] at this
          omega
        exact (hs5_regs _ hne).trans (hs4_cs.1 j hj1 hj2)
      have hev9_acc : (e.mkEvent i9 s4).accesses =
          [⟨false, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT), 8⟩] := by
        rw [hmk]; simp only [mkEv, i9, dataAccesses_ldr, hs4_x4, hadd_sl]
      -- word 10: cmp x6, x2
      have hf10 : e.prog.fetchMem s5.mem s5.pc = some i10 := hfetch_k s5 ⟨10, by decide⟩ hs5_mem hs5_pc
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i10 s5 := ⟨_, rfl⟩
      have hst10 := step_cmp_rr e.prog i10 s5 6#5 2#5 rfl
      rw [← hs6_eq] at hst10
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_c0, hs6_z0, hs6_regs⟩ := hst10
      have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
        rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_hi : (s6.pstate.c && !s6.pstate.z) = decide (a.dependent_slot < nodeSlot a.preset m a idx) := by
        rw [hs6_c0, hs6_z0, hs5_x6, hs5_x2, addr, addr,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hdep_lt, Nat.mod_eq_of_lt (nodeSlot_lt _ _ _ _)]
        have heq_iff : (BitVec.ofNat 64 (nodeSlot a.preset m a idx) = BitVec.ofNat 64 a.dependent_slot) ↔
            (nodeSlot a.preset m a idx = a.dependent_slot) := by
          constructor
          · intro h
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (nodeSlot_lt _ _ _ _), Nat.mod_eq_of_lt hdep_lt] at this
            exact this
          · intro h; rw [h]
        rw [decide_eq_decide.mpr heq_iff]
        cases h1 : decide (a.dependent_slot ≤ nodeSlot a.preset m a idx) <;>
          cases h2 : decide (nodeSlot a.preset m a idx = a.dependent_slot) <;>
          simp_all <;> omega
      have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.node := by rw [hs6_regs, hs5_x1]
      have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs6_regs, hs5_x2]
      have hs6_x4 : s6.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a idx) := by rw [hs6_regs, hs5_x4]
      have hs6_x5 : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs6_regs, hs5_x5]
      have hs6_cs : (∀ j, 19 ≤ j → j ≤ 29 → s6.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
          s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          s6.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
        ⟨fun j hj1 hj2 => (hs6_regs _).trans (hs5_cs.1 j hj1 hj2),
         (hs6_regs _).trans hs5_cs.2.1, (hs6_regs _).trans hs5_cs.2.2⟩
      -- word 11: b.hi +0x18
      have hf11 : e.prog.fetchMem s6.mem s6.pc = some i11 := hfetch_k s6 ⟨11, by decide⟩ hs6_mem hs6_pc
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i11 s6 := ⟨_, rfl⟩
      have hst11 := step_bCond e.prog i11 .HI 0x18#64 s6 rfl
      rw [← hs7_eq] at hst11
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_regs⟩ := hst11
      have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
      have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.node := by rw [hs7_regs, hs6_x1]
      have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs7_regs, hs6_x2]
      have hs7_x4 : s7.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a idx) := by rw [hs7_regs, hs6_x4]
      have hs7_x5 : s7.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs7_regs, hs6_x5]
      have hs7_cs : (∀ j, 19 ≤ j → j ≤ 29 → s7.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
          s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          s7.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
        ⟨fun j hj1 hj2 => (hs7_regs _).trans (hs6_cs.1 j hj1 hj2),
         (hs7_regs _).trans hs6_cs.2.1, (hs7_regs _).trans hs6_cs.2.2⟩
      by_cases hsl_lt : a.dependent_slot < nodeSlot a.preset m a idx
      · -- Slot > dependent_slot: b.hi taken to word 17 (return 1)
        have hcond_hi : ConditionHolds .HI s6.pstate = true := by
          change (s6.pstate.c && !s6.pstate.z) = true
          rw [hs6_hi]; simp [hsl_lt]
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
          have hpc_ite : (if ConditionHolds .HI s6.pstate then s6.pc + 0x18#64 else s6.pc + 4#64) = s6.pc + 0x18#64 := by simp [hcond_hi]
          rw [hs7_pc0, hpc_ite, hs6_pc, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        obtain ⟨f, evs_ret, hw_ret, hx0_ret, hf_mem, hret_f, hacc_ret, hlen_ret, hlow_ret⟩ :=
          eval_ret_true e a s7 hprog hmk hload hs7_run hs7_mem hs7_pc hs7_sp
            hs7_cs.1 hs7_cs.2.1 hs7_cs.2.2
        have hseg : DSeg e.prog e.mkEvent s s7
            [e.mkEvent i5 s, e.mkEvent i6 s1, e.mkEvent i7 s2, e.mkEvent i8 s3,
             e.mkEvent i9 s4, e.mkEvent i10 s5, e.mkEvent i11 s6] :=
          .step hrun hf5 rfl rfl hs1_eq
            (.step hs1_run hf6 rfl rfl hs2_eq
              (.step hs2_run hf7 rfl rfl hs3_eq
                (.step hs3_run hf8 rfl rfl hs4_eq
                  (.step hs4_run hf9 rfl rfl hs5_eq
                    (.step hs5_run hf10 rfl rfl hs6_eq
                      (.step hs6_run hf11 rfl rfl hs7_eq (.nil s7)))))))
        refine ⟨f, _ ++ evs_ret, hseg.toDWalk hw_ret, ?_, hf_mem, hret_f, ?_, ?_, ?_⟩
        · rw [hx0_ret]; simp [hasChildAfter, hpar_eq, hsl_lt]
        · have hev5 : (e.mkEvent i5 s).accesses = [] := by rw [hmk]; rfl
          have hev7 : (e.mkEvent i7 s2).accesses = [] := by rw [hmk]; rfl
          have hev8 : (e.mkEvent i8 s3).accesses = [] := by rw [hmk]; rfl
          have hev10 : (e.mkEvent i10 s5).accesses = [] := by rw [hmk]; rfl
          have hev11 : (e.mkEvent i11 s6).accesses = [] := by rw [hmk]; rfl
          simp [hev5, hev6_acc, hev7, hev8, hev9_acc, hev10, hev11, hacc_ret,
            loopAccesses, hpar_eq, hsl_lt]
        · simp [hlen_ret, loopSteps, hpar_eq, hsl_lt]
        · intro ev hev
          rw [List.mem_append] at hev
          rcases hev with hev | hev
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
            · exact ⟨hsp, rfl⟩
            · exact ⟨hs1_sp, rfl⟩
            · exact ⟨hs2_sp, rfl⟩
            · exact ⟨hs3_sp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
            · exact ⟨hs5_sp, rfl⟩
            · exact ⟨hs6_sp, rfl⟩
          · exact hlow_ret ev hev
      · -- Slot <= dependent_slot: b.hi falls through to word 12
        have hcond_hi : ConditionHolds .HI s6.pstate = false := by
          change (s6.pstate.c && !s6.pstate.z) = false
          rw [hs6_hi]; simp [hsl_lt]
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
          have hpc_ite : (if ConditionHolds .HI s6.pstate then s6.pc + 0x18#64 else s6.pc + 4#64) = s6.pc + 4#64 := by simp [hcond_hi]
          rw [hs7_pc0, hpc_ite, hs6_pc, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        -- word 12: add x4, x4, #stride
        have hf12 : e.prog.fetchMem s7.mem s7.pc = some (i12 a.preset) :=
          hfetch_k s7 ⟨12, by decide⟩ hs7_mem hs7_pc
        obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst (i12 a.preset) s7 := ⟨_, rfl⟩
        have hst12 := step_add_imm e.prog (i12 a.preset) s7 4#5 4#5
          (BitVec.ofNat 12 (blockNodeSize a.preset)) rfl (by decide)
        rw [← hs8_eq] at hst12
        obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x4_0, hs8_regs⟩ := hst12
        have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
        have hs8_mem : s8.mem = e.state.mem := by rw [hs8_mem0, hs7_mem]
        have hs8_sp : s8.sp = e.state.sp := by rw [hs8_sp0, hs7_sp]
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
          rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hstride_ext : (BitVec.ofNat 12 (blockNodeSize a.preset)).zeroExtend 64 =
            BitVec.ofNat 64 (blockNodeSize a.preset) := by
          cases a.preset <;> decide
        have hs8_x4 : s8.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a (idx + 1)) := by
          rw [hs8_x4_0, hs7_x4, hstride_ext,
            show blockNodeAddr a.preset m a (idx + 1) =
              blockNodeAddr a.preset m a idx + blockNodeSize a.preset by
              unfold blockNodeAddr; rw [Nat.succ_mul]; omega]
          exact (BitVec.ofNat_add _ _).symm
        have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.node := by rw [hs8_regs 1#5 (by decide), hs7_x1]
        have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs8_regs 2#5 (by decide), hs7_x2]
        have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs8_regs 5#5 (by decide), hs7_x5]
        have hs8_cs : (∀ j, 19 ≤ j → j ≤ 29 → s8.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
            s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
            s8.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
          refine ⟨fun j hj1 hj2 => ?_,
            (hs8_regs 18#5 (by decide)).trans hs7_cs.2.1, (hs8_regs 30#5 (by decide)).trans hs7_cs.2.2⟩
          have hne : BitVec.ofNat 5 j ≠ 4#5 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 32)] at this
            omega
          exact (hs8_regs _ hne).trans (hs7_cs.1 j hj1 hj2)
        -- word 13: sub x5, x5, #1
        have hf13 : e.prog.fetchMem s8.mem s8.pc = some i13 := hfetch_k s8 ⟨13, by decide⟩ hs8_mem hs8_pc
        obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = e.prog.evalInst i13 s8 := ⟨_, rfl⟩
        have hst13 := step_sub_imm1 e.prog s8
        rw [← hs9_eq] at hst13
        obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_x5_0, hs9_regs⟩ := hst13
        have hs9_run : s9.status = .Running := by rw [hs9_run0, hs8_run]
        have hs9_mem : s9.mem = e.state.mem := by rw [hs9_mem0, hs8_mem]
        have hs9_sp : s9.sp = e.state.sp := by rw [hs9_sp0, hs8_sp]
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
          rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs9_x5 : s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 k := by
          rw [hs9_x5_0, hs8_x5]
          have hk_lt : k + 1 < 2 ^ 64 := by omega
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            show 2 ^ 64 - 1 + (k + 1) = k + 2 ^ 64 by omega]
          simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        have hs9_x1 : s9.readReg64 (.gpr 1#5) = addr a.node := by rw [hs9_regs 1#5 (by decide), hs8_x1]
        have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs9_regs 2#5 (by decide), hs8_x2]
        have hs9_x4 : s9.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a (idx + 1)) := by
          rw [hs9_regs 4#5 (by decide), hs8_x4]
        have hs9_cs : (∀ j, 19 ≤ j → j ≤ 29 → s9.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
            s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
            s9.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
          refine ⟨fun j hj1 hj2 => ?_,
            (hs9_regs 18#5 (by decide)).trans hs8_cs.2.1, (hs9_regs 30#5 (by decide)).trans hs8_cs.2.2⟩
          have hne : BitVec.ofNat 5 j ≠ 5#5 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 32)] at this
            omega
          exact (hs9_regs _ hne).trans (hs8_cs.1 j hj1 hj2)
        -- word 14: b -0x24
        have hf14 : e.prog.fetchMem s9.mem s9.pc = some i14 := hfetch_k s9 ⟨14, by decide⟩ hs9_mem hs9_pc
        obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = e.prog.evalInst i14 s9 := ⟨_, rfl⟩
        have hst14 := step_b e.prog i14 0xffffffffffffffdc#64 s9 rfl
        rw [← hs10_eq] at hst14
        obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_regs⟩ := hst14
        have hs10_run : s10.status = .Running := by rw [hs10_run0, hs9_run]
        have hs10_mem : s10.mem = e.state.mem := by rw [hs10_mem0, hs9_mem]
        have hs10_sp : s10.sp = e.state.sp := by rw [hs10_sp0, hs9_sp]
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
          rw [hs10_pc0, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        obtain ⟨f, evs_tail, hw_tail, hx0_tail, hf_mem, hret_f, hacc_tail, hlen_tail, hlow_tail⟩ :=
          eval_loop e m a hprog hmk hadm hfit_base hnode_lt hdep_lt
            k (idx + 1) s10 (by omega) hs10_run hs10_mem hs10_pc hs10_sp
            ((hs10_regs _).trans hs9_x1) ((hs10_regs _).trans hs9_x2)
            ((hs10_regs _).trans hs9_x4) ((hs10_regs _).trans hs9_x5)
            (fun j hj1 hj2 => (hs10_regs _).trans (hs9_cs.1 j hj1 hj2))
            ((hs10_regs _).trans hs9_cs.2.1) ((hs10_regs _).trans hs9_cs.2.2)
        have hseg : DSeg e.prog e.mkEvent s s10
            [e.mkEvent i5 s, e.mkEvent i6 s1, e.mkEvent i7 s2, e.mkEvent i8 s3,
             e.mkEvent i9 s4, e.mkEvent i10 s5, e.mkEvent i11 s6, e.mkEvent (i12 a.preset) s7,
             e.mkEvent i13 s8, e.mkEvent i14 s9] :=
          .step hrun hf5 rfl rfl hs1_eq
            (.step hs1_run hf6 rfl rfl hs2_eq
              (.step hs2_run hf7 rfl rfl hs3_eq
                (.step hs3_run hf8 rfl rfl hs4_eq
                  (.step hs4_run hf9 rfl rfl hs5_eq
                    (.step hs5_run hf10 rfl rfl hs6_eq
                      (.step hs6_run hf11 rfl rfl hs7_eq
                        (.step hs7_run hf12 rfl rfl hs8_eq
                          (.step hs8_run hf13 rfl rfl hs9_eq
                            (.step hs9_run hf14 rfl rfl hs10_eq (.nil s10))))))))))
        refine ⟨f, _ ++ evs_tail, hseg.toDWalk hw_tail, ?_, hf_mem, hret_f, ?_, ?_, ?_⟩
        · rw [hx0_tail]; simp [hasChildAfter, hpar_eq, hsl_lt]
        · have hev5 : (e.mkEvent i5 s).accesses = [] := by rw [hmk]; rfl
          have hev7 : (e.mkEvent i7 s2).accesses = [] := by rw [hmk]; rfl
          have hev8 : (e.mkEvent i8 s3).accesses = [] := by rw [hmk]; rfl
          have hev10 : (e.mkEvent i10 s5).accesses = [] := by rw [hmk]; rfl
          have hev11 : (e.mkEvent i11 s6).accesses = [] := by rw [hmk]; rfl
          have hev12 : (e.mkEvent (i12 a.preset) s7).accesses = [] := by rw [hmk]; rfl
          have hev13 : (e.mkEvent i13 s8).accesses = [] := by rw [hmk]; rfl
          have hev14 : (e.mkEvent i14 s9).accesses = [] := by rw [hmk]; rfl
          simp [hev5, hev6_acc, hev7, hev8, hev9_acc, hev10, hev11,
            hev12, hev13, hev14, hacc_tail, loopAccesses, hpar_eq, hsl_lt]
        · simp [hlen_tail, loopSteps, hpar_eq, hsl_lt]; omega
        · intro ev hev
          rw [List.mem_append] at hev
          rcases hev with hev | hev
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              rw [hmk] <;> dsimp only [mkEv]
            · exact ⟨hsp, rfl⟩
            · exact ⟨hs1_sp, rfl⟩
            · exact ⟨hs2_sp, rfl⟩
            · exact ⟨hs3_sp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
            · exact ⟨hs5_sp, rfl⟩
            · exact ⟨hs6_sp, rfl⟩
            · exact ⟨hs7_sp, rfl⟩
            · exact ⟨hs8_sp, rfl⟩
            · exact ⟨hs9_sp, rfl⟩
          · exact hlow_tail ev hev
    · -- Parent does not match: b.ne taken to word 12
      have hz_f : s3.pstate.z = false := by rw [hs3_z]; simp [hpar_eq]
      have hcond_ne : ConditionHolds .NE s3.pstate = true := by simp [ConditionHolds, hz_f]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
        have hpc_ite : (if ConditionHolds .NE s3.pstate then s3.pc + 0x10#64 else s3.pc + 4#64) = s3.pc + 0x10#64 := by simp [hcond_ne]
        rw [hs4_pc0, hpc_ite, hs3_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- word 12: add x4, x4, #stride
      have hf12 : e.prog.fetchMem s4.mem s4.pc = some (i12 a.preset) :=
        hfetch_k s4 ⟨12, by decide⟩ hs4_mem hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst (i12 a.preset) s4 := ⟨_, rfl⟩
      have hst12 := step_add_imm e.prog (i12 a.preset) s4 4#5 4#5
        (BitVec.ofNat 12 (blockNodeSize a.preset)) rfl (by decide)
      rw [← hs5_eq] at hst12
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x4_0, hs5_regs⟩ := hst12
      have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
        rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hstride_ext : (BitVec.ofNat 12 (blockNodeSize a.preset)).zeroExtend 64 =
          BitVec.ofNat 64 (blockNodeSize a.preset) := by
        cases a.preset <;> decide
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a (idx + 1)) := by
        rw [hs5_x4_0, hs4_x4, hstride_ext,
          show blockNodeAddr a.preset m a (idx + 1) =
            blockNodeAddr a.preset m a idx + blockNodeSize a.preset by
            unfold blockNodeAddr; rw [Nat.succ_mul]; omega]
        exact (BitVec.ofNat_add _ _).symm
      have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.node := by rw [hs5_regs 1#5 (by decide), hs4_x1]
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs5_regs 2#5 (by decide), hs4_x2]
      have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k + 1) := by rw [hs5_regs 5#5 (by decide), hs4_x5]
      have hs5_cs : (∀ j, 19 ≤ j → j ≤ 29 → s5.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
          s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          s5.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        refine ⟨fun j hj1 hj2 => ?_,
          (hs5_regs 18#5 (by decide)).trans hs4_cs.2.1, (hs5_regs 30#5 (by decide)).trans hs4_cs.2.2⟩
        have hne : BitVec.ofNat 5 j ≠ 4#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 32)] at this
          omega
        exact (hs5_regs _ hne).trans (hs4_cs.1 j hj1 hj2)
      -- word 13: sub x5, x5, #1
      have hf13 : e.prog.fetchMem s5.mem s5.pc = some i13 := hfetch_k s5 ⟨13, by decide⟩ hs5_mem hs5_pc
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i13 s5 := ⟨_, rfl⟩
      have hst13 := step_sub_imm1 e.prog s5
      rw [← hs6_eq] at hst13
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x5_0, hs6_regs⟩ := hst13
      have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
        rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_x5 : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 k := by
        rw [hs6_x5_0, hs5_x5]
        have hk_lt : k + 1 < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          show 2 ^ 64 - 1 + (k + 1) = k + 2 ^ 64 by omega]
        simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.node := by rw [hs6_regs 1#5 (by decide), hs5_x1]
      have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs6_regs 2#5 (by decide), hs5_x2]
      have hs6_x4 : s6.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a (idx + 1)) := by
        rw [hs6_regs 4#5 (by decide), hs5_x4]
      have hs6_cs : (∀ j, 19 ≤ j → j ≤ 29 → s6.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
          s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          s6.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        refine ⟨fun j hj1 hj2 => ?_,
          (hs6_regs 18#5 (by decide)).trans hs5_cs.2.1, (hs6_regs 30#5 (by decide)).trans hs5_cs.2.2⟩
        have hne : BitVec.ofNat 5 j ≠ 5#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 32)] at this
          omega
        exact (hs6_regs _ hne).trans (hs5_cs.1 j hj1 hj2)
      -- word 14: b -0x24
      have hf14 : e.prog.fetchMem s6.mem s6.pc = some i14 := hfetch_k s6 ⟨14, by decide⟩ hs6_mem hs6_pc
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i14 s6 := ⟨_, rfl⟩
      have hst14 := step_b e.prog i14 0xffffffffffffffdc#64 s6 rfl
      rw [← hs7_eq] at hst14
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_regs⟩ := hst14
      have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      obtain ⟨f, evs_tail, hw_tail, hx0_tail, hf_mem, hret_f, hacc_tail, hlen_tail, hlow_tail⟩ :=
        eval_loop e m a hprog hmk hadm hfit_base hnode_lt hdep_lt
          k (idx + 1) s7 (by omega) hs7_run hs7_mem hs7_pc hs7_sp
          ((hs7_regs _).trans hs6_x1) ((hs7_regs _).trans hs6_x2)
          ((hs7_regs _).trans hs6_x4) ((hs7_regs _).trans hs6_x5)
          (fun j hj1 hj2 => (hs7_regs _).trans (hs6_cs.1 j hj1 hj2))
          ((hs7_regs _).trans hs6_cs.2.1) ((hs7_regs _).trans hs6_cs.2.2)
      have hseg : DSeg e.prog e.mkEvent s s7
          [e.mkEvent i5 s, e.mkEvent i6 s1, e.mkEvent i7 s2, e.mkEvent i8 s3,
           e.mkEvent (i12 a.preset) s4, e.mkEvent i13 s5, e.mkEvent i14 s6] :=
        .step hrun hf5 rfl rfl hs1_eq
          (.step hs1_run hf6 rfl rfl hs2_eq
            (.step hs2_run hf7 rfl rfl hs3_eq
              (.step hs3_run hf8 rfl rfl hs4_eq
                (.step hs4_run hf12 rfl rfl hs5_eq
                  (.step hs5_run hf13 rfl rfl hs6_eq
                    (.step hs6_run hf14 rfl rfl hs7_eq (.nil s7)))))))
      refine ⟨f, _ ++ evs_tail, hseg.toDWalk hw_tail, ?_, hf_mem, hret_f, ?_, ?_, ?_⟩
      · rw [hx0_tail]; simp [hasChildAfter, hpar_eq]
      · have hev5 : (e.mkEvent i5 s).accesses = [] := by rw [hmk]; rfl
        have hev7 : (e.mkEvent i7 s2).accesses = [] := by rw [hmk]; rfl
        have hev8 : (e.mkEvent i8 s3).accesses = [] := by rw [hmk]; rfl
        have hev12 : (e.mkEvent (i12 a.preset) s4).accesses = [] := by rw [hmk]; rfl
        have hev13 : (e.mkEvent i13 s5).accesses = [] := by rw [hmk]; rfl
        have hev14 : (e.mkEvent i14 s6).accesses = [] := by rw [hmk]; rfl
        simp [hev5, hev6_acc, hev7, hev8, hev12, hev13, hev14, hacc_tail,
          loopAccesses, hpar_eq]
      · simp [hlen_tail, loopSteps, hpar_eq]; omega
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
          · exact ⟨hsp, rfl⟩
          · exact ⟨hs1_sp, rfl⟩
          · exact ⟨hs2_sp, rfl⟩
          · exact ⟨hs3_sp, rfl⟩
          · exact ⟨hs4_sp, rfl⟩
          · exact ⟨hs5_sp, rfl⟩
          · exact ⟨hs6_sp, rfl⟩
        · exact hlow_tail ev hev

/-! ### Top-Level Evaluation (`eval_fn`, `equal`, `publicTrace`, `nonVacuity`) -/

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
  obtain ⟨v, hv, hvp, hprog, htb, hmk, hentry⟩ := hvar
  have hvw := variantWords_eq hv hvp
  rw [hvw] at hprog htb
  rcases hent with ⟨hstore_al, hstore_fit, hbo_al, hbo_ge, hfit_base,
    hnode_lt_cnt, hhead_lt_cnt, hdep_lt, _, _⟩
  have hcnt_lt := blocksCount_lt m a
  have hnode_lt : a.node < 2 ^ 64 := Nat.lt_trans hnode_lt_cnt hcnt_lt
  have hhead_lt : a.head < 2 ^ 64 := Nat.lt_trans hhead_lt_cnt hcnt_lt
  have hload := hadm.loaded
  have hrun0 : e.state.status = .Running := hadm.running
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hentry]
  have hmem_read := hadm.memory
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argsList, IsValidDependentRoot.argsList, argReg] using
      hadm.argRegs 0 (by simp [argsList, IsValidDependentRoot.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.node := by
    simpa [argsList, IsValidDependentRoot.argsList, argReg] using
      hadm.argRegs 1 (by simp [argsList, IsValidDependentRoot.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.dependent_slot := by
    simpa [argsList, IsValidDependentRoot.argsList, argReg] using
      hadm.argRegs 2 (by simp [argsList, IsValidDependentRoot.argsList])
  have hx3 : e.state.readReg64 (.gpr 3#5) = addr a.head := by
    simpa [argsList, IsValidDependentRoot.argsList, argReg] using
      hadm.argRegs 3 (by simp [argsList, IsValidDependentRoot.argsList])
  have hfetch_k : ∀ (st : Arm64.State) (n : Fin 19),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * n.val) →
      e.prog.fetchMem st.mem st.pc = some (instrAt a.preset n) := by
    intro st n hm hp
    rw [hm, hp, hprog]
    have hf := fetch_word_at e.base (presetWords a.preset) e.state.mem
      (by rw [← hprog]; exact hload) ⟨n.val, by rw [presetWords_size]; exact n.isLt⟩
    rw [hf, decode_presetWord a.preset n]
  -- word 0: cmp x1, x3
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 :=
    hfetch_k e.state ⟨0, by decide⟩ rfl hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hst0 := step_cmp_rr e.prog i0 e.state 1#5 3#5 rfl
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_z0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := hs1_mem0
  have hs1_sp : s1.sp = e.state.sp := hs1_sp0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_z : s1.pstate.z = decide (a.node = a.head) := by
    rw [hs1_z0, hx1, hx3, decide_eq_decide]
    constructor
    · intro heq
      have h' := congrArg BitVec.toNat heq
      rw [addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnode_lt, Nat.mod_eq_of_lt hhead_lt] at h'
      exact h'
    · intro heq; rw [heq]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs, hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.node := by rw [hs1_regs, hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs1_regs, hx2]
  -- word 1: b.eq +0x40
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 :=
    hfetch_k s1 ⟨1, by decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_bCond e.prog i1 .EQ 0x40#64 s1 rfl
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_regs⟩ := hst1
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  by_cases hnh : a.node = a.head
  · -- Fast path: node == head
    have hz1_t : s1.pstate.z = true := by rw [hs1_z]; simp [hnh]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
      have hcond_eq : ConditionHolds .EQ s1.pstate = true := by simpa [ConditionHolds] using hz1_t
      have hpc_ite : (if ConditionHolds .EQ s1.pstate then s1.pc + 0x40#64 else s1.pc + 4#64) = s1.pc + 0x40#64 := by simp [hcond_eq]
      rw [hs2_pc0, hpc_ite, hs1_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    obtain ⟨f, evs_ret, hw_ret, hx0_ret, hf_mem, hret_f, hacc_ret, hlen_ret, hlow_ret⟩ :=
      eval_ret_true e a s2 hprog hmk hload hs2_run hs2_mem hs2_pc hs2_sp
        (fun k _ _ => (hs2_regs _).trans (hs1_regs _))
        ((hs2_regs _).trans (hs1_regs _))
        ((hs2_regs _).trans (hs1_regs _))
    have hseg : DSeg e.prog e.mkEvent e.state s2 [e.mkEvent i0 e.state, e.mkEvent i1 s1] :=
      .step hrun0 hf0 rfl rfl hs1_eq (.step hs1_run hf1 rfl rfl hs2_eq (.nil s2))
    have hacc : ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs_ret).flatMap Event.accesses = expectedAccesses m a := by
      have hev0 : (e.mkEvent i0 e.state).accesses = [] := by rw [hmk]; rfl
      have hev1 : (e.mkEvent i1 s1).accesses = [] := by rw [hmk]; rfl
      simp [hev0, hev1, hacc_ret, expectedAccesses, hnh]
    have hlen : ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs_ret).length = expectedSteps m a := by
      simp [hlen_ret, expectedSteps, hnh]
    have hlow : ∀ ev ∈ [e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs_ret, ev.low = e.state.sp ∧ ev.target = none := by
      intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hev | hev
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
      · exact hlow_ret ev hev
    have hcalls : calls e ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs_ret) = [] :=
      calls_eq_nil_of_all e _ fun ev hev => (hlow ev hev).2
    have hstk : stackUse e ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs_ret) = 0 :=
      stackUse_eq_zero_of_sp e _ fun ev hev => (hlow ev hev).1
    have hall_w : ∀ acc ∈ ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs_ret).flatMap Event.accesses,
        acc.write = false := by
      intro acc hacc_mem; rw [hacc] at hacc_mem
      exact expectedAccesses_writes_false m a hacc_mem
    have hwr : dataBytes e true ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs_ret) = [] :=
      dataBytes_true_nil_of_all e _ hall_w
    have hrd : dataBytes e false ([e.mkEvent i0 e.state, e.mkEvent i1 s1] ++ evs_ret) = [] := by
      rw [dataBytes_false_of_all e _ hall_w, hacc, expectedAccesses]; simp [hnh]
    refine ⟨f, _ ++ evs_ret, hseg.toDWalk hw_ret, hacc, hlen, hlow, ?_, hret_f⟩
    refine
      { result := ⟨fun p => by dsimp only [project]; rw [hf_mem]; exact hmem_read p,
          by dsimp only [project]; rw [hx0_ret]; simp [expectedBool, hnh]⟩
        writes := fun p hp => by dsimp only [project] at hp; rw [hwr] at hp; cases hp
        reads := fun p hp => by dsimp only [project] at hp; rw [hrd] at hp; cases hp
        unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem]; exact hmem_read p
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
        stack := by dsimp only [project]; rw [hstk]; exact Nat.le_refl _
        steps := by dsimp only [project]; rw [hlen]; exact expectedSteps_le m a
        effects := rfl }
  · -- Loop path: node ≠ head
    have hz1_f : s1.pstate.z = false := by rw [hs1_z]; simp [hnh]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
      have hcond_eq : ConditionHolds .EQ s1.pstate = false := by simpa [ConditionHolds] using hz1_f
      have hpc_ite : (if ConditionHolds .EQ s1.pstate then s1.pc + 0x40#64 else s1.pc + 4#64) = s1.pc + 4#64 := by simp [hcond_eq]
      rw [hs2_pc0, hpc_ite, hs1_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs, hs1_x0]
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.node := by rw [hs2_regs, hs1_x1]
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs2_regs, hs1_x2]
    have hbo_fit := fits_bo hstore_fit
    have hbc_fit := fits_bc hstore_fit
    have hbo_add_lt : a.store + 0x108 < 2 ^ 64 := by
      unfold Fits STORE_BLOCKS_OFFSET at hbo_fit; omega
    have hbc_add_lt : a.store + 0x110 < 2 ^ 64 := by
      unfold Fits STORE_BLOCKS_COUNT at hbc_fit; omega
    have hadd_bo : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
      simpa [STORE_BLOCKS_OFFSET] using addr_add_nat a.store 0x108 hbo_add_lt
    have hadd_bc : addr a.store + 0x110#64 = addr (a.store + STORE_BLOCKS_COUNT) := by
      simpa [STORE_BLOCKS_COUNT] using addr_add_nat a.store 0x110 hbc_add_lt
    have hcan_bo : e.state.mem.canRead (addr (a.store + STORE_BLOCKS_OFFSET)) 8 = true :=
      canRead_store_field hadm hstore_fit hbo_fit
        (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega)
    have hcan_bc : e.state.mem.canRead (addr (a.store + STORE_BLOCKS_COUNT)) 8 = true :=
      canRead_store_field hadm hstore_fit hbc_fit
        (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; omega)
    -- word 2: ldr x4, [x0, #0x108]
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := hfetch_k s2 ⟨2, by decide⟩ hs2_mem hs2_pc
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
    have hst2 := step_ldr e.prog i2 s2 4#5 0#5 0x108#64
      (addr (a.store + STORE_BLOCKS_OFFSET)) rfl (by decide)
      (by rw [hs2_x0, hadd_bo]) (by rw [hs2_mem]; exact hcan_bo)
    rw [← hs3_eq] at hst2
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x4_0, hs3_regs⟩ := hst2
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = addr (blocksPartOffset m a) := by
      rw [hs3_x4_0, hs2_mem]
      exact read64_eq_ofNat_u64At e.state.mem m hmem_read (a.store + STORE_BLOCKS_OFFSET)
    have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs 0#5 (by decide), hs2_x0]
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.node := by rw [hs3_regs 1#5 (by decide), hs2_x1]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs3_regs 2#5 (by decide), hs2_x2]
    have hev2_acc : (e.mkEvent i2 s2).accesses =
        [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩] := by
      rw [hmk]; simp only [mkEv, i2, dataAccesses_ldr, hs2_x0, hadd_bo]
    -- word 3: ldr x5, [x0, #0x110]
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := hfetch_k s3 ⟨3, by decide⟩ hs3_mem hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
    have hst3 := step_ldr e.prog i3 s3 5#5 0#5 0x110#64
      (addr (a.store + STORE_BLOCKS_COUNT)) rfl (by decide)
      (by rw [hs3_x0, hadd_bc]) (by rw [hs3_mem]; exact hcan_bc)
    rw [← hs4_eq] at hst3
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x5_0, hs4_regs⟩ := hst3
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (blocksCount m a) := by
      rw [hs4_x5_0, hs3_mem]
      exact read64_eq_ofNat_u64At e.state.mem m hmem_read (a.store + STORE_BLOCKS_COUNT)
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs 0#5 (by decide), hs3_x0]
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.node := by rw [hs4_regs 1#5 (by decide), hs3_x1]
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs4_regs 2#5 (by decide), hs3_x2]
    have hs4_x4 : s4.readReg64 (.gpr 4#5) = addr (blocksPartOffset m a) := by rw [hs4_regs 4#5 (by decide), hs3_x4]
    have hev3_acc : (e.mkEvent i3 s3).accesses =
        [⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩] := by
      rw [hmk]; simp only [mkEv, i3, dataAccesses_ldr, hs3_x0, hadd_bc]
    -- word 4: add x4, x0, x4
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := hfetch_k s4 ⟨4, by decide⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hst4 := step_add_rr e.prog i4 s4 4#5 0#5 4#5 rfl (by decide)
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x4_0, hs5_regs⟩ := hst4
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (blockNodeAddr a.preset m a 0) := by
      rw [hs5_x4_0, hs4_x0, hs4_x4,
        show blockNodeAddr a.preset m a 0 = a.store + blocksPartOffset m a by
          unfold blockNodeAddr blocksBase; omega]
      exact (BitVec.ofNat_add _ _).symm
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.node := by rw [hs5_regs 1#5 (by decide), hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.dependent_slot := by rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (blocksCount m a) := by
      rw [hs5_regs 5#5 (by decide), hs4_x5]
    have hs5_cs : (∀ j, 19 ≤ j → j ≤ 29 → s5.readReg64 (argReg j) = e.state.readReg64 (argReg j)) ∧
        s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s5.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      have hreg : ∀ g : BitVec 5, g ≠ 4#5 → g ≠ 5#5 → s5.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) :=
        fun g hg4 hg5 => by
          rw [hs5_regs g hg4, hs4_regs g hg5, hs3_regs g hg4, hs2_regs, hs1_regs]
      refine ⟨fun j hj1 hj2 => ?_,
        hreg 18#5 (by decide) (by decide), hreg 30#5 (by decide) (by decide)⟩
      have hne : BitVec.ofNat 5 j ≠ 4#5 ∧ BitVec.ofNat 5 j ≠ 5#5 := by
        refine ⟨?_, ?_⟩ <;> intro heq <;>
          have := congrArg BitVec.toNat heq <;>
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 32)] at this <;> omega
      exact hreg _ hne.1 hne.2
    obtain ⟨f, evs_loop, hw_loop, hx0_loop, hf_mem, hret_f, hacc_loop, hlen_loop, hlow_loop⟩ :=
      eval_loop e m a hprog hmk hadm hfit_base hnode_lt hdep_lt
        (blocksCount m a) 0 s5 (Nat.zero_add _) hs5_run hs5_mem hs5_pc hs5_sp
        hs5_x1 hs5_x2 hs5_x4 hs5_x5 hs5_cs.1 hs5_cs.2.1 hs5_cs.2.2
    have hseg : DSeg e.prog e.mkEvent e.state s5
        [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2,
         e.mkEvent i3 s3, e.mkEvent i4 s4] :=
      .step hrun0 hf0 rfl rfl hs1_eq
        (.step hs1_run hf1 rfl rfl hs2_eq
          (.step hs2_run hf2 rfl rfl hs3_eq
            (.step hs3_run hf3 rfl rfl hs4_eq
              (.step hs4_run hf4 rfl rfl hs5_eq (.nil s5)))))
    have hacc : ([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++ evs_loop).flatMap Event.accesses = expectedAccesses m a := by
      have hev0 : (e.mkEvent i0 e.state).accesses = [] := by rw [hmk]; rfl
      have hev1 : (e.mkEvent i1 s1).accesses = [] := by rw [hmk]; rfl
      have hev4 : (e.mkEvent i4 s4).accesses = [] := by rw [hmk]; rfl
      simp [hev0, hev1, hev2_acc, hev3_acc, hev4, hacc_loop,
        expectedAccesses, hnh]
    have hlen : ([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++ evs_loop).length = expectedSteps m a := by
      simp [hlen_loop, expectedSteps, hnh]; omega
    have hlow : ∀ ev ∈ [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++ evs_loop, ev.low = e.state.sp ∧ ev.target = none := by
      intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hev | hev
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
      · exact hlow_loop ev hev
    have hcalls : calls e ([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++ evs_loop) = [] :=
      calls_eq_nil_of_all e _ fun ev hev => (hlow ev hev).2
    have hstk : stackUse e ([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++ evs_loop) = 0 :=
      stackUse_eq_zero_of_sp e _ fun ev hev => (hlow ev hev).1
    have hall_w : ∀ acc ∈ ([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++ evs_loop).flatMap Event.accesses, acc.write = false := by
      intro acc hacc_mem; rw [hacc] at hacc_mem
      exact expectedAccesses_writes_false m a hacc_mem
    have hwr : dataBytes e true ([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++ evs_loop) = [] :=
      dataBytes_true_nil_of_all e _ hall_w
    have hrd : dataBytes e false ([e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4] ++ evs_loop) =
        ((expectedAccesses m a).flatMap DataAccess.addresses).filter (pubFilter e) := by
      rw [dataBytes_false_of_all e _ hall_w, hacc]
    refine ⟨f, _ ++ evs_loop, hseg.toDWalk hw_loop, hacc, hlen, hlow, ?_, hret_f⟩
    refine
      { result := ⟨fun p => by dsimp only [project]; rw [hf_mem]; exact hmem_read p,
          by dsimp only [project]; rw [hx0_loop]; simp [expectedBool, hnh]⟩
        writes := fun p hp => by dsimp only [project] at hp; rw [hwr] at hp; cases hp
        reads := fun p hp => by
          dsimp only [project] at hp
          rw [hrd] at hp
          have hmem_raw : p ∈ (expectedAccesses m a).flatMap DataAccess.addresses :=
            (List.mem_filter.mp hp).1
          have hnh_b : (a.node == a.head) = false := beq_false_of_ne hnh
          have hacc_eq : expectedAccesses m a =
              [⟨false, addr (a.store + STORE_BLOCKS_OFFSET), 8⟩,
               ⟨false, addr (a.store + STORE_BLOCKS_COUNT), 8⟩] ++
              loopAccesses m a 0 (blocksCount m a) := by
            simp [expectedAccesses, hnh_b]
          rw [hacc_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
            List.flatMap_nil, List.append_nil] at hmem_raw
          simp only [List.mem_append] at hmem_raw
          rcases hmem_raw with (hbo_m | hbc_m) | hmem_lp
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hbo_m
            obtain ⟨j, hj, hp_eq⟩ := hbo_m
            subst hp_eq
            refine Or.inl (Or.inl ?_)
            have h_w := within_of_add hbo_fit hj
            change Within a.store STORE_FIXED (addr (a.store + STORE_BLOCKS_OFFSET) + BitVec.ofNat 64 j)
            simp only [Within, addr, STORE_FIXED, STORE_BLOCKS_OFFSET, CONFIG_SIZE] at h_w ⊢
            omega
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hbc_m
            obtain ⟨j, hj, hp_eq⟩ := hbc_m
            subst hp_eq
            refine Or.inl (Or.inl ?_)
            have h_w := within_of_add hbc_fit hj
            change Within a.store STORE_FIXED (addr (a.store + STORE_BLOCKS_COUNT) + BitVec.ofNat 64 j)
            simp only [Within, addr, STORE_FIXED, STORE_BLOCKS_COUNT, CONFIG_SIZE] at h_w ⊢
            omega
          · have hmem_in : ∀ rem idx, idx + rem = blocksCount m a →
                p ∈ (loopAccesses m a idx rem).flatMap DataAccess.addresses →
                Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) p := by
              intro rem
              induction rem with
              | zero => intro idx _ hp0; simp [loopAccesses] at hp0
              | succ k ih =>
                intro idx hsum hpk
                simp only [loopAccesses, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil, List.mem_append] at hpk
                have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
                  Nat.mul_le_mul_right _ (by omega)
                rcases hpk with hpar_m | hrest
                · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpar_m
                  obtain ⟨j, hj, hp_eq⟩ := hpar_m
                  subst hp_eq
                  have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
                    unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
                  have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j) <
                      blocksCount m a * blockNodeSize a.preset := by
                    calc idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j)
                        < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
                      _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
                      _ ≤ blocksCount m a * blockNodeSize a.preset := hstride_le
                  have hlt64 : blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT + j < 2 ^ 64 := by
                    unfold Fits at hfit_base; unfold blockNodeAddr; omega
                  dsimp only [Within, Lantern.Reference.addr]
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                    Nat.mod_eq_of_lt hlt64]
                  unfold blockNodeAddr; omega
                · split at hrest
                  · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, List.mem_append] at hrest
                    rcases hrest with hsl_m | hrest2
                    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hsl_m
                      obtain ⟨j, hj, hp_eq⟩ := hsl_m
                      subst hp_eq
                      have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
                        unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
                      have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j) <
                          blocksCount m a * blockNodeSize a.preset := by
                        calc idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)
                            < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
                          _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
                          _ ≤ blocksCount m a * blockNodeSize a.preset := hstride_le
                      have hlt64 : blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT + j < 2 ^ 64 := by
                        unfold Fits at hfit_base; unfold blockNodeAddr; omega
                      dsimp only [Within, Lantern.Reference.addr]
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                        Nat.mod_eq_of_lt hlt64]
                      unfold blockNodeAddr; omega
                    · split at hrest2
                      · cases hrest2
                      · exact ih (idx + 1) (by omega) hrest2
                  · exact ih (idx + 1) (by omega) hrest
            exact Or.inl (Or.inr (hmem_in (blocksCount m a) 0 (Nat.zero_add _) hmem_lp))
        unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem]; exact hmem_read p
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
        stack := by dsimp only [project]; rw [hstk]; exact Nat.le_refl _
        steps := by dsimp only [project]; rw [hlen]; exact expectedSteps_le m a
        effects := rfl }

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm⟩, hvar⟩
  obtain ⟨f, evs, hwalk, _, _, _, hguar, hret⟩ := eval_fn e m a hent hvar hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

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
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a)
    {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx ∧
    nodeParent a.preset m₁ a idx = nodeParent a.preset m₂ a idx ∧
    nodeSlot a.preset m₁ a idx = nodeSlot a.preset m₂ a idx := by
  have hfit_base : Fits (blocksBase m₁ a) (blocksCount m₁ a * blockNodeSize a.preset) :=
    hent1.2.2.2.2.1
  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m₁ a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  have haddr : blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx := by
    simp [blockNodeAddr, blocksBase, hbo]
  refine ⟨haddr, ?_, ?_⟩
  · apply u64At_congr (by rw [haddr])
    intro j hj
    rw [← haddr]
    apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
    have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j) <
        blocksCount m₁ a * blockNodeSize a.preset := by
      calc idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j)
          < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        _ ≤ blocksCount m₁ a * blockNodeSize a.preset := hstride_le
    have hin := within_of_add hfit_base hlt_blk
    rw [addr_add_nat (blocksBase m₁ a) _ (by unfold Fits at hfit_base; omega)] at hin
    rwa [show blocksBase m₁ a + (idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j)) =
        blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_PARENT + j by unfold blockNodeAddr; omega] at hin
  · apply u64At_congr (by rw [haddr])
    intro j hj
    rw [← haddr]
    apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
    have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j) <
        blocksCount m₁ a * blockNodeSize a.preset := by
      calc idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)
          < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        _ ≤ blocksCount m₁ a * blockNodeSize a.preset := hstride_le
    have hin := within_of_add hfit_base hlt_blk
    rw [addr_add_nat (blocksBase m₁ a) _ (by unfold Fits at hfit_base; omega)] at hin
    rwa [show blocksBase m₁ a + (idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)) =
        blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_SLOT + j by unfold blockNodeAddr; omega] at hin

private theorem loop_congr (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hent1 : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a) :
    ∀ rem idx, idx + rem ≤ blocksCount m₁ a →
      loopAccesses m₁ a idx rem = loopAccesses m₂ a idx rem ∧
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, idx, hle => by
    have hidx : idx < blocksCount m₁ a := by omega
    obtain ⟨haddr, hpar, hsl⟩ := nodeFields_congr hent1 hagree hbo hidx
    obtain ⟨ihr, ihs⟩ := loop_congr m₁ m₂ a hent1 hagree hbo k (idx + 1) (by omega)
    constructor
    · unfold loopAccesses
      rw [haddr, hpar, hsl, ihr]
    · unfold loopSteps
      rw [hpar, hsl, ihs]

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
  obtain ⟨hbo, hbc⟩ := readable_congr_params hent1 hagree
  obtain ⟨hla, hls⟩ := loop_congr m₁ m₂ a hent1 hagree hbo (blocksCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _))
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
      hcu1.2, hcu2.2, hacc1, hacc2, hfilt_eq]
    unfold expectedAccesses
    rw [hla, hbc]
  · rw [dataBytes_true_nil_of_all e₁ evs₁ hall1, dataBytes_true_nil_of_all e₂ evs₂ hall2]
  · rw [hcu1.2, hcu2.2, hlen1, hlen2]
    unfold expectedSteps
    rw [hls, hbc]

/-! ### Non-Vacuity Witness -/

private abbrev nvBase : BitVec 64 := 0x10000#64
private abbrev nvStore : Nat := 0x100000
private abbrev nvArgs : Args := ⟨.mainnet, nvStore, 0, 0, 0⟩

private def nvProg : Arm64.Program := Arm64.Program.ofWords nvBase words0.toList
private def nvCodeMem : Arm64.Memory := mkCodeMem nvBase nvProg
private def nvMem0 : Arm64.Memory :=
  { cells := fun p =>
      if nvBase.toNat ≤ p.toNat ∧ p.toNat < nvBase.toNat + nvProg.code.length then
        nvCodeMem.cells p
      else if nvStore ≤ p.toNat ∧ p.toNat < nvStore + STORE_FIXED + blockNodeSize .mainnet then
        some (some Perm.ro, 0#8)
      else
        none }
private def nvMem1 : Arm64.Memory := nvMem0.write64 (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)
private def nvMem2 : Arm64.Memory := nvMem1.write64 (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64
private def nvMem3 : Arm64.Memory := nvMem2.write64 (addr (nvStore + STORE_FIXED)) 1#64
private def nvMem : Arm64.Memory := nvMem3.write64 (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) 1#64

private theorem nvLoad : nvProg.CodeLoaded nvMem := by
  have hcm := mkCodeMem_codeLoaded nvBase words0 (by decide) (by decide)
  have hlen : nvProg.code.length = 4 * words0.size := by decide
  have hcode0 : nvProg.CodeLoaded nvMem0 := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hsz : words0.size = 19 := by decide
    have hi76 : i < 76 := by omega
    have hsub : (nvProg.base + BitVec.ofNat 64 i).toNat = nvBase.toNat + i := by
      change (0x10000#64 + BitVec.ofNat 64 i).toNat = 0x10000 + i
      have hb0 : (0x10000#64 : BitVec 64).toNat = 0x10000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x10000 + i < 2 ^ 64)]
    have hcond : nvBase.toNat ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < nvBase.toNat + nvProg.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi76 _⟩
    have hcell : nvMem0.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvMem0]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change nvMem0.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change nvMem0.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change nvMem0.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hwrite : ∀ (b : Nat) (v : BitVec 64) (mem : Arm64.Memory),
      nvStore ≤ b → Fits b 8 → nvProg.CodeLoaded mem →
      nvProg.CodeLoaded (mem.write64 (addr b) v) := by
    intro b v mem hb hfit hld
    rw [Arm64.Program.CodeLoaded] at hld ⊢
    rcases hld with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hsz : words0.size = 19 := by decide
    have hi76 : i < 76 := by rw [hlen, hsz] at hi; exact hi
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
  have h3 := hwrite (nvStore + STORE_FIXED) 1#64 nvMem2
    (by unfold STORE_FIXED CONFIG_SIZE; decide) (by unfold Fits STORE_FIXED CONFIG_SIZE; decide) h2
  exact hwrite (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 1#64 nvMem3
    (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide)
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) h3

private theorem nvBo : blocksPartOffset (fun p => nvMem.read8 p) nvArgs = STORE_FIXED := by
  unfold blocksPartOffset
  have hcongr : ∀ j < 8, nvMem.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have hadd_lt : nvStore + STORE_BLOCKS_OFFSET + j < 2 ^ 64 := by
      unfold nvStore STORE_BLOCKS_OFFSET; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have h3 : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_BLOCKS_COUNT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_OFFSET at hadd_lt; exact hadd_lt)]; omega
    have heq4 : nvMem.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem3.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) 1#64 _ h4
    have heq3 : nvMem3.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem2.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem2 (nvStore + STORE_FIXED)
        (by unfold Fits STORE_FIXED CONFIG_SIZE; decide) 1#64 _ h3
    have heq2 : nvMem2.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem1.read8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      read8_write64_outside nvMem1 (nvStore + STORE_BLOCKS_COUNT)
        (by unfold Fits STORE_BLOCKS_COUNT; decide) 1#64 _ h2
    exact heq4.trans (heq3.trans heq2)
  rw [u64At_congr rfl hcongr]
  change u64At (fun p => (nvMem0.write64 (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)).read8 p)
    (nvStore + STORE_BLOCKS_OFFSET) = STORE_FIXED
  rw [readLE_write64 nvMem0 (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold Fits STORE_BLOCKS_OFFSET; decide)]
  unfold STORE_FIXED CONFIG_SIZE; decide

private theorem nvBc : blocksCount (fun p => nvMem.read8 p) nvArgs = 1 := by
  unfold blocksCount
  have hcongr : ∀ j < 8, nvMem.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
      nvMem2.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
    intro j hj
    have hadd_lt : nvStore + STORE_BLOCKS_COUNT + j < 2 ^ 64 := by
      unfold nvStore STORE_BLOCKS_COUNT; omega
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_COUNT at hadd_lt; exact hadd_lt)]; omega
    have h3 : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE nvStore
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_BLOCKS_COUNT at hadd_lt; exact hadd_lt)]; omega
    have heq4 : nvMem.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem3.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) 1#64 _ h4
    have heq3 : nvMem3.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem2.read8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      read8_write64_outside nvMem2 (nvStore + STORE_FIXED)
        (by unfold Fits STORE_FIXED CONFIG_SIZE; decide) 1#64 _ h3
    exact heq4.trans heq3
  rw [u64At_congr rfl hcongr]
  change u64At (fun p => (nvMem1.write64 (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64).read8 p)
    (nvStore + STORE_BLOCKS_COUNT) = 1
  rw [readLE_write64 nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Fits STORE_BLOCKS_COUNT; decide)]
  decide

private theorem nvPar0 : nodeParent .mainnet (fun p => nvMem.read8 p) nvArgs 0 = 1 := by
  unfold nodeParent blockNodeAddr blocksBase
  rw [nvBo, Nat.zero_mul, Nat.add_zero]
  exact (readLE_write64 nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 1#64
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide)).trans (by decide)

private theorem nvRoot0_ne_parentRoot0 :
    nodeParentRoot .mainnet (fun p => nvMem.read8 p) nvArgs 0 ≠
      nodeRoot .mainnet (fun p => nvMem.read8 p) nvArgs 0 := by
  intro heq
  have h0 := congrArg (fun v : EthLib.Consensus.Root => v[0]) heq
  have haddr : blockNodeAddr .mainnet (fun p => nvMem.read8 p) nvArgs 0 = nvStore + STORE_FIXED := by
    unfold blockNodeAddr blocksBase; rw [nvBo, Nat.zero_mul, Nat.add_zero]
  simp only [nodeParentRoot, nodeRoot, Vector.getElem_ofFn, byteAt, haddr,
    BLOCK_NODE_PARENT_ROOT, BLOCK_NODE_ROOT, Nat.add_zero] at h0
  have hb_root : nvMem.read8 (addr (nvStore + STORE_FIXED)) = 1#8 := by
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_FIXED)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide
    have heq4 : nvMem.read8 (addr (nvStore + STORE_FIXED)) = nvMem3.read8 (addr (nvStore + STORE_FIXED)) :=
      read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) 1#64 _ h4
    have hin := read8_write64_byte nvMem2 (nvStore + STORE_FIXED)
      (by unfold Fits STORE_FIXED CONFIG_SIZE; decide) 1#64 0 (by decide)
    rw [Nat.add_zero] at hin
    exact heq4.trans (hin.trans (by decide))
  have hb_pr : nvMem.read8 (addr (nvStore + STORE_FIXED + 32)) = 0#8 := by
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide
    have h3 : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_FIXED CONFIG_SIZE; decide
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; decide
    have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide
    have heq4 : nvMem.read8 (addr (nvStore + STORE_FIXED + 32)) = nvMem3.read8 (addr (nvStore + STORE_FIXED + 32)) :=
      read8_write64_outside nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) 1#64 _ h4
    have heq3 : nvMem3.read8 (addr (nvStore + STORE_FIXED + 32)) = nvMem2.read8 (addr (nvStore + STORE_FIXED + 32)) :=
      read8_write64_outside nvMem2 (nvStore + STORE_FIXED)
        (by unfold Fits STORE_FIXED CONFIG_SIZE; decide) 1#64 _ h3
    have heq2 : nvMem2.read8 (addr (nvStore + STORE_FIXED + 32)) = nvMem1.read8 (addr (nvStore + STORE_FIXED + 32)) :=
      read8_write64_outside nvMem1 (nvStore + STORE_BLOCKS_COUNT)
        (by unfold Fits STORE_BLOCKS_COUNT; decide) 1#64 _ h2
    have heq1 : nvMem1.read8 (addr (nvStore + STORE_FIXED + 32)) = nvMem0.read8 (addr (nvStore + STORE_FIXED + 32)) :=
      read8_write64_outside nvMem0 (nvStore + STORE_BLOCKS_OFFSET)
        (by unfold Fits STORE_BLOCKS_OFFSET; decide) (BitVec.ofNat 64 STORE_FIXED) _ h1
    rw [heq4, heq3, heq2, heq1]
    have hlen_nv : nvProg.code.length = 76 := by decide
    have hnot_code : ¬(nvBase.toNat ≤ (addr (nvStore + STORE_FIXED + 32)).toNat ∧
        (addr (nvStore + STORE_FIXED + 32)).toNat < nvBase.toNat + nvProg.code.length) := by
      rw [hlen_nv]; unfold STORE_FIXED CONFIG_SIZE; decide
    have hin_store : nvStore ≤ (addr (nvStore + STORE_FIXED + 32)).toNat ∧
        (addr (nvStore + STORE_FIXED + 32)).toNat < nvStore + STORE_FIXED + blockNodeSize .mainnet := by
      unfold STORE_FIXED CONFIG_SIZE blockNodeSize; decide
    dsimp only [Arm64.Memory.read8, nvMem0]
    simp only [hnot_code, ↓reduceIte, hin_store, and_self]
  rw [hb_root, hb_pr] at h0
  cases h0

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let regs0 := (({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr nvArgs.store)).write 1#5 (addr nvArgs.node)
  let regs1 := ((regs0.write 2#5 (addr nvArgs.dependent_slot)).write 3#5 (addr nvArgs.head)).write 30#5 0x4000#64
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
  have hv : ⟨none, .mainnet, some .fulu, 0⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .mainnet, some .fulu, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩
  have hlen : nvProg.code.length = 4 * words0.size := by decide
  refine ⟨e, fun p => nvMem.read8 p, nvArgs, ?_, ⟨⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; unfold STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; exact Nat.le_refl _,
      by unfold blocksBase; rw [nvBo, nvBc]; unfold Fits blockNodeSize STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBc]; decide,
      by rw [nvBc]; decide,
      by decide,
      fun i j hi hj _ => by rw [nvBc] at hi hj; omega,
      fun i hi => by
        rw [nvBc] at hi
        have : i = 0 := by omega
        subst this
        constructor
        · intro h; rw [nvPar0] at h; cases h
        · intro h; exact absurd h nvRoot0_ne_parentRoot0⟩
  · refine
      { loaded := nvLoad
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi4 : i < 4 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            simp [e, s, regs1, regs0, argReg, argsList, IsValidDependentRoot.argsList,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, IsValidDependentRoot.argsList] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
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
            have hsz : words0.size = 19 := by decide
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

end Lantern.ARM64.lantern_is_valid_dependent_root
