import LanternReference.IsGasLimitTargetCompatible
import LanternModels.ARM64.lantern_is_gas_limit_target_compatibleImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_gas_limit_target_compatible` on ARM64 (`Armv8.0-A`,
AAPCS64) across `gloas` (`mainnet`, `minimal`), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_is_gas_limit_target_compatible

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_gas_limit_target_compatible
open Lantern.Reference
open Lantern.Reference.IsGasLimitTargetCompatible
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

abbrev Args := Lantern.Reference.IsGasLimitTargetCompatible.Args
abbrev spec := Lantern.Reference.IsGasLimitTargetCompatible.spec
abbrev argsList := Lantern.Reference.IsGasLimitTargetCompatible.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 15

private theorem words0_size : words0.size = 20 := by decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, none⟩

private abbrev i0  : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 0#5) 10 63
private abbrev i1  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 3#5) (.gpr 3#5) 1#12 false
private abbrev i2  : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 3#5) (.gpr 3#5) .xzr .CS
private abbrev i3  : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 4#5) (.gpr 0#5) (.gpr 3#5) .LSL 0
private abbrev i4  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 5#5) (.gpr 0#5) (.gpr 3#5) .LSL 0
private abbrev i5  : Arm64.Instr := .bCond .CS 52#64
private abbrev i6  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 4#5) .LSL 0
private abbrev i7  : Arm64.Instr := .bCond .CC 20#64
private abbrev i8  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 5#5) .LSL 0
private abbrev i9  : Arm64.Instr := .bCond .HI 20#64
private abbrev i10 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 2#5) .LSL 0
private abbrev i11 : Arm64.Instr := .b 16#64
private abbrev i12 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 4#5) .LSL 0
private abbrev i13 : Arm64.Instr := .b 8#64
private abbrev i14 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 5#5) .LSL 0
private abbrev i15 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 1#5) .xzr .xzr .NE
private abbrev i16 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private abbrev i17 : Arm64.Instr := .ret (.gpr 30#5)
private abbrev i18 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private abbrev i19 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec12 : Arm64.decode words0[12] = some i12 := by decide
private theorem dec13 : Arm64.decode words0[13] = some i13 := by decide
private theorem dec14 : Arm64.decode words0[14] = some i14 := by decide
private theorem dec15 : Arm64.decode words0[15] = some i15 := by decide
private theorem dec16 : Arm64.decode words0[16] = some i16 := by decide
private theorem dec17 : Arm64.decode words0[17] = some i17 := by decide
private theorem dec18 : Arm64.decode words0[18] = some i18 := by decide
private theorem dec19 : Arm64.decode words0[19] = some i19 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop := HasImage e

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Arm64.State
  admissible e m a :=
    fixEnv e ∧
    Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m
  stack := Lantern.Proofs.ARM64.Contract.stack
  exec := Exec
  returned e f :=
    Returned e f ∧
    okFlagMatches (e.state.readReg64 (argReg 0)) (e.state.readReg64 (argReg 1))
      (e.state.readReg64 (argReg 2)) (f.readReg64 (argReg 1))
  samePublic := SamePublic

private theorem fetchAt (e : Env) (mem : Arm64.Memory) (idx : Fin 20)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hLoad : e.prog.CodeLoaded mem) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx.val)) =
      some (match idx.val with
        | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | 4 => i4
        | 5 => i5 | 6 => i6 | 7 => i7 | 8 => i8 | 9 => i9
        | 10 => i10 | 11 => i11 | 12 => i12 | 13 => i13 | 14 => i14
        | 15 => i15 | 16 => i16 | 17 => i17 | 18 => i18 | _ => i19) := by
  rw [hProg] at hLoad ⊢
  rw [fetch_word_at e.base words0 mem hLoad ⟨idx.val, by rw [words0_size]; exact idx.isLt⟩]
  rcases idx with ⟨v, hv⟩
  match v with
  | 0 => exact dec0 | 1 => exact dec1 | 2 => exact dec2 | 3 => exact dec3 | 4 => exact dec4
  | 5 => exact dec5 | 6 => exact dec6 | 7 => exact dec7 | 8 => exact dec8 | 9 => exact dec9
  | 10 => exact dec10 | 11 => exact dec11 | 12 => exact dec12 | 13 => exact dec13 | 14 => exact dec14
  | 15 => exact dec15 | 16 => exact dec16 | 17 => exact dec17 | 18 => exact dec18 | 19 => exact dec19
  | _ + 20 => omega

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1; exact dwalk_flat_step hrun hfetch hret hcall hrest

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

/-! ## Arithmetic & PSTATE Lemmas -/

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt; have hy := y.isLt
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

private theorem addWithCarry64_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, ite_true, BitVec.zeroExtend, BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64; dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    have hx := x.isLt; have hy := y.isLt
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, beq_false_of_ne hne]

private theorem addWithCarry64_false_sum (x y : BitVec 64) :
    (0#65 + (y.setWidth 65 + x.setWidth 65)).toNat = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hy65 : (y.setWidth 65).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hinner : (y.setWidth 65 + x.setWidth 65).toNat = y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, show (0#65 : BitVec 65).toNat = 0 from rfl, hinner, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_false_res (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  simp only [AddWithCarry64, ite_false, Bool.false_eq_true, BitVec.zeroExtend, BitVec.truncate]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, addWithCarry64_false_sum, BitVec.toNat_add]

private theorem addWithCarry64_false_c (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).msb = decide (2 ^ 64 ≤ x.toNat + y.toNat)
  rw [BitVec.msb_eq_decide, addWithCarry64_false_sum]

/-! ## Step Lemmas -/

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 0#5) >>> 10 ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 3#5) (s.readReg64 (.gpr 0#5) >>> 10)).readReg64 (.gpr 3#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  · intro k hk
    change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) - 1#64 ∧
    s'.pstate.c = decide (1 ≤ (s.readReg64 (.gpr 3#5)).toNat) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 3#5) (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (~~~1#64) true).1).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_sub_res]
  · change (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (~~~1#64) true).2.c = _
    rw [addWithCarry64_sub_c]; rfl
  · intro k hk
    change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 3#5) = (if s.pstate.c then s.readReg64 (.gpr 3#5) else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 3#5) (if ConditionHolds .CS s.pstate then s.readReg64 (.gpr 3#5) else s.readReg64 .xzr)).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
    simp [ConditionHolds]; rfl
  · intro k hk
    change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 0#5) - s.readReg64 (.gpr 3#5) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst i3 s =
      (s.writeReg64 (.gpr 4#5) (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (~~~(s.readReg64 (.gpr 3#5))) true).1).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [Arm64.State.advancePC, Arm64.State.readReg64]
    change (s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 4#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_sub_res]
  · intro k hk
    simp only [Arm64.State.advancePC, Arm64.State.readReg64]
    change (s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 3#5) ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 0#5)).toNat + (s.readReg64 (.gpr 3#5)).toNat) ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst i4 s =
      ((s.writeReg64 (.gpr 5#5) (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 3#5)) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 3#5)) false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.readReg64]
    change (s.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 5#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
  · simp [Arm64.State.advancePC, Arm64.State.setPState, addWithCarry64_false_c]
  · intro k hk
    simp only [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.readReg64]
    change (s.writeReg64 (.gpr 5#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_cmp (prog : Arm64.Program) (rn rm : BitVec 5) (s : Arm64.State) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat) ∧
    s'.pstate.z = decide (s.readReg64 (.gpr rn) = s.readReg64 (.gpr rm)) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, addWithCarry64_sub_c _ _, addWithCarry64_sub_z _ _, ?_, rfl, rfl, rfl⟩
  intro k; simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64]

private theorem step_bCond (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bCond c off) s
    s'.pc = (if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  unfold Arm64.Program.evalInst Arm64.execInstWithSvc
  by_cases hc : ConditionHolds c s.pstate = true
  · simp [hc, Arm64.State.setPC, Arm64.State.readReg64]
  · have hcf : ConditionHolds c s.pstate = false := Bool.eq_false_iff.mpr hc
    simp [hcf, Arm64.State.advancePC, Arm64.State.readReg64]

private theorem step_b (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.b off) s
    s'.pc = s.pc + off ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem step_i15 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i15 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 1#5) = (if s.pstate.z then 1#64 else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 1#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 1#5) (if ConditionHolds .NE s.pstate then s.readReg64 .xzr else s.readReg64 .xzr + 1#64)).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
    have hz : s.readReg64 .xzr = 0#64 := rfl
    rw [hz]
    cases h : s.pstate.z <;> simp [ConditionHolds, h]
  · intro k hk
    change (s.writeReg64 (.gpr 1#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_movz_x0 (imm : BitVec 16) (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) s =
      (s.writeReg64 (.gpr 0#5) (imm.zeroExtend 64)).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execMoveWide
    simp [Arm64.State.writeReg, BitVec.shiftLeft_zero]
  rw [heval]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [Arm64.State.advancePC, Arm64.State.readReg64]
    change (s.writeReg64 (.gpr 0#5) _).readReg64 (.gpr 0#5) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  · intro k hk
    simp only [Arm64.State.advancePC, Arm64.State.readReg64]
    change (s.writeReg64 (.gpr 0#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_eq_nat (p : BitVec 64) :
    (if decide (1 ≤ (p >>> 10).toNat) then p >>> 10 - 1#64 else 0#64) =
      BitVec.ofNat 64 (maxStep p.toNat) := by
  have hshr : (p >>> 10).toNat = p.toNat / 1024 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  unfold maxStep
  by_cases hz : p.toNat / 1024 = 0
  · simp [hshr, hz]
  · have hge1 : 1 ≤ p.toNat / 1024 := Nat.pos_of_ne_zero hz
    have hlt : p.toNat / 1024 < 2 ^ 64 := by have := p.isLt; omega
    simp only [hshr, hge1, decide_true, ↓reduceIte]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa [hshr] using hge1))]
    rw [hshr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]

private theorem bv_eq_iff_toNat (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    decide (x = BitVec.ofNat 64 n) = (x.toNat == n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-! ## Execution Simulation -/

private theorem cs_ne_temp {k : Nat} (h19 : 19 ≤ k) (h29 : k ≤ 29) :
    BitVec.ofNat 5 k ≠ 0#5 ∧ BitVec.ofNat 5 k ≠ 1#5 ∧ BitVec.ofNat 5 k ≠ 3#5 ∧
    BitVec.ofNat 5 k ≠ 4#5 ∧ BitVec.ofNat 5 k ≠ 5#5 ∧ BitVec.ofNat 5 k ≠ 30#5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hk := congrArg BitVec.toNat h <;>
    simp only [BitVec.toNat_ofNat] at hk <;> omega

private noncomputable def traceLen (a : Args) : Nat :=
  if 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat then 8
  else if a.targetGasLimit.toNat < minGasLimit a.parentGasLimit.toNat then 13
  else if maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat then 14
  else 15

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (_hload : e.prog.CodeLoaded e.state.mem) :
    ∃ (f : Arm64.State) (evs : List Event),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Lantern.Proofs.ARM64.Contract.project e f evs =
        { status := if maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW
          after := m
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := traceLen a } ∧
      evs.length ≤ stepBound m a ∧
      Returned e f ∧
      okFlagMatches (e.state.readReg64 (argReg 0)) (e.state.readReg64 (argReg 1))
        (e.state.readReg64 (argReg 2)) (f.readReg64 (argReg 1)) := by
  obtain ⟨hprog, _, hmkEv, hent⟩ := himg
  have hmem_eq : (fun p => e.state.mem.read8 p) = m := funext hadm.memory
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hadm.pc, hent]
  have hx0 : e.state.readReg64 (.gpr 0#5) = a.parentGasLimit.toBitVec := by
    have h : e.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.parentGasLimit.toNat :=
      hadm.argRegs 0 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.parentGasLimit.toNat < 2 ^ 64 := a.parentGasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have hx1 : e.state.readReg64 (.gpr 1#5) = a.gasLimit.toBitVec := by
    have h : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.gasLimit.toNat :=
      hadm.argRegs 1 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.gasLimit.toNat < 2 ^ 64 := a.gasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have hx2 : e.state.readReg64 (.gpr 2#5) = a.targetGasLimit.toBitVec := by
    have h : e.state.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.targetGasLimit.toNat :=
      hadm.argRegs 2 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.targetGasLimit.toNat < 2 ^ 64 := a.targetGasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl

  -- Steps 0..5
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have h0 := step_i0 e.prog e.state; rw [← hs1_eq] at h0
  obtain ⟨hs1_pc0, hs1_x3, hs1_other, hs1_mem, hs1_sp, hs1_st⟩ := h0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have h1 := step_i1 e.prog s1; rw [← hs2_eq] at h1
  obtain ⟨hs2_pc0, hs2_x3, hs2_c, hs2_other, hs2_mem, hs2_sp, hs2_st⟩ := h1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have h2 := step_i2 e.prog s2; rw [← hs3_eq] at h2
  obtain ⟨hs3_pc0, hs3_x3, hs3_other, hs3_mem, hs3_sp, hs3_st⟩ := h2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  have hs3_x0 : s3.readReg64 (.gpr 0#5) = e.state.readReg64 (.gpr 0#5) :=
    (hs3_other 0#5 (by decide)).trans ((hs2_other 0#5 (by decide)).trans (hs1_other 0#5 (by decide)))
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = e.state.readReg64 (.gpr 1#5) :=
    (hs3_other 1#5 (by decide)).trans ((hs2_other 1#5 (by decide)).trans (hs1_other 1#5 (by decide)))
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = e.state.readReg64 (.gpr 2#5) :=
    (hs3_other 2#5 (by decide)).trans ((hs2_other 2#5 (by decide)).trans (hs1_other 2#5 (by decide)))
  have hs3_x3_val : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := by
    rw [hs3_x3, hs2_c, hs2_x3, hs1_x3, hx0]
    exact step_eq_nat a.parentGasLimit.toBitVec

  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have h3 := step_i3 e.prog s3; rw [← hs4_eq] at h3
  obtain ⟨hs4_pc0, hs4_x4, hs4_other, hs4_mem, hs4_sp, hs4_st⟩ := h3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have h4 := step_i4 e.prog s4; rw [← hs5_eq] at h4
  obtain ⟨hs5_pc0, hs5_x5, hs5_c, hs5_other, hs5_mem, hs5_sp, hs5_st⟩ := h4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  have hs5_x0 : s5.readReg64 (.gpr 0#5) = e.state.readReg64 (.gpr 0#5) :=
    (hs5_other 0#5 (by decide)).trans ((hs4_other 0#5 (by decide)).trans hs3_x0)
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = e.state.readReg64 (.gpr 1#5) :=
    (hs5_other 1#5 (by decide)).trans ((hs4_other 1#5 (by decide)).trans hs3_x1)
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = e.state.readReg64 (.gpr 2#5) :=
    (hs5_other 2#5 (by decide)).trans ((hs4_other 2#5 (by decide)).trans hs3_x2)
  have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) :=
    (hs5_other 3#5 (by decide)).trans ((hs4_other 3#5 (by decide)).trans hs3_x3_val)
  have hs5_x4 : s5.readReg64 (.gpr 4#5) =
      e.state.readReg64 (.gpr 0#5) - BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := by
    rw [hs5_other 4#5 (by decide), hs4_x4, hs3_x0, hs3_x3_val]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = e.state.readReg64 (.gpr 0#5) :=
    (hs4_other 0#5 (by decide)).trans hs3_x0
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) :=
    (hs4_other 3#5 (by decide)).trans hs3_x3_val
  have hs5_x5_val : s5.readReg64 (.gpr 5#5) =
      e.state.readReg64 (.gpr 0#5) + BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) := by
    rw [hs5_x5, hs4_x0, hs4_x3]
  have hs5_c_eq : s5.pstate.c = decide (2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat) := by
    rw [hs5_c, hs4_x0, hs4_x3, hx0]
    have hpn : a.parentGasLimit.toBitVec.toNat = a.parentGasLimit.toNat := rfl
    have hstep_lt : maxStep a.parentGasLimit.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (maxStep_le _) a.parentGasLimit.toBitVec.isLt
    have hstep_lt' : maxStep a.parentGasLimit.toBitVec.toNat < 2 ^ 64 := by simpa [hpn] using hstep_lt
    have hr2 : (BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat)).toNat = maxStep a.parentGasLimit.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt]
    rw [hpn, hr2]; rfl

  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have h5 := step_bCond e.prog .CS 52#64 s5; rw [← hs6_eq] at h5
  obtain ⟨hs6_pc0, hs6_ps, hs6_other, hs6_mem, hs6_sp, hs6_st⟩ := h5

  have hs5_mem_eq : s5.mem = e.state.mem := hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans hs1_mem)))
  have hs6_mem_eq : s6.mem = e.state.mem := hs6_mem.trans hs5_mem_eq
  have hs5_sp_eq : s5.sp = e.state.sp := hs5_sp.trans (hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp)))
  have hs6_sp_eq : s6.sp = e.state.sp := hs6_sp.trans hs5_sp_eq
  have hs5_st_eq : s5.status = .Running := hs5_st.trans (hs4_st.trans (hs3_st.trans (hs2_st.trans (hs1_st.trans hadm.running))))
  have hs6_st_eq : s6.status = .Running := hs6_st.trans hs5_st_eq
  have hs6_pres : ∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun k h19 h29 => by
    obtain ⟨_, _, hk3, hk4, hk5, _⟩ := cs_ne_temp h19 h29
    dsimp only [argReg]
    rw [hs6_other _, hs5_other _ hk5, hs4_other _ hk4, hs3_other _ hk3, hs2_other _ hk3, hs1_other _ hk3]
  have hs6_x30 : s6.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [hs6_other 30#5, hs5_other 30#5 (by decide), hs4_other 30#5 (by decide),
      hs3_other 30#5 (by decide), hs2_other 30#5 (by decide), hs1_other 30#5 (by decide)]

  let preEvs : List Event :=
    [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]
  have hpre_seg : DSeg e.prog e.mkEvent e.state s6 preEvs := by
    have hl := hadm.loaded
    exact DSeg.step hadm.running (by rw [hpc0]; exact fetchAt e e.state.mem ⟨0, by decide⟩ hprog hl) rfl rfl hs1_eq <|
      DSeg.step (hs1_st.trans hadm.running) (by rw [hs1_pc, hs1_mem]; exact fetchAt e e.state.mem ⟨1, by decide⟩ hprog hl) rfl rfl hs2_eq <|
      DSeg.step (hs2_st.trans (hs1_st.trans hadm.running)) (by rw [hs2_pc, hs2_mem, hs1_mem]; exact fetchAt e e.state.mem ⟨2, by decide⟩ hprog hl) rfl rfl hs3_eq <|
      DSeg.step (hs3_st.trans (hs2_st.trans (hs1_st.trans hadm.running))) (by rw [hs3_pc, hs3_mem, hs2_mem, hs1_mem]; exact fetchAt e e.state.mem ⟨3, by decide⟩ hprog hl) rfl rfl hs4_eq <|
      DSeg.step (hs4_st.trans (hs3_st.trans (hs2_st.trans (hs1_st.trans hadm.running)))) (by rw [hs4_pc, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact fetchAt e e.state.mem ⟨4, by decide⟩ hprog hl) rfl rfl hs5_eq <|
      DSeg.step hs5_st_eq (by rw [hs5_pc, hs5_mem_eq]; exact fetchAt e e.state.mem ⟨5, by decide⟩ hprog hl) rfl rfl hs6_eq (.nil s6)

  by_cases hov : 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat
  · -- Overflow path -> 18, 19
    have hnot : ¬(maxGasLimit a.parentGasLimit.toNat < 2 ^ 64) := by omega
    have hholds : ConditionHolds .CS s5.pstate = true := by simp [ConditionHolds, hs5_c_eq, hov]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
      rw [hs6_pc0, hholds]; simp only [↓reduceIte, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i18 s6 := ⟨_, rfl⟩
    have h6 := step_movz_x0 4#16 e.prog s6; rw [← hs7_eq] at h6
    obtain ⟨hs7_pc0, hs7_x0, hs7_other, hs7_mem, hs7_sp, hs7_st⟩ := h6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem_eq : s7.mem = e.state.mem := hs7_mem.trans hs6_mem_eq
    have hs7_sp_eq : s7.sp = e.state.sp := hs7_sp.trans hs6_sp_eq
    have hs7_st_eq : s7.status = .Running := hs7_st.trans hs6_st_eq
    let s8 := e.prog.evalInst i19 s7
    have hs8_pc : s8.pc = s7.readReg64 (.gpr 30#5) := rfl
    have hs8_mem : s8.mem = e.state.mem := hs7_mem_eq
    have hs8_sp : s8.sp = e.state.sp := hs7_sp_eq
    have hs8_st : s8.status = .Running := hs7_st_eq
    have hl := hadm.loaded
    have htail : DWalk e.prog e.mkEvent 0 s6 s8 [e.mkEvent i18 s6, e.mkEvent i19 s7] :=
      dwalk_flat_step_eq hs6_st_eq (by rw [hs6_pc, hs6_mem_eq]; exact fetchAt e e.state.mem ⟨18, by decide⟩ hprog hl) rfl rfl hs7_eq <|
      DWalk.last hs7_st_eq (by rw [hs7_pc, hs7_mem_eq]; exact fetchAt e e.state.mem ⟨19, by decide⟩ hprog hl) rfl hs8_st
    let evs := preEvs ++ [e.mkEvent i18 s6, e.mkEvent i19 s7]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state s8 evs := hpre_seg.toDWalk htail
    have hnoacc : ∀ ev ∈ evs, ev.accesses = [] := by
      intro ev hev
      dsimp only [evs, preEvs] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
        (rw [hmkEv]; rfl)
    have hnotgt : ∀ ev ∈ evs, ev.target = none := by
      intro ev hev
      dsimp only [evs, preEvs] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
        (rw [hmkEv]; rfl)
    have hsp_all : ∀ ev ∈ evs, ev.low = e.state.sp := by
      intro ev hev
      dsimp only [evs, preEvs] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
      · rw [hmkEv]; rfl
      · rw [hmkEv]; exact hs1_sp
      · rw [hmkEv]; exact hs2_sp.trans hs1_sp
      · rw [hmkEv]; exact hs3_sp.trans (hs2_sp.trans hs1_sp)
      · rw [hmkEv]; exact hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))
      · rw [hmkEv]; exact hs5_sp_eq
      · rw [hmkEv]; exact hs6_sp_eq
      · rw [hmkEv]; exact hs7_sp_eq
    refine ⟨s8, evs, hwalk, ?_, ?_, ?_, ?_⟩
    · unfold Lantern.Proofs.ARM64.Contract.project
      rw [dataBytes_eq_nil_of_all e false evs hnoacc, dataBytes_eq_nil_of_all e true evs hnoacc,
        calls_eq_nil_of_all e evs hnotgt, stackUse_eq_zero_of_sp e evs hsp_all]
      have hs8_x0 : s8.readReg64 (argReg 0) = 4#64 := by
        change s7.readReg64 (.gpr 0#5) = 4#64
        rw [hs7_x0]; rfl
      rw [hs8_x0]
      simp [hs8_mem, hmem_eq, hnot, Status.INVALID_OVERFLOW, evs, preEvs, traceLen, hov]
    · simp [evs, preEvs, stepBound]
    · refine ⟨?_, hs8_sp, ?_, ?_⟩
      · rw [hs8_pc]; change s7.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
        rw [hs7_other 30#5 (by decide), hs6_x30]
      · intro k h19 h29
        obtain ⟨hk0, _, _, _, _, _⟩ := cs_ne_temp h19 h29
        change s7.readReg64 (argReg k) = e.state.readReg64 (argReg k)
        exact (hs7_other _ hk0).trans (hs6_pres k h19 h29)
      · change s7.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
        rw [hs7_other 18#5 (by decide), hs6_other 18#5, hs5_other 18#5 (by decide),
          hs4_other 18#5 (by decide), hs3_other 18#5 (by decide), hs2_other 18#5 (by decide), hs1_other 18#5 (by decide)]
    · apply okFlagMatches_of_overflow
      simpa [argReg, hx0] using hov

  · -- Non-overflow path
    have hlt : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 := by omega
    have hholds : ConditionHolds .CS s5.pstate = false := by simp [ConditionHolds, hs5_c_eq, hlt]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hholds]; simp only [Bool.false_eq_true, ↓reduceIte, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hpn : a.parentGasLimit.toBitVec.toNat = a.parentGasLimit.toNat := rfl
    have hplt : a.parentGasLimit.toNat < 2 ^ 64 := a.parentGasLimit.toBitVec.isLt
    have hstep_le := maxStep_le a.parentGasLimit.toNat
    have hstep_lt : maxStep a.parentGasLimit.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hstep_le hplt
    have hstep_lt' : maxStep a.parentGasLimit.toBitVec.toNat < 2 ^ 64 := by simpa [hpn] using hstep_lt
    have hmin_lt : minGasLimit a.parentGasLimit.toNat < 2 ^ 64 := by
      unfold minGasLimit; omega
    have hx4_nat : (s6.readReg64 (.gpr 4#5)).toNat = minGasLimit a.parentGasLimit.toNat := by
      rw [hs6_other 4#5, hs5_x4, hx0]
      have hle : BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) ≤ a.parentGasLimit.toBitVec := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt, hpn]; exact hstep_le
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt, hpn]; rfl
    have hx5_nat : (s6.readReg64 (.gpr 5#5)).toNat = maxGasLimit a.parentGasLimit.toNat := by
      rw [hs6_other 5#5, hs5_x5_val, hx0, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [hpn]
      rw [Nat.mod_eq_of_lt hstep_lt, Nat.mod_eq_of_lt (by simpa [maxGasLimit] using hlt)]; rfl
    have hx4_eq : s6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (minGasLimit a.parentGasLimit.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [hx4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt])
    have hx5_eq : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (maxGasLimit a.parentGasLimit.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [hx5_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])

    -- Step 6: cmp x2, x4; Step 7: b.lo +20
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have h6 := step_cmp e.prog 2#5 4#5 s6; rw [← hs7_eq] at h6
    obtain ⟨hs7_pc0, hs7_c, _, hs7_other, hs7_mem, hs7_sp, hs7_st⟩ := h6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    have h7 := step_bCond e.prog .CC 20#64 s7; rw [← hs8_eq] at h7
    obtain ⟨hs8_pc0, hs8_ps, hs8_other, hs8_mem, hs8_sp, hs8_st⟩ := h7
    have hs8_mem_eq : s8.mem = e.state.mem := hs8_mem.trans (hs7_mem.trans hs6_mem_eq)
    have hs8_sp_eq : s8.sp = e.state.sp := hs8_sp.trans (hs7_sp.trans hs6_sp_eq)
    have hs8_st_eq : s8.status = .Running := hs8_st.trans (hs7_st.trans hs6_st_eq)
    have hs8_pres : ∀ k, 19 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun k h19 h29 => by
      dsimp only [argReg]; rw [hs8_other _, hs7_other _]; exact hs6_pres k h19 h29
    have hs8_x30 : s8.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs8_other 30#5, hs7_other 30#5, hs6_x30]
    have hs8_x18 : s8.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5) := by
      rw [hs8_other 18#5, hs7_other 18#5, hs6_other 18#5, hs5_other 18#5 (by decide),
        hs4_other 18#5 (by decide), hs3_other 18#5 (by decide), hs2_other 18#5 (by decide), hs1_other 18#5 (by decide)]

    have hmid1_seg : DSeg e.prog e.mkEvent s6 s8 [e.mkEvent i6 s6, e.mkEvent i7 s7] := by
      have hl := hadm.loaded
      exact DSeg.step hs6_st_eq (by rw [hs6_pc, hs6_mem_eq]; exact fetchAt e e.state.mem ⟨6, by decide⟩ hprog hl) rfl rfl hs7_eq <|
        DSeg.step (hs7_st.trans hs6_st_eq) (by rw [hs7_pc, hs7_mem, hs6_mem_eq]; exact fetchAt e e.state.mem ⟨7, by decide⟩ hprog hl) rfl rfl hs8_eq (.nil s8)

    -- Common tail helper from pc = 15 (s_t) with s_t.pstate.z = expectedFlagNat ...
    have run_tail : ∀ (sT : Arm64.State) (evsPre : List Event),
        DSeg e.prog e.mkEvent e.state sT evsPre →
        evsPre.length + 3 = traceLen a →
        sT.status = .Running → sT.mem = e.state.mem → sT.sp = e.state.sp →
        sT.pc = e.base + BitVec.ofNat 64 (4 * 15) →
        sT.pstate.z = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat →
        sT.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) →
        sT.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5) →
        (∀ k, 19 ≤ k → k ≤ 29 → sT.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
        (∀ ev ∈ evsPre, ev.accesses = []) →
        (∀ ev ∈ evsPre, ev.target = none) →
        (∀ ev ∈ evsPre, ev.low = e.state.sp) →
        ∃ (f : Arm64.State) (evs : List Event),
          DWalk e.prog e.mkEvent 0 e.state f evs ∧
          Lantern.Proofs.ARM64.Contract.project e f evs =
            { status := Status.OK
              after := m
              reads := []
              writes := []
              calls := []
              effects := []
              stack := 0
              steps := traceLen a } ∧
          evs.length ≤ stepBound m a ∧
          Returned e f ∧
          okFlagMatches (e.state.readReg64 (argReg 0)) (e.state.readReg64 (argReg 1))
            (e.state.readReg64 (argReg 2)) (f.readReg64 (argReg 1)) := by
      intro sT evsPre hseg hlenT hstT hmemT hspT hpcT hzT h30T h18T hpresT haccT hcallT hlowT
      obtain ⟨sA, hsA_eq⟩ : ∃ sA, sA = e.prog.evalInst i15 sT := ⟨_, rfl⟩
      have hA := step_i15 e.prog sT; rw [← hsA_eq] at hA
      obtain ⟨hsA_pc0, hsA_x1, hsA_other, hsA_mem, hsA_sp, hsA_st⟩ := hA
      have hsA_pc : sA.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
        rw [hsA_pc0, hpcT, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      obtain ⟨sB, hsB_eq⟩ : ∃ sB, sB = e.prog.evalInst i16 sA := ⟨_, rfl⟩
      have hB := step_movz_x0 0#16 e.prog sA; rw [← hsB_eq] at hB
      obtain ⟨hsB_pc0, hsB_x0, hsB_other, hsB_mem, hsB_sp, hsB_st⟩ := hB
      have hsB_pc : sB.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
        rw [hsB_pc0, hsA_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hsB_mem_eq : sB.mem = e.state.mem := hsB_mem.trans (hsA_mem.trans hmemT)
      have hsB_sp_eq : sB.sp = e.state.sp := hsB_sp.trans (hsA_sp.trans hspT)
      have hsB_st_eq : sB.status = .Running := hsB_st.trans (hsA_st.trans hstT)
      let f := e.prog.evalInst i17 sB
      have hl := hadm.loaded
      have htail : DWalk e.prog e.mkEvent 0 sT f [e.mkEvent i15 sT, e.mkEvent i16 sA, e.mkEvent i17 sB] :=
        dwalk_flat_step_eq hstT (by rw [hpcT, hmemT]; exact fetchAt e e.state.mem ⟨15, by decide⟩ hprog hl) rfl rfl hsA_eq <|
        dwalk_flat_step_eq (hsA_st.trans hstT) (by rw [hsA_pc, hsA_mem, hmemT]; exact fetchAt e e.state.mem ⟨16, by decide⟩ hprog hl) rfl rfl hsB_eq <|
        DWalk.last hsB_st_eq (by rw [hsB_pc, hsB_mem_eq]; exact fetchAt e e.state.mem ⟨17, by decide⟩ hprog hl) rfl hsB_st_eq
      let evs := evsPre ++ [e.mkEvent i15 sT, e.mkEvent i16 sA, e.mkEvent i17 sB]
      have hwalk := hseg.toDWalk htail
      have hnoacc : ∀ ev ∈ evs, ev.accesses = [] := by
        intro ev hev
        rcases List.mem_append.mp hev with h1 | h2
        · exact haccT ev h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl <;> (rw [hmkEv]; rfl)
      have hnotgt : ∀ ev ∈ evs, ev.target = none := by
        intro ev hev
        rcases List.mem_append.mp hev with h1 | h2
        · exact hcallT ev h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl <;> (rw [hmkEv]; rfl)
      have hsp_all : ∀ ev ∈ evs, ev.low = e.state.sp := by
        intro ev hev
        rcases List.mem_append.mp hev with h1 | h2
        · exact hlowT ev h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl
          · rw [hmkEv]; exact hspT
          · rw [hmkEv]; exact hsA_sp.trans hspT
          · rw [hmkEv]; exact hsB_sp_eq
      refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_⟩
      · unfold Lantern.Proofs.ARM64.Contract.project
        rw [dataBytes_eq_nil_of_all e false evs hnoacc, dataBytes_eq_nil_of_all e true evs hnoacc,
          calls_eq_nil_of_all e evs hnotgt, stackUse_eq_zero_of_sp e evs hsp_all]
        have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by
          change sB.readReg64 (.gpr 0#5) = 0#64; rw [hsB_x0]; rfl
        have hlen_eq : evs.length = traceLen a := by simp [evs, hlenT]
        rw [hf_x0, hlen_eq]
        have hf_mem : f.mem = e.state.mem := hsB_mem_eq
        simp [hf_mem, hmem_eq, Status.OK]
      · have hlen_eq : evs.length = traceLen a := by simp [evs, hlenT]
        rw [hlen_eq]; unfold traceLen stepBound
        split; decide; split; decide; split <;> decide
      · refine ⟨?_, hsB_sp_eq, ?_, ?_⟩
        · change sB.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
          rw [hsB_other 30#5 (by decide), hsA_other 30#5 (by decide), h30T]
        · intro k h19 h29
          obtain ⟨hk0, hk1, _, _, _, _⟩ := cs_ne_temp h19 h29
          change sB.readReg64 (argReg k) = e.state.readReg64 (argReg k)
          exact (hsB_other _ hk0).trans ((hsA_other _ hk1).trans (hpresT k h19 h29))
        · change sB.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
          rw [hsB_other 18#5 (by decide), hsA_other 18#5 (by decide), h18T]
      · apply okFlagMatches_of_ok
        · simpa [argReg, hx0] using hlt
        · have hf_x1 : f.readReg64 (argReg 1) = sA.readReg64 (.gpr 1#5) := by
            change sB.readReg64 (.gpr 1#5) = sA.readReg64 (.gpr 1#5)
            exact hsB_other 1#5 (by decide)
          rw [hf_x1, hsA_x1, hzT]
          simp [argReg, hx0, hx1, hx2]

    by_cases hlow : a.targetGasLimit.toNat < minGasLimit a.parentGasLimit.toNat
    · -- target < min -> 12, 13 -> 15
      have hholds_low : ConditionHolds .CC s7.pstate = true := by
        have htn : a.targetGasLimit.toBitVec.toNat = a.targetGasLimit.toNat := rfl
        simp only [ConditionHolds, hs7_c, hs6_other 2#5, hs5_x2, hx2, hx4_nat, htn]
        simp [hlow]
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
        rw [hs8_pc0, hholds_low]; simp only [↓reduceIte, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = e.prog.evalInst i12 s8 := ⟨_, rfl⟩
      have h8 := step_cmp e.prog 1#5 4#5 s8; rw [← hs9_eq] at h8
      obtain ⟨hs9_pc0, _, hs9_z, hs9_other, hs9_mem, hs9_sp, hs9_st⟩ := h8
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
        rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = e.prog.evalInst i13 s9 := ⟨_, rfl⟩
      have h9 := step_b e.prog 8#64 s9; rw [← hs10_eq] at h9
      obtain ⟨hs10_pc0, hs10_ps, hs10_other, hs10_mem, hs10_sp, hs10_st⟩ := h9
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
        rw [hs10_pc0, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs10_z : s10.pstate.z = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
        rw [hs10_ps, hs9_z, hs8_other 1#5, hs8_other 4#5, hs7_other 1#5, hs7_other 4#5,
          hs6_other 1#5, hs5_x1, hx1, hx4_eq]
        unfold expectedFlagNat; simp only [hlow, ↓reduceIte]; exact bv_eq_iff_toNat _ hmin_lt
      have hl := hadm.loaded
      have hmid2_seg : DSeg e.prog e.mkEvent s8 s10 [e.mkEvent i12 s8, e.mkEvent i13 s9] :=
        DSeg.step hs8_st_eq (by rw [hs8_pc, hs8_mem_eq]; exact fetchAt e e.state.mem ⟨12, by decide⟩ hprog hl) rfl rfl hs9_eq <|
        DSeg.step (hs9_st.trans hs8_st_eq) (by rw [hs9_pc, hs9_mem, hs8_mem_eq]; exact fetchAt e e.state.mem ⟨13, by decide⟩ hprog hl) rfl rfl hs10_eq (.nil s10)
      have hseg_all : DSeg e.prog e.mkEvent e.state s10 (preEvs ++ [e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i12 s8, e.mkEvent i13 s9]) := by
        -- combine DSeg via DSeg.trans
        have combine : ∀ {a b c : Arm64.State} {l1 l2}, DSeg e.prog e.mkEvent a b l1 → DSeg e.prog e.mkEvent b c l2 → DSeg e.prog e.mkEvent a c (l1 ++ l2) := by
          intro a b c l1 l2 h1 h2
          induction h1 with
          | nil _ => exact h2
          | step r f nr nc hs ih1 ih2 => exact DSeg.step r f nr nc hs (ih2 h2)
        simpa [List.append_assoc] using combine hpre_seg (combine hmid1_seg hmid2_seg)
      obtain ⟨f, evs, hwalk, hproj, hlen, hret, hflag⟩ := run_tail s10 _ hseg_all
        (by simp [preEvs, traceLen, hov, hlow])
        (hs10_st.trans (hs9_st.trans hs8_st_eq))
        (hs10_mem.trans (hs9_mem.trans hs8_mem_eq))
        (hs10_sp.trans (hs9_sp.trans hs8_sp_eq))
        hs10_pc hs10_z
        (by rw [hs10_other 30#5, hs9_other 30#5, hs8_x30])
        (by rw [hs10_other 18#5, hs9_other 18#5, hs8_x18])
        (fun k h19 h29 => by dsimp only [argReg]; rw [hs10_other _, hs9_other _]; exact hs8_pres k h19 h29)
        (fun ev hev => by
          dsimp only [preEvs] at hev
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmkEv]; rfl))
        (fun ev hev => by
          dsimp only [preEvs] at hev
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmkEv]; rfl))
        (fun ev hev => by
          dsimp only [preEvs] at hev
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hmkEv]; rfl
          · rw [hmkEv]; exact hs1_sp
          · rw [hmkEv]; exact hs2_sp.trans hs1_sp
          · rw [hmkEv]; exact hs3_sp.trans (hs2_sp.trans hs1_sp)
          · rw [hmkEv]; exact hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))
          · rw [hmkEv]; exact hs5_sp_eq
          · rw [hmkEv]; exact hs6_sp_eq
          · rw [hmkEv]; exact hs7_sp.trans hs6_sp_eq
          · rw [hmkEv]; exact hs8_sp_eq
          · rw [hmkEv]; exact hs9_sp.trans hs8_sp_eq)
      refine ⟨f, evs, hwalk, ?_, hlen, hret, hflag⟩
      rw [hproj]; simp [hlt]

    · -- target >= min -> 8, 9
      have hholds_low : ConditionHolds .CC s7.pstate = false := by
        have htn : a.targetGasLimit.toBitVec.toNat = a.targetGasLimit.toNat := rfl
        have hle_min : minGasLimit a.parentGasLimit.toNat ≤ a.targetGasLimit.toNat := by omega
        simp only [ConditionHolds, hs7_c, hs6_other 2#5, hs5_x2, hx2, hx4_nat, htn]
        simp [hle_min]
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs8_pc0, hholds_low]; simp only [Bool.false_eq_true, ↓reduceIte, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
      have h8 := step_cmp e.prog 2#5 5#5 s8; rw [← hs9_eq] at h8
      obtain ⟨hs9_pc0, hs9_c, hs9_z, hs9_other, hs9_mem, hs9_sp, hs9_st⟩ := h8
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
      have h9 := step_bCond e.prog .HI 20#64 s9; rw [← hs10_eq] at h9
      obtain ⟨hs10_pc0, hs10_ps, hs10_other, hs10_mem, hs10_sp, hs10_st⟩ := h9
      have hs10_mem_eq : s10.mem = e.state.mem := hs10_mem.trans (hs9_mem.trans hs8_mem_eq)
      have hs10_sp_eq : s10.sp = e.state.sp := hs10_sp.trans (hs9_sp.trans hs8_sp_eq)
      have hs10_st_eq : s10.status = .Running := hs10_st.trans (hs9_st.trans hs8_st_eq)
      have hs10_pres : ∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun k h19 h29 => by
        dsimp only [argReg]; rw [hs10_other _, hs9_other _]; exact hs8_pres k h19 h29
      have hs10_x30 : s10.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        rw [hs10_other 30#5, hs9_other 30#5, hs8_x30]
      have hs10_x18 : s10.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5) := by
        rw [hs10_other 18#5, hs9_other 18#5, hs8_x18]
      have hl := hadm.loaded
      have hmid2_seg : DSeg e.prog e.mkEvent s8 s10 [e.mkEvent i8 s8, e.mkEvent i9 s9] :=
        DSeg.step hs8_st_eq (by rw [hs8_pc, hs8_mem_eq]; exact fetchAt e e.state.mem ⟨8, by decide⟩ hprog hl) rfl rfl hs9_eq <|
        DSeg.step (hs9_st.trans hs8_st_eq) (by rw [hs9_pc, hs9_mem, hs8_mem_eq]; exact fetchAt e e.state.mem ⟨9, by decide⟩ hprog hl) rfl rfl hs10_eq (.nil s10)

      have combine : ∀ {a b c : Arm64.State} {l1 l2}, DSeg e.prog e.mkEvent a b l1 → DSeg e.prog e.mkEvent b c l2 → DSeg e.prog e.mkEvent a c (l1 ++ l2) := by
        intro a b c l1 l2 h1 h2
        induction h1 with
        | nil _ => exact h2
        | step r f nr nc hs ih1 ih2 => exact DSeg.step r f nr nc hs (ih2 h2)

      have hs9_hi : ConditionHolds .HI s9.pstate = decide (maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat) := by
        have htn : a.targetGasLimit.toBitVec.toNat = a.targetGasLimit.toNat := rfl
        simp only [ConditionHolds, hs9_c, hs9_z, hs8_other 2#5, hs8_other 5#5, hs7_other 2#5, hs7_other 5#5,
          hs6_other 2#5, hs5_x2, hx2, hx5_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, htn]
        have hlt_t := a.targetGasLimit.toBitVec.isLt
        by_cases hh : maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat
        · have hle : maxGasLimit a.parentGasLimit.toNat ≤ a.targetGasLimit.toNat := by omega
          have hne : a.targetGasLimit.toBitVec ≠ BitVec.ofNat 64 (maxGasLimit a.parentGasLimit.toNat) := by
            intro heq
            have := congrArg BitVec.toNat heq
            have htn : a.targetGasLimit.toBitVec.toNat = a.targetGasLimit.toNat := rfl
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, htn] at this
            omega
          simp [hh, hle, hne]
        · by_cases heq : a.targetGasLimit.toNat = maxGasLimit a.parentGasLimit.toNat
          · have hbv : a.targetGasLimit.toBitVec = BitVec.ofNat 64 (maxGasLimit a.parentGasLimit.toNat) := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact heq
            simp [hh, hbv]
          · have hlt2 : ¬(maxGasLimit a.parentGasLimit.toNat ≤ a.targetGasLimit.toNat) := by omega
            simp [hh, hlt2]

      by_cases hhigh : maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat
      · -- target > max -> 14 -> 15
        have hholds_high : ConditionHolds .HI s9.pstate = true := by rw [hs9_hi, decide_eq_true hhigh]
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
          rw [hs10_pc0, hholds_high]; simp only [↓reduceIte, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = e.prog.evalInst i14 s10 := ⟨_, rfl⟩
        have h10 := step_cmp e.prog 1#5 5#5 s10; rw [← hs11_eq] at h10
        obtain ⟨hs11_pc0, _, hs11_z, hs11_other, hs11_mem, hs11_sp, hs11_st⟩ := h10
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
          rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs11_z : s11.pstate.z = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
          rw [hs11_z, hs10_other 1#5, hs10_other 5#5, hs9_other 1#5, hs9_other 5#5,
            hs8_other 1#5, hs8_other 5#5, hs7_other 1#5, hs7_other 5#5, hs6_other 1#5, hs5_x1, hx1, hx5_eq]
          unfold expectedFlagNat; simp only [hlow, hhigh, ↓reduceIte]; exact bv_eq_iff_toNat _ hlt
        have hmid3_seg : DSeg e.prog e.mkEvent s10 s11 [e.mkEvent i14 s10] :=
          DSeg.step hs10_st_eq (by rw [hs10_pc, hs10_mem_eq]; exact fetchAt e e.state.mem ⟨14, by decide⟩ hprog hl) rfl rfl hs11_eq (.nil s11)
        have hseg_all := combine hpre_seg (combine hmid1_seg (combine hmid2_seg hmid3_seg))
        obtain ⟨f, evs, hwalk, hproj, hlen, hret, hflag⟩ := run_tail s11 _ hseg_all
          (by simp [preEvs, traceLen, hov, hlow, hhigh])
          (hs11_st.trans hs10_st_eq)
          (hs11_mem.trans hs10_mem_eq)
          (hs11_sp.trans hs10_sp_eq)
          hs11_pc hs11_z
          (by rw [hs11_other 30#5, hs10_x30])
          (by rw [hs11_other 18#5, hs10_x18])
          (fun k h19 h29 => by dsimp only [argReg]; rw [hs11_other _]; exact hs10_pres k h19 h29)
          (fun ev hev => by
            dsimp only [preEvs] at hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmkEv]; rfl))
          (fun ev hev => by
            dsimp only [preEvs] at hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmkEv]; rfl))
          (fun ev hev => by
            dsimp only [preEvs] at hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hmkEv]; rfl
            · rw [hmkEv]; exact hs1_sp
            · rw [hmkEv]; exact hs2_sp.trans hs1_sp
            · rw [hmkEv]; exact hs3_sp.trans (hs2_sp.trans hs1_sp)
            · rw [hmkEv]; exact hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))
            · rw [hmkEv]; exact hs5_sp_eq
            · rw [hmkEv]; exact hs6_sp_eq
            · rw [hmkEv]; exact hs7_sp.trans hs6_sp_eq
            · rw [hmkEv]; exact hs8_sp_eq
            · rw [hmkEv]; exact hs9_sp.trans hs8_sp_eq
            · rw [hmkEv]; exact hs10_sp_eq)
        refine ⟨f, evs, hwalk, ?_, hlen, hret, hflag⟩
        rw [hproj]; simp [hlt]

      · -- target in [min, max] -> 10, 11 -> 15
        have hholds_high : ConditionHolds .HI s9.pstate = false := by rw [hs9_hi, decide_eq_false hhigh]
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
          rw [hs10_pc0, hholds_high]; simp only [Bool.false_eq_true, ↓reduceIte, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
        have h10 := step_cmp e.prog 1#5 2#5 s10; rw [← hs11_eq] at h10
        obtain ⟨hs11_pc0, _, hs11_z, hs11_other, hs11_mem, hs11_sp, hs11_st⟩ := h10
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
          rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
        have h11 := step_b e.prog 16#64 s11; rw [← hs12_eq] at h11
        obtain ⟨hs12_pc0, hs12_ps, hs12_other, hs12_mem, hs12_sp, hs12_st⟩ := h11
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
          rw [hs12_pc0, hs11_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs12_z : s12.pstate.z = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
          rw [hs12_ps, hs11_z, hs10_other 1#5, hs10_other 2#5, hs9_other 1#5, hs9_other 2#5,
            hs8_other 1#5, hs8_other 2#5, hs7_other 1#5, hs7_other 2#5, hs6_other 1#5, hs6_other 2#5,
            hs5_x1, hs5_x2, hx1, hx2]
          unfold expectedFlagNat; simp only [hlow, hhigh, ↓reduceIte]; rw [show a.targetGasLimit.toBitVec = BitVec.ofNat 64 a.targetGasLimit.toNat from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt a.targetGasLimit.toBitVec.isLt).symm)]; exact bv_eq_iff_toNat _ a.targetGasLimit.toBitVec.isLt
        have hmid3_seg : DSeg e.prog e.mkEvent s10 s12 [e.mkEvent i10 s10, e.mkEvent i11 s11] :=
          DSeg.step hs10_st_eq (by rw [hs10_pc, hs10_mem_eq]; exact fetchAt e e.state.mem ⟨10, by decide⟩ hprog hl) rfl rfl hs11_eq <|
          DSeg.step (hs11_st.trans hs10_st_eq) (by rw [hs11_pc, hs11_mem, hs10_mem_eq]; exact fetchAt e e.state.mem ⟨11, by decide⟩ hprog hl) rfl rfl hs12_eq (.nil s12)
        have hseg_all := combine hpre_seg (combine hmid1_seg (combine hmid2_seg hmid3_seg))
        obtain ⟨f, evs, hwalk, hproj, hlen, hret, hflag⟩ := run_tail s12 _ hseg_all
          (by simp [preEvs, traceLen, hov, hlow, hhigh])
          (hs12_st.trans (hs11_st.trans hs10_st_eq))
          (hs12_mem.trans (hs11_mem.trans hs10_mem_eq))
          (hs12_sp.trans (hs11_sp.trans hs10_sp_eq))
          hs12_pc hs12_z
          (by rw [hs12_other 30#5, hs11_other 30#5, hs10_x30])
          (by rw [hs12_other 18#5, hs11_other 18#5, hs10_x18])
          (fun k h19 h29 => by dsimp only [argReg]; rw [hs12_other _, hs11_other _]; exact hs10_pres k h19 h29)
          (fun ev hev => by
            dsimp only [preEvs] at hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmkEv]; rfl))
          (fun ev hev => by
            dsimp only [preEvs] at hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hmkEv]; rfl))
          (fun ev hev => by
            dsimp only [preEvs] at hev
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hmkEv]; rfl
            · rw [hmkEv]; exact hs1_sp
            · rw [hmkEv]; exact hs2_sp.trans hs1_sp
            · rw [hmkEv]; exact hs3_sp.trans (hs2_sp.trans hs1_sp)
            · rw [hmkEv]; exact hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp))
            · rw [hmkEv]; exact hs5_sp_eq
            · rw [hmkEv]; exact hs6_sp_eq
            · rw [hmkEv]; exact hs7_sp.trans hs6_sp_eq
            · rw [hmkEv]; exact hs8_sp_eq
            · rw [hmkEv]; exact hs9_sp.trans hs8_sp_eq
            · rw [hmkEv]; exact hs10_sp_eq
            · rw [hmkEv]; exact hs11_sp.trans hs10_sp_eq)
        refine ⟨f, evs, hwalk, ?_, hlen, hret, hflag⟩
        rw [hproj]; simp [hlt]

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm⟩
  obtain ⟨f, evs, hw, hproj, hlen, hret, hflag⟩ := eval_fn e m a hfix hadm hadm.loaded
  refine ⟨⟨f, Lantern.Proofs.ARM64.Contract.project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw hw'
  rw [hproj', hproj]
  refine ⟨?_, hret, hflag⟩
  refine
    { result := ?_
      writes := fun _ hp => by cases hp
      reads := fun _ hp => by cases hp
      unchanged := fun _ _ _ _ => rfl
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun _ hc => by cases hc
      stack := by simp [spec]
      steps := by dsimp only; unfold traceLen stepBound; split; decide; split; decide; split <;> decide
      effects := rfl }
  dsimp only [spec, IsGasLimitTargetCompatible.spec]
  by_cases hlt : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64
  · rw [result_ok hlt]; simp [hlt]
  · rw [result_overflow (by omega)]; simp [hlt]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ _ _ ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ _ _ hex1 hex2
  obtain ⟨evs1, hw1, hp1⟩ := hex1
  obtain ⟨evs2, hw2, hp2⟩ := hex2
  obtain ⟨f1', evs1', hwalk1, hproj1, _⟩ := eval_fn e₁ m₁ a hfix1 hadm1 hadm1.loaded
  obtain ⟨f2', evs2', hwalk2, hproj2, _⟩ := eval_fn e₂ m₂ a hfix2 hadm2 hadm2.loaded
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2
  rw [hp1, hp2, hproj1, hproj2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨10000000, 10000000, 10000000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let regs0 := (({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 a.parentGasLimit.toBitVec).write
    1#5 a.gasLimit.toBitVec
  let regs1 := (regs0.write 2#5 a.targetGasLimit.toBitVec).write 30#5 0x4000#64
  let s : Arm64.State :=
    { regs := regs1
      pc := base
      sp := 0x10000#64
      pstate := {}
      mem := codeMem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hloaded : prog.CodeLoaded codeMem := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  refine ⟨e, fun p => codeMem.read8 p, a, trivial, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  refine
    { loaded := hloaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := by simpa [argsList, IsGasLimitTargetCompatible.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, s, regs1, regs0, argReg, argsList, IsGasLimitTargetCompatible.argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        dsimp only [argsList, IsGasLimitTargetCompatible.argsList] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [Lantern.Proofs.ARM64.Contract.stack, e, s] at hp; omega
      dataApart := fun _ hw => False.elim hw
      stackPerm := fun p hp => by simp [Lantern.Proofs.ARM64.Contract.stack, e, s] at hp; omega
      readPerm := fun _ hr => False.elim hr
      writePerm := fun _ hw => False.elim hw }

end Lantern.ARM64.lantern_is_gas_limit_target_compatible
