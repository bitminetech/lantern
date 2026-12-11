import LanternReference.IsPastSlot
import LanternModels.ARM64.lantern_is_past_slotImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_past_slot` on ARM64 (`Armv8.0-A`, AAPCS64)
across `fulu` and `gloas` and both presets (`mainnet`, `minimal`), covering
all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_is_past_slot

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_past_slot
open Lantern.Reference
open Lantern.Reference.IsPastSlot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsPastSlot.spec
abbrev argsList := Lantern.Reference.IsPastSlot.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

private theorem words0_size : words0.size = 14 := by decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, none⟩

-- 0x00: ldr x16, [x0, #0x1a0]
private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x1a0#64)
-- 0x04: umulh x17, x1, x16
private def i1  : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 17#5) (.gpr 1#5) (.gpr 16#5) .xzr
-- 0x08: mul x3, x1, x16
private def i2  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 3#5) (.gpr 1#5) (.gpr 16#5) .xzr
-- 0x0c: cbnz x17, +0x10
private def i3  : Arm64.Instr := .cbz .W64 true (.gpr 17#5) 16#64
-- 0x10: ldr x16, [x0, #0x10]
private def i4  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x10#64)
-- 0x14: adds x3, x3, x16
private def i5  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 16#5) .LSL 0
-- 0x18: b.lo +0x8
private def i6  : Arm64.Instr := .bCond .CC 8#64
-- 0x1c: mov x3, #-1
private def i7  : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 3#5) 0#16 0
-- 0x20: ldr x16, [x0, #0x280]
private def i8  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x280#64)
-- 0x24: adds x3, x3, x16
private def i9  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 16#5) .LSL 0
-- 0x28: csinv x3, x3, xzr, lo
private def i10 : Arm64.Instr := .condSelect .W64 .CSINV (.gpr 3#5) (.gpr 3#5) .xzr .CC
-- 0x2c: cmp x2, x3
private def i11 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 3#5) .LSL 0
-- 0x30: cset x0, hi
private def i12 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 0#5) .xzr .xzr .LS
-- 0x34: ret
private def i13 : Arm64.Instr := .ret (.gpr 30#5)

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

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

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

/-! ## Step Lemmas -/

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

private theorem step_ldr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hins : ins = .ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off))
    (hrt : rt ≠ 31#5)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem umulh_val (x y : BitVec 64) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by omega
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod]
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 17#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 1#5)).toNat * (s.readReg64 (.gpr 16#5)).toNat) / 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ 17#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC, umulh_val]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 1#5)).toNat * (s.readReg64 (.gpr 16#5)).toNat) % 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  have hmul : s.readReg64 (.gpr 1#5) * s.readReg64 (.gpr 16#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 1#5)).toNat * (s.readReg64 (.gpr 16#5)).toNat) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, execDataProc3, hxzr,
    BitVec.zero_add, hmul, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = (if s.readReg64 (.gpr 17#5) ≠ 0#64 then s.pc + 16#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr 17#5) = 0#64
  · have hcond : ((s.readReg64 (.gpr 17#5) == 0#64) != true) = false := by simp [hz]
    have hs' : prog.evalInst i3 s = s.advancePC := by
      simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.advancePC, hz]
  · have hcond : ((s.readReg64 (.gpr 17#5) == 0#64) != true) = true := by simp [hz]
    have hs' : prog.evalInst i3 s = s.setPC (s.pc + 16#64) := by
      simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.setPC, hz]

private theorem step_adds_x3_x16 (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (hins : ins = .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 16#5) .LSL 0) :
    let x := s.readReg64 (.gpr 3#5)
    let y := s.readReg64 (.gpr 16#5)
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = x + y ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 16#5) .LSL 0) s =
      ((s.writeReg64 (.gpr 3#5) (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 16#5)) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 16#5)) false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
  · exact addWithCarry64_false_c _ _
  · intro k hk
    change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = (if !s.pstate.c then s.pc + 8#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i6 s =
      if ConditionHolds .CC s.pstate then s.setPC (s.pc + 8#64) else s.advancePC := rfl
  have hcond : ConditionHolds .CC s.pstate = !s.pstate.c := rfl
  rw [heval, hcond]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hval : ~~~((0#16 : BitVec 16).zeroExtend 64 <<< 0) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execMoveWide,
    hval, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i10 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i10 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) =
      (if !s.pstate.c then s.readReg64 (.gpr 3#5) else BitVec.ofNat 64 (2 ^ 64 - 1)) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : ~~~(s.readReg .W64 .xzr) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
    simp [Arm64.State.readReg, Arm64.State.readReg64]
  have hcond : ConditionHolds .CC s.pstate = !s.pstate.c := rfl
  simp only [Arm64.Program.evalInst, i10, Arm64.execInstWithSvc, execCondSelect, hcond,
    Arm64.State.readReg, Arm64.State.writeReg]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64, writeReg64_readReg64_diff _ _ _ _ hk]⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide)]
  by_cases hc : (!s.pstate.c) = true
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hxzr

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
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
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem sub_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hx := x.isLt
  have hy := y.isLt
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, beq_false_of_ne hne]

private theorem step_i11 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 2#5)
    let y := s.readReg64 (.gpr 3#5)
    let s' := prog.evalInst i11 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    s'.pstate.z = decide (x = y) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i11 s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 3#5))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 3#5))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i11 Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, sub_carry64_c _ _, sub_carry64_z _ _, ?_⟩
  intro k
  simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64]

private theorem step_i12 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i12 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) =
      (if s.pstate.c && !s.pstate.z then 1#64 else 0#64) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg .W64 .xzr = 0#64 := rfl
  have hcond : ConditionHolds .LS s.pstate = !(s.pstate.c && !s.pstate.z) := rfl
  simp only [Arm64.Program.evalInst, i12, Arm64.execInstWithSvc, execCondSelect, hcond,
    hxzr, BitVec.zero_add, Arm64.State.writeReg]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64, writeReg64_readReg64_diff _ _ _ _ hk]⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ (by decide)]
  cases s.pstate.c <;> cases s.pstate.z <;> rfl

private theorem step_i13 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i13 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i13, Arm64.execInstWithSvc]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## Access, Arithmetic & Saturation Helpers -/

private theorem dataAccesses_ldr (s : Arm64.State) (rt rn : BitVec 5) (off : BitVec 64) :
    dataAccesses (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      [⟨false, s.readReg64 (.gpr rn) + off, 8⟩] := by
  simp [dataAccesses, evalAddrMode, Arm64.MemWidth.bytes]

private theorem dataAccesses_i1 (s : Arm64.State) : dataAccesses i1 s = [] := rfl
private theorem dataAccesses_i2 (s : Arm64.State) : dataAccesses i2 s = [] := rfl
private theorem dataAccesses_i3 (s : Arm64.State) : dataAccesses i3 s = [] := rfl
private theorem dataAccesses_i5 (s : Arm64.State) : dataAccesses i5 s = [] := rfl
private theorem dataAccesses_i6 (s : Arm64.State) : dataAccesses i6 s = [] := rfl
private theorem dataAccesses_i7 (s : Arm64.State) : dataAccesses i7 s = [] := rfl
private theorem dataAccesses_i9 (s : Arm64.State) : dataAccesses i9 s = [] := rfl
private theorem dataAccesses_i10 (s : Arm64.State) : dataAccesses i10 s = [] := rfl
private theorem dataAccesses_i11 (s : Arm64.State) : dataAccesses i11 s = [] := rfl
private theorem dataAccesses_i12 (s : Arm64.State) : dataAccesses i12 s = [] := rfl
private theorem dataAccesses_i13 (s : Arm64.State) : dataAccesses i13 s = [] := rfl

private theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hle : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : x * y < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  constructor
  · intro h
    have hnat : (BitVec.ofNat 64 ((x * y) / 2 ^ 64)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at hnat
    rcases Nat.lt_or_ge (x * y) (2 ^ 64) with hlt | hge
    · exact hlt
    · have : 1 ≤ (x * y) / 2 ^ 64 := Nat.div_pos hge (by decide)
      omega
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

private def startSat (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  min (genesisTimeMs m a + a.slot * slotDurationMs m a) (2 ^ 64 - 1)

private def latestSat (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  min (startSat m a + disparity m a) (2 ^ 64 - 1)

private theorem startSat_lt (m : Lantern.Reference.Memory) (a : Args) :
    startSat m a < 2 ^ 64 := by
  unfold startSat; omega

private theorem latestSat_lt (m : Lantern.Reference.Memory) (a : Args) :
    latestSat m a < 2 ^ 64 := by
  unfold latestSat; omega

private theorem latestSat_lt_iff_isPastNat (m : Lantern.Reference.Memory) (a : Args)
    (hcur : a.current_time_ms < 2 ^ 64) :
    decide (latestSat m a < a.current_time_ms) = isPastNat m a := by
  unfold latestSat startSat isPastNat
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem fits_dur {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
  unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at h
  unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS
  omega

private theorem fits_gen {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
  unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at h
  unfold Fits STORE_GENESIS_TIME_MS
  omega

private theorem fits_disp {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
  unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at h
  unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY
  omega

private theorem canRead_store_field {m : Lantern.Reference.Memory} {a : Args} {e : Env}
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {off : Nat} (hfit : Fits (a.store + off) 8)
    (hoff : off + 8 ≤ STORE_FIXED) :
    e.state.mem.canRead (addr (a.store + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hadm.readPerm
  rw [addr_add_nat (a.store + off) j (by unfold Fits at hfit; omega)]
  change Within a.store STORE_FIXED (addr (a.store + off + j))
  dsimp only [Within, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (k : Nat) :
    mem.read64 (addr k) = BitVec.ofNat 64 (u64At m k) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm k, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (IsPastSlot.u64At_lt m k)]

/-! ## Modular Execution (`slotTime_exec`, `disp_tail_exec`) -/

private theorem slotTime_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ s1c evs1,
      DSeg e.prog e.mkEvent e.state s1c evs1 ∧
      s1c.status = .Running ∧
      s1c.mem = e.state.mem ∧
      s1c.pc = e.base + BitVec.ofNat 64 (4 * 8) ∧
      s1c.sp = e.state.sp ∧
      s1c.readReg64 (.gpr 0#5) = addr a.store ∧
      s1c.readReg64 (.gpr 2#5) = addr a.current_time_ms ∧
      s1c.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (startSat m a) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → s1c.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s1c.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s1c.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      evs1.flatMap Event.accesses =
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩]
         else
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ∧
      evs1.length =
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then 5
         else if 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a then 8
         else 7) ∧
      (∀ ev ∈ evs1, ev.low = e.state.sp ∧ ev.target = none) := by
  rcases hent with ⟨_, hstore_fit, hslot_lt, _⟩
  rcases hfix with ⟨hprog, htb, hmk, heoff⟩
  let s0 := e.state
  have hload := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [heoff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argsList, IsPastSlot.argsList, argReg] using hadm.argRegs 0 (by simp [argsList, IsPastSlot.argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.slot := by
    simpa [argsList, IsPastSlot.argsList, argReg] using hadm.argRegs 1 (by simp [argsList, IsPastSlot.argsList])
  have hx2 : s0.readReg64 (.gpr 2#5) = addr a.current_time_ms := by
    simpa [argsList, IsPastSlot.argsList, argReg] using hadm.argRegs 2 (by simp [argsList, IsPastSlot.argsList])
  have hdur_fit := fits_dur hstore_fit
  have hgen_fit := fits_gen hstore_fit
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using
      addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hadd_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
    simpa [STORE_GENESIS_TIME_MS] using
      addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hcanR_dur : s0.mem.canRead (addr (a.store + STORE_SLOT_DURATION_MS)) 8 = true :=
    canRead_store_field hadm hdur_fit (by unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega)
  have hcanR_gen : s0.mem.canRead (addr (a.store + STORE_GENESIS_TIME_MS)) 8 = true :=
    canRead_store_field hadm hgen_fit (by unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega)
  have hfetch_k : ∀ (s : Arm64.State) (k : Fin words0.size),
      s.mem = s0.mem → s.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem s.mem s.pc = Arm64.decode words0[k.val] := by
    intro s k hm hp
    rw [hm, hp, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) k
  -- Step 0: ldr x16, [x0, #0x1a0]
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [← dec0]; exact hfetch_k s0 ⟨0, by rw [words0_size]; decide⟩ rfl (by simpa [BitVec.mul_zero] using hpc0)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog i0 s0 16#5 0#5 0x1a0#64 (addr (a.store + STORE_SLOT_DURATION_MS)) rfl (by decide)
    (by rw [hx0, hadd_dur]) hcanR_dur
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, _, hs1_x16_0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs1_x16_0]; exact read64_eq_ofNat_u64At s0.mem m hadm.memory _
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs1_regs 2#5 (by decide), hx2]
  -- Step 1: umulh x17, x1, x16
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1]; exact hfetch_k s1 ⟨1, by rw [words0_size]; decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_i1 e.prog s1; rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x17_0, hs2_regs⟩ := hst1
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hslot_toNat : (addr a.slot).toNat = a.slot := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]
  have hdur_toNat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
  have hs2_x17 : s2.readReg64 (.gpr 17#5) = BitVec.ofNat 64 ((a.slot * slotDurationMs m a) / 2 ^ 64) := by
    rw [hs2_x17_0, hs1_x1, hs1_x16, hslot_toNat, hdur_toNat]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs2_regs 16#5 (by decide), hs1_x16]
  -- Step 2: mul x3, x1, x16
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2]; exact hfetch_k s2 ⟨2, by rw [words0_size]; decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_i2 e.prog s2; rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x3_0, hs3_regs⟩ := hst2
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ((a.slot * slotDurationMs m a) % 2 ^ 64) := by
    rw [hs3_x3_0, hs2_x1, hs2_x16, hslot_toNat, hdur_toNat]
  have hs3_x17 : s3.readReg64 (.gpr 17#5) = BitVec.ofNat 64 ((a.slot * slotDurationMs m a) / 2 ^ 64) := by
    rw [hs3_regs 17#5 (by decide), hs2_x17]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs 0#5 (by decide), hs2_x0]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs3_regs 2#5 (by decide), hs2_x2]
  have hs3_cs : (∀ k, 19 ≤ k → k ≤ 29 → s3.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      s3.readReg64 (argReg 18) = s0.readReg64 (argReg 18) ∧
      s3.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
    have hreg : ∀ j : BitVec 5, j ≠ 3#5 → j ≠ 17#5 → j ≠ 16#5 →
        s3.readReg64 (.gpr j) = s0.readReg64 (.gpr j) := fun j h3 h17 h16 => by
      rw [hs3_regs j h3, hs2_regs j h17, hs1_regs j h16]
    refine ⟨fun k hk1 hk2 => ?_, hreg 18#5 (by decide) (by decide) (by decide),
      hreg 30#5 (by decide) (by decide) (by decide)⟩
    have hle : BitVec.ofNat 5 k ≠ 3#5 ∧ BitVec.ofNat 5 k ≠ 17#5 ∧ BitVec.ofNat 5 k ≠ 16#5 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
        have hv := congrArg BitVec.toNat heq <;>
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at hv <;> omega
    exact hreg (BitVec.ofNat 5 k) hle.1 hle.2.1 hle.2.2
  -- Step 3: cbnz x17, +0x10
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [← dec3]; exact hfetch_k s3 ⟨3, by rw [words0_size]; decide⟩ hs3_mem hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_i3 e.prog s3; rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst3
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs, hs3_x0]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs4_regs, hs3_x2]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ((a.slot * slotDurationMs m a) % 2 ^ 64) := by
    rw [hs4_regs, hs3_x3]
  have hs4_cs : (∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      s4.readReg64 (argReg 18) = s0.readReg64 (argReg 18) ∧
      s4.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) :=
    ⟨fun k hk1 hk2 => (hs4_regs _).trans (hs3_cs.1 k hk1 hk2),
     (hs4_regs _).trans hs3_cs.2.1, (hs4_regs _).trans hs3_cs.2.2⟩
  have hev0_acc : (e.mkEvent i0 s0).accesses = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] := by
    rw [hmk]; simp only [mkEv, i0, dataAccesses_ldr, hx0, hadd_dur]
  have hev1_acc : (e.mkEvent i1 s1).accesses = [] := by rw [hmk]; rfl
  have hev2_acc : (e.mkEvent i2 s2).accesses = [] := by rw [hmk]; rfl
  have hev3_acc : (e.mkEvent i3 s3).accesses = [] := by rw [hmk]; rfl
  by_cases hov1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a
  · have hnz : s3.readReg64 (.gpr 17#5) ≠ 0#64 := by
      rw [hs3_x17, ne_eq, high_zero_iff _ _ hslot_lt (slotDurationMs_lt m a)]; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs4_pc0, ite_eq_left_of_eq_true _ _ (eq_true hnz), hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 7: mov x3, #-1
    have hf7 : e.prog.fetchMem s4.mem s4.pc = some i7 := by
      rw [← dec7]; exact hfetch_k s4 ⟨7, by rw [words0_size]; decide⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i7 s4 := ⟨_, rfl⟩
    have hst7 := step_i7 e.prog s4; rw [← hs5_eq] at hst7
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x3_0, hs5_regs⟩ := hst7
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hstart : startSat m a = 2 ^ 64 - 1 := by unfold startSat; omega
    have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (startSat m a) := by
      rw [hs5_x3_0, hstart]
    have hseg : DSeg e.prog e.mkEvent s0 s5 [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2,
        e.mkEvent i3 s3, e.mkEvent i7 s4] :=
      .step hrun0 hf0 rfl rfl hs1_eq
        (.step hs1_run hf1 rfl rfl hs2_eq
          (.step hs2_run hf2 rfl rfl hs3_eq
            (.step hs3_run hf3 rfl rfl hs4_eq
              (.step hs4_run hf7 rfl rfl hs5_eq (.nil s5)))))
    refine ⟨s5, _, hseg, by rw [hs5_run0, hs4_run], by rw [hs5_mem0, hs4_mem], hs5_pc,
      by rw [hs5_sp0, hs4_sp], by rw [hs5_regs 0#5 (by decide), hs4_x0],
      by rw [hs5_regs 2#5 (by decide), hs4_x2], hs5_x3,
      fun k hk1 hk2 => by
        have hne : BitVec.ofNat 5 k ≠ 3#5 := fun heq => by
          have := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
          omega
        exact (hs5_regs _ hne).trans (hs4_cs.1 k hk1 hk2),
      (hs5_regs 18#5 (by decide)).trans hs4_cs.2.1,
      (hs5_regs 30#5 (by decide)).trans hs4_cs.2.2, ?_, ?_, ?_⟩
    · have hev7_acc : (e.mkEvent i7 s4).accesses = [] := by rw [hmk]; rfl
      simp [hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev7_acc, hov1]
    · simp [hov1]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
      · exact ⟨rfl, rfl⟩
      · exact ⟨hs1_sp, rfl⟩
      · exact ⟨hs2_sp, rfl⟩
      · exact ⟨hs3_sp, rfl⟩
      · exact ⟨hs4_sp, rfl⟩
  · have hprod_lt : a.slot * slotDurationMs m a < 2 ^ 64 := by omega
    have hz : s3.readReg64 (.gpr 17#5) = 0#64 := by
      rw [hs3_x17, high_zero_iff _ _ hslot_lt (slotDurationMs_lt m a)]; exact hprod_lt
    have hnotz : ¬(s3.readReg64 (.gpr 17#5) ≠ 0#64) := by simp [hz]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0, ite_eq_right_of_eq_false _ _ (eq_false hnotz), hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_x3' : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (a.slot * slotDurationMs m a) := by
      rw [hs4_x3, Nat.mod_eq_of_lt hprod_lt]
    -- Step 4: ldr x16, [x0, #0x10]
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [← dec4]; exact hfetch_k s4 ⟨4, by rw [words0_size]; decide⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hst4 := step_ldr e.prog i4 s4 16#5 0#5 0x10#64 (addr (a.store + STORE_GENESIS_TIME_MS)) rfl (by decide)
      (by rw [hs4_x0, hadd_gen]) (by rw [hs4_mem]; exact hcanR_gen)
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x16_0, hs5_regs⟩ := hst4
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by rw [hs5_regs 0#5 (by decide), hs4_x0]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (a.slot * slotDurationMs m a) := by
      rw [hs5_regs 3#5 (by decide), hs4_x3']
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_x16_0, hs4_mem]; exact read64_eq_ofNat_u64At s0.mem m hadm.memory _
    have hs5_cs : (∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
        s5.readReg64 (argReg 18) = s0.readReg64 (argReg 18) ∧
        s5.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
      refine ⟨fun k hk1 hk2 => ?_, (hs5_regs 18#5 (by decide)).trans hs4_cs.2.1,
        (hs5_regs 30#5 (by decide)).trans hs4_cs.2.2⟩
      have hne : BitVec.ofNat 5 k ≠ 16#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
        omega
      exact (hs5_regs _ hne).trans (hs4_cs.1 k hk1 hk2)
    -- Step 5: adds x3, x3, x16
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [← dec5]; exact hfetch_k s5 ⟨5, by rw [words0_size]; decide⟩ hs5_mem hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hst5 := step_adds_x3_x16 e.prog i5 s5 rfl; rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x3_0, hs6_c0, hs6_regs⟩ := hst5
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hprod_toNat : (BitVec.ofNat 64 (a.slot * slotDurationMs m a)).toNat = a.slot * slotDurationMs m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod_lt]
    have hgen_toNat : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
    have hs6_c : s6.pstate.c = decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs6_c0, hs5_x3, hs5_x16, hprod_toNat, hgen_toNat]
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.store := by rw [hs6_regs 0#5 (by decide), hs5_x0]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs6_regs 2#5 (by decide), hs5_x2]
    have hs6_cs : (∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
        s6.readReg64 (argReg 18) = s0.readReg64 (argReg 18) ∧
        s6.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
      refine ⟨fun k hk1 hk2 => ?_, (hs6_regs 18#5 (by decide)).trans hs5_cs.2.1,
        (hs6_regs 30#5 (by decide)).trans hs5_cs.2.2⟩
      have hne : BitVec.ofNat 5 k ≠ 3#5 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
        omega
      exact (hs6_regs _ hne).trans (hs5_cs.1 k hk1 hk2)
    -- Step 6: b.lo +0x8
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [← dec6]; exact hfetch_k s6 ⟨6, by rw [words0_size]; decide⟩ hs6_mem hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hst6 := step_i6 e.prog s6; rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_regs⟩ := hst6
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_mem : s7.mem = s0.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.store := by rw [hs7_regs, hs6_x0]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs7_regs, hs6_x2]
    have hs7_cs : (∀ k, 19 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
        s7.readReg64 (argReg 18) = s0.readReg64 (argReg 18) ∧
        s7.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) :=
      ⟨fun k hk1 hk2 => (hs7_regs _).trans (hs6_cs.1 k hk1 hk2),
       (hs7_regs _).trans hs6_cs.2.1, (hs7_regs _).trans hs6_cs.2.2⟩
    have hev4_acc : (e.mkEvent i4 s4).accesses = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
      rw [hmk]; simp only [mkEv, i4, dataAccesses_ldr, hs4_x0, hadd_gen]
    have hev5_acc : (e.mkEvent i5 s5).accesses = [] := by rw [hmk]; rfl
    have hev6_acc : (e.mkEvent i6 s6).accesses = [] := by rw [hmk]; rfl
    by_cases hov2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a
    · have hc_t : s6.pstate.c = true := by rw [hs6_c]; exact decide_eq_true hov2
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
        rw [hs7_pc0, ite_eq_right_of_eq_false _ _ (by simp [hc_t]), hs6_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- Step 7: mov x3, #-1
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
        rw [← dec7]; exact hfetch_k s7 ⟨7, by rw [words0_size]; decide⟩ hs7_mem hs7_pc
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
      have hst7 := step_i7 e.prog s7; rw [← hs8_eq] at hst7
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x3_0, hs8_regs⟩ := hst7
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hstart : startSat m a = 2 ^ 64 - 1 := by unfold startSat; omega
      have hs8_x3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (startSat m a) := by
        rw [hs8_x3_0, hstart]
      have hseg : DSeg e.prog e.mkEvent s0 s8 [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2,
          e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7] :=
        .step hrun0 hf0 rfl rfl hs1_eq
          (.step hs1_run hf1 rfl rfl hs2_eq
            (.step hs2_run hf2 rfl rfl hs3_eq
              (.step hs3_run hf3 rfl rfl hs4_eq
                (.step hs4_run hf4 rfl rfl hs5_eq
                  (.step hs5_run hf5 rfl rfl hs6_eq
                    (.step hs6_run hf6 rfl rfl hs7_eq
                      (.step hs7_run hf7 rfl rfl hs8_eq (.nil s8))))))))
      refine ⟨s8, _, hseg, by rw [hs8_run0, hs7_run], by rw [hs8_mem0, hs7_mem], hs8_pc,
        by rw [hs8_sp0, hs7_sp], by rw [hs8_regs 0#5 (by decide), hs7_x0],
        by rw [hs8_regs 2#5 (by decide), hs7_x2], hs8_x3,
        fun k hk1 hk2 => by
          have hne : BitVec.ofNat 5 k ≠ 3#5 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
            omega
          exact (hs8_regs _ hne).trans (hs7_cs.1 k hk1 hk2),
        (hs8_regs 18#5 (by decide)).trans hs7_cs.2.1,
        (hs8_regs 30#5 (by decide)).trans hs7_cs.2.2, ?_, ?_, ?_⟩
      · have hev7_acc : (e.mkEvent i7 s7).accesses = [] := by rw [hmk]; rfl
        simp [hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hev7_acc, hov1]
      · simp [hov1, hov2]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
        · exact ⟨hs6_sp, rfl⟩
        · exact ⟨hs7_sp, rfl⟩
    · have hsum_lt : a.slot * slotDurationMs m a + genesisTimeMs m a < 2 ^ 64 := by omega
      have hc_f : s6.pstate.c = false := by rw [hs6_c]; exact decide_eq_false hov2
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs7_pc0, ite_eq_left_of_eq_true _ _ (by simp [hc_f]), hs6_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      have hstart : startSat m a = a.slot * slotDurationMs m a + genesisTimeMs m a := by
        unfold startSat; omega
      have hs7_x3 : s7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (startSat m a) := by
        rw [hs7_regs, hs6_x3_0, hs5_x3, hs5_x16, hstart, ← BitVec.ofNat_add]
      have hseg : DSeg e.prog e.mkEvent s0 s7 [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2,
          e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6] :=
        .step hrun0 hf0 rfl rfl hs1_eq
          (.step hs1_run hf1 rfl rfl hs2_eq
            (.step hs2_run hf2 rfl rfl hs3_eq
              (.step hs3_run hf3 rfl rfl hs4_eq
                (.step hs4_run hf4 rfl rfl hs5_eq
                  (.step hs5_run hf5 rfl rfl hs6_eq
                    (.step hs6_run hf6 rfl rfl hs7_eq (.nil s7)))))))
      refine ⟨s7, _, hseg, hs7_run, hs7_mem, hs7_pc, hs7_sp, hs7_x0, hs7_x2, hs7_x3,
        hs7_cs.1, hs7_cs.2.1, hs7_cs.2.2, ?_, ?_, ?_⟩
      · simp [hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hov1]
      · simp [hov1, hov2]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
        · exact ⟨hs6_sp, rfl⟩

private theorem disp_tail_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s8 : Arm64.State)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hrun8 : s8.status = .Running) (hmem8 : s8.mem = e.state.mem)
    (hpc8 : s8.pc = e.base + BitVec.ofNat 64 (4 * 8)) (hsp8 : s8.sp = e.state.sp)
    (hx0 : s8.readReg64 (.gpr 0#5) = addr a.store)
    (hx2 : s8.readReg64 (.gpr 2#5) = addr a.current_time_ms)
    (hx3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (startSat m a))
    (hcs_hi : ∀ k, 19 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hcs_18 : s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s8.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ f evs2,
      DWalk e.prog e.mkEvent 0 s8 f evs2 ∧
      (f.readReg64 (argReg 0)).toNat = expectedFlag m a ∧
      (∀ p, f.mem.read8 p = m p) ∧
      Returned e f ∧
      evs2.flatMap Event.accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      evs2.length = 6 ∧
      (∀ ev ∈ evs2, ev.low = e.state.sp ∧ ev.target = none) := by
  rcases hent with ⟨_, hstore_fit, hslot_lt, hcur_lt⟩
  rcases hfix with ⟨hprog, htb, hmk, _⟩
  have hload := hadm.loaded
  have hdisp_fit := fits_disp hstore_fit
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    simpa [STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using
      addr_add_nat a.store 640
        (by unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit; omega)
  have hcanR_disp : e.state.mem.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) 8 = true :=
    canRead_store_field hadm hdisp_fit
      (by unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED CONFIG_SIZE; omega)
  have hfetch_k : ∀ (s : Arm64.State) (k : Fin words0.size),
      s.mem = e.state.mem → s.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem s.mem s.pc = Arm64.decode words0[k.val] := by
    intro s k hm hp
    rw [hm, hp, hprog]
    exact fetch_word_at e.base words0 e.state.mem (by rw [← hprog]; exact hload) k
  -- Step 8: ldr x16, [x0, #0x280]
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [← dec8]; exact hfetch_k s8 ⟨8, by rw [words0_size]; decide⟩ hmem8 hpc8
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hst8 := step_ldr e.prog i8 s8 16#5 0#5 0x280#64 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) rfl (by decide)
    (by rw [hx0, hadd_disp]) (by rw [hmem8]; exact hcanR_disp)
  rw [← hs9_eq] at hst8
  obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, _, hs9_x16_0, hs9_regs⟩ := hst8
  have hs9_run : s9.status = .Running := by rw [hs9_run0, hrun8]
  have hs9_mem : s9.mem = e.state.mem := by rw [hs9_mem0, hmem8]
  have hs9_sp : s9.sp = e.state.sp := by rw [hs9_sp0, hsp8]
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs9_pc0, hpc8, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs9_regs 2#5 (by decide), hx2]
  have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (startSat m a) := by rw [hs9_regs 3#5 (by decide), hx3]
  have hs9_x16 : s9.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (disparity m a) := by
    rw [hs9_x16_0, hmem8]; exact read64_eq_ofNat_u64At e.state.mem m hadm.memory _
  have hs9_cs : (∀ k, 19 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s9.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs9_regs 18#5 (by decide)).trans hcs_18,
      (hs9_regs 30#5 (by decide)).trans hx30⟩
    have hne : BitVec.ofNat 5 k ≠ 16#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
      omega
    exact (hs9_regs _ hne).trans (hcs_hi k hk1 hk2)
  -- Step 9: adds x3, x3, x16
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [← dec9]; exact hfetch_k s9 ⟨9, by rw [words0_size]; decide⟩ hs9_mem hs9_pc
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hst9 := step_adds_x3_x16 e.prog i9 s9 rfl; rw [← hs10_eq] at hst9
  obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_x3_0, hs10_c0, hs10_regs⟩ := hst9
  have hs10_run : s10.status = .Running := by rw [hs10_run0, hs9_run]
  have hs10_mem : s10.mem = e.state.mem := by rw [hs10_mem0, hs9_mem]
  have hs10_sp : s10.sp = e.state.sp := by rw [hs10_sp0, hs9_sp]
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs10_pc0, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hstart_toNat : (BitVec.ofNat 64 (startSat m a)).toNat = startSat m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (startSat_lt m a)]
  have hdisp_toNat : (BitVec.ofNat 64 (disparity m a)).toNat = disparity m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (disparity_lt m a)]
  have hs10_c : s10.pstate.c = decide (2 ^ 64 ≤ startSat m a + disparity m a) := by
    rw [hs10_c0, hs9_x3, hs9_x16, hstart_toNat, hdisp_toNat]
  have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs10_regs 2#5 (by decide), hs9_x2]
  have hs10_cs : (∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s10.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs10_regs 18#5 (by decide)).trans hs9_cs.2.1,
      (hs10_regs 30#5 (by decide)).trans hs9_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 3#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
      omega
    exact (hs10_regs _ hne).trans (hs9_cs.1 k hk1 hk2)
  -- Step 10: csinv x3, x3, xzr, lo
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [← dec10]; exact hfetch_k s10 ⟨10, by rw [words0_size]; decide⟩ hs10_mem hs10_pc
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hst10 := step_i10 e.prog s10; rw [← hs11_eq] at hst10
  obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_x3_0, hs11_regs⟩ := hst10
  have hs11_run : s11.status = .Running := by rw [hs11_run0, hs10_run]
  have hs11_mem : s11.mem = e.state.mem := by rw [hs11_mem0, hs10_mem]
  have hs11_sp : s11.sp = e.state.sp := by rw [hs11_sp0, hs10_sp]
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs11_x3 : s11.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (latestSat m a) := by
    by_cases hov3 : 2 ^ 64 ≤ startSat m a + disparity m a
    · have hlat : latestSat m a = 2 ^ 64 - 1 := by unfold latestSat; omega
      have hc : s10.pstate.c = true := by rw [hs10_c]; exact decide_eq_true hov3
      rw [hs11_x3_0, ite_eq_right_of_eq_false _ _ (by simp [hc]), hlat]
    · have hlat : latestSat m a = startSat m a + disparity m a := by unfold latestSat; omega
      have hc : s10.pstate.c = false := by rw [hs10_c]; exact decide_eq_false hov3
      rw [hs11_x3_0, ite_eq_left_of_eq_true _ _ (by simp [hc]), hs10_x3_0, hs9_x3, hs9_x16, hlat, ← BitVec.ofNat_add]
  have hs11_x2 : s11.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs11_regs 2#5 (by decide), hs10_x2]
  have hs11_cs : (∀ k, 19 ≤ k → k ≤ 29 → s11.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s11.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s11.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs11_regs 18#5 (by decide)).trans hs10_cs.2.1,
      (hs11_regs 30#5 (by decide)).trans hs10_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 3#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
      omega
    exact (hs11_regs _ hne).trans (hs10_cs.1 k hk1 hk2)
  -- Step 11: cmp x2, x3
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [← dec11]; exact hfetch_k s11 ⟨11, by rw [words0_size]; decide⟩ hs11_mem hs11_pc
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hst11 := step_i11 e.prog s11; rw [← hs12_eq] at hst11
  obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, hs12_c0, hs12_z0, hs12_regs⟩ := hst11
  have hs12_run : s12.status = .Running := by rw [hs12_run0, hs11_run]
  have hs12_mem : s12.mem = e.state.mem := by rw [hs12_mem0, hs11_mem]
  have hs12_sp : s12.sp = e.state.sp := by rw [hs12_sp0, hs11_sp]
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hs12_pc0, hs11_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hcur_toNat : (addr a.current_time_ms).toNat = a.current_time_ms := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]
  have hlat_toNat : (BitVec.ofNat 64 (latestSat m a)).toNat = latestSat m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (latestSat_lt m a)]
  have hs12_hi : (s12.pstate.c && !s12.pstate.z) = isPastNat m a := by
    rw [hs12_c0, hs12_z0, hs11_x2, hs11_x3, ← latestSat_lt_iff_isPastNat m a hcur_lt]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    rw [hcur_toNat, hlat_toNat]
    constructor
    · rintro ⟨hle, hne⟩
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hcur_toNat, hlat_toNat, heq])) hne
    · intro hlt
      exact ⟨Nat.le_of_lt hlt, fun heq => by
        have := congrArg BitVec.toNat heq
        rw [hcur_toNat, hlat_toNat] at this; omega⟩
  have hs12_cs : (∀ k, 19 ≤ k → k ≤ 29 → s12.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s12.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s12.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
    ⟨fun k hk1 hk2 => (hs12_regs _).trans (hs11_cs.1 k hk1 hk2),
     (hs12_regs _).trans hs11_cs.2.1, (hs12_regs _).trans hs11_cs.2.2⟩
  -- Step 12: cset x0, hi
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [← dec12]; exact hfetch_k s12 ⟨12, by rw [words0_size]; decide⟩ hs12_mem hs12_pc
  obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have hst12 := step_i12 e.prog s12; rw [← hs13_eq] at hst12
  obtain ⟨hs13_pc0, hs13_mem0, hs13_run0, hs13_sp0, hs13_x0_0, hs13_regs⟩ := hst12
  have hs13_run : s13.status = .Running := by rw [hs13_run0, hs12_run]
  have hs13_mem : s13.mem = e.state.mem := by rw [hs13_mem0, hs12_mem]
  have hs13_sp : s13.sp = e.state.sp := by rw [hs13_sp0, hs12_sp]
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
    rw [hs13_pc0, hs12_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs13_x0 : s13.readReg64 (.gpr 0#5) = if isPastNat m a then 1#64 else 0#64 := by
    rw [hs13_x0_0, hs12_hi]
  have hs13_cs : (∀ k, 19 ≤ k → k ≤ 29 → s13.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s13.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s13.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs13_regs 18#5 (by decide)).trans hs12_cs.2.1,
      (hs13_regs 30#5 (by decide)).trans hs12_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 0#5 := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this
      omega
    exact (hs13_regs _ hne).trans (hs12_cs.1 k hk1 hk2)
  -- Step 13: ret
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [← dec13]; exact hfetch_k s13 ⟨13, by rw [words0_size]; decide⟩ hs13_mem hs13_pc
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  have hst13 := step_i13 e.prog s13; rw [← hf_eq] at hst13
  obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst13
  have hf_run : f.status = .Running := by rw [hf_run0, hs13_run]
  have hwalk : DWalk e.prog e.mkEvent 0 s8 f
      [e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10,
       e.mkEvent i11 s11, e.mkEvent i12 s12, e.mkEvent i13 s13] :=
    dwalk_flat_step_eq hrun8 hf8 rfl rfl hs9_eq
      (dwalk_flat_step_eq hs9_run hf9 rfl rfl hs10_eq
        (dwalk_flat_step_eq hs10_run hf10 rfl rfl hs11_eq
          (dwalk_flat_step_eq hs11_run hf11 rfl rfl hs12_eq
            (dwalk_flat_step_eq hs12_run hf12 rfl rfl hs13_eq
              (by rw [hf_eq]; exact DWalk.last hs13_run hf13 rfl (by rw [← hf_eq]; exact hf_run))))))
  refine ⟨f, _, hwalk, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · change (f.readReg64 (.gpr 0#5)).toNat = expectedFlag m a
    rw [hf_regs, hs13_x0, expectedFlag_eq m a hslot_lt hcur_lt]
    cases isPastNat m a <;> decide
  · intro p; rw [hf_mem0, hs13_mem, hadm.memory]
  · refine ⟨by rw [hf_pc0, hs13_cs.2.2]; rfl, by rw [hf_sp0, hs13_sp],
      fun k hk1 hk2 => (hf_regs _).trans (hs13_cs.1 k hk1 hk2),
      (hf_regs _).trans hs13_cs.2.1⟩
  · have hev8_acc : (e.mkEvent i8 s8).accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
      rw [hmk]; simp only [mkEv, i8, dataAccesses_ldr, hx0, hadd_disp]
    have hev9_acc : (e.mkEvent i9 s9).accesses = [] := by rw [hmk]; rfl
    have hev10_acc : (e.mkEvent i10 s10).accesses = [] := by rw [hmk]; rfl
    have hev11_acc : (e.mkEvent i11 s11).accesses = [] := by rw [hmk]; rfl
    have hev12_acc : (e.mkEvent i12 s12).accesses = [] := by rw [hmk]; rfl
    have hev13_acc : (e.mkEvent i13 s13).accesses = [] := by rw [hmk]; rfl
    simp [hev8_acc, hev9_acc, hev10_acc, hev11_acc, hev12_acc, hev13_acc]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
    · exact ⟨hsp8, rfl⟩
    · exact ⟨hs9_sp, rfl⟩
    · exact ⟨hs10_sp, rfl⟩
    · exact ⟨hs11_sp, rfl⟩
    · exact ⟨hs12_sp, rfl⟩
    · exact ⟨hs13_sp, rfl⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩]
         else
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩,
           ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩]) ∧
      evs.length =
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then 11
         else if 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a then 14
         else 13) ∧
      calls e evs = [] ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  have hstore_fit := hent.2.1
  have hdur_fit := fits_dur hstore_fit
  have hgen_fit := fits_gen hstore_fit
  have hdisp_fit := fits_disp hstore_fit
  obtain ⟨s1c, evs1, hseg, hrun1, hmem1, hpc1, hsp1, hx0_1, hx2_1, hx3_1,
    hcs_hi_1, hcs_18_1, hx30_1, hacc1, hlen1, hsp_tgt1⟩ := slotTime_exec e m a hent hfix hadm
  obtain ⟨f, evs2, hdw2, hret_val, hmem_f, hret_f, hacc2, hlen2, hsp_tgt2⟩ :=
    disp_tail_exec e m a s1c hent hfix hadm hrun1 hmem1 hpc1 hsp1 hx0_1 hx2_1 hx3_1 hcs_hi_1 hcs_18_1 hx30_1
  have hdw := hseg.toDWalk hdw2
  have hacc : (evs1 ++ evs2).flatMap Event.accesses =
      (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then
        [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
         ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩]
       else
        [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩,
         ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩]) := by
    rw [List.flatMap_append, hacc1, hacc2]
    split <;> simp
  have hlen : (evs1 ++ evs2).length =
      (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then 11
       else if 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a then 14
       else 13) := by
    rw [List.length_append, hlen1, hlen2]
    split <;> first | omega | (split <;> omega)
  have hcalls : calls e (evs1 ++ evs2) = [] := by
    apply calls_eq_nil_of_all
    intro ev hev
    rw [List.mem_append] at hev
    rcases hev with hev | hev
    · exact (hsp_tgt1 ev hev).2
    · exact (hsp_tgt2 ev hev).2
  have hstk : stackUse e (evs1 ++ evs2) = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    rw [List.mem_append] at hev
    rcases hev with hev | hev
    · exact (hsp_tgt1 ev hev).1
    · exact (hsp_tgt2 ev hev).1
  have hwr : dataBytes e true (evs1 ++ evs2) = [] := by
    dsimp only [dataBytes]
    rw [hacc]
    split <;> rfl
  have hrd : ∀ p ∈ dataBytes e false (evs1 ++ evs2), spec.readable m a p := by
    intro p hp
    dsimp only [dataBytes] at hp
    rw [hacc] at hp
    have hp1 := (List.mem_filter.mp hp).1
    by_cases hov1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a
    · simp only [hov1, ↓reduceIte, List.filter_cons, beq_self_eq_true, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · have h_w := within_of_add hdur_fit hj
        change Within a.store STORE_FIXED (addr (a.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j)
        simp only [Within, STORE_FIXED, STORE_SLOT_DURATION_MS, STORE_CONFIG,
          CONFIG_SLOT_DURATION_MS, CONFIG_SIZE] at h_w ⊢
        omega
      · have h_w := within_of_add hdisp_fit hj
        change Within a.store STORE_FIXED (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j)
        simp only [Within, STORE_FIXED, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, CONFIG_SIZE] at h_w ⊢
        omega
    · simp only [hov1, ↓reduceIte, List.filter_cons, beq_self_eq_true, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · have h_w := within_of_add hdur_fit hj
        change Within a.store STORE_FIXED (addr (a.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j)
        simp only [Within, STORE_FIXED, STORE_SLOT_DURATION_MS, STORE_CONFIG,
          CONFIG_SLOT_DURATION_MS, CONFIG_SIZE] at h_w ⊢
        omega
      · have h_w := within_of_add hgen_fit hj
        change Within a.store STORE_FIXED (addr (a.store + STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j)
        simp only [Within, STORE_FIXED, STORE_GENESIS_TIME_MS, STORE_CONFIG, CONFIG_SIZE] at h_w ⊢
        omega
      · have h_w := within_of_add hdisp_fit hj
        change Within a.store STORE_FIXED (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j)
        simp only [Within, STORE_FIXED, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, CONFIG_SIZE] at h_w ⊢
        omega
  have hsteps_le : (evs1 ++ evs2).length ≤ stepBound m a := by
    rw [hlen]; unfold stepBound; split <;> first | omega | (split <;> omega)
  refine ⟨f, evs1 ++ evs2, hdw, hacc, hlen, hcalls, ?_, hret_f⟩
  refine
    { result := ⟨hmem_f, by dsimp only [project]; exact hret_val⟩
      writes := fun p hp => by dsimp only [project] at hp; rw [hwr] at hp; cases hp
      reads := fun p hp => Or.inl (hrd p hp)
      unchanged := fun p _ _ _ => by dsimp only [project]; exact hmem_f p
      rollback := fun _ p hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
      stack := by dsimp only [project]; rw [hstk]; simp [spec, IsPastSlot.spec]
      steps := by dsimp only [project]; exact hsteps_le
      effects := rfl }

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, _, _, _, hguar, hret⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 → readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w := by
    intro w
    induction w with
    | zero => intro k _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hwithin : spec.readable m₁ a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        unfold Within
        unfold Fits at hfit
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + off + k < 2 ^ 64)]
        omega
      have hb := hagree _ hwithin
      have htail := ih (k + 1) (by omega)
      rw [show a.store + off + (k + 1) = a.store + off + k + 1 by omega] at htail
      rw [hb, htail]
  exact hstep 8 0 (by omega)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hsame hpub hex1 hex2
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htb_eq, _, hsb_eq, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq, hsb_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htb_eq])
    rw [hstk, himg]
  obtain ⟨evs₁, hdw₁, hr₁⟩ := hex1
  obtain ⟨evs₂, hdw₂, hr₂⟩ := hex2
  obtain ⟨f1', evs1', hdw1', hacc1, hlen1, hcalls1, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', evs2', hdw2', hacc2, hlen2, hcalls2, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw2'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p :=
    fun p hp => hpub p hp (by simp [spec, IsPastSlot.spec])
  have hdur_eq : slotDurationMs m₁ a = slotDurationMs m₂ a :=
    u64At_eq_of_readable_eq hagree
      (by unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega) hent1.2.1
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_eq_of_readable_eq hagree (by unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hent1.2.1
  rw [hr₁, hr₂]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [dataBytes]
    rw [hacc1, hacc2, hdur_eq, hfilt_eq]
  · dsimp only [dataBytes]
    rw [hacc1, hacc2, hdur_eq, hfilt_eq]
  · rw [hcalls1, hcalls2]
  · rw [hlen1, hlen2, hdur_eq, hgen_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 10, 200000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED then
          some (some Perm.ro, 0#8)
        else
          none }
  let regs0 := (({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.store)).write 1#5 (addr a.slot)
  let regs1 := (regs0.write 2#5 (addr a.current_time_ms)).write 30#5 0x4000#64
  let s : Arm64.State :=
    { regs := regs1
      pc := base
      sp := 0x10000#64
      pstate := {}
      mem := mem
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
  have hlen : prog.code.length = 4 * words0.size := by decide
  have hcm := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hsz : words0.size = 14 := words0_size
    have hi56 : i < 56 := by omega
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb0 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi56 _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  refine ⟨e, fun p => mem.read8 p, a, ⟨by decide,
    by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide,
    by decide, by decide⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  refine
    { loaded := hloaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, s, regs1, regs0, argReg, argsList, IsPastSlot.argsList, a, addr,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, IsPastSlot.argsList, a] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [stack, e, s] at hp; omega
      dataApart := fun _ hw => False.elim hw
      stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 4 * words0.size)
          have hsz : words0.size = 14 := words0_size
          omega
        have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
          dsimp only [mem]
          simp [hnot_code, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide
      writePerm := fun _ hw => False.elim hw }

end Lantern.ARM64.lantern_is_past_slot
