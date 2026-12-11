import LanternReference.IsFutureSlot
import LanternModels.ARM64.lantern_is_future_slotImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_future_slot` on ARM64
(`Armv8.0-A`, AAPCS64) across all 8 forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 supported OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_is_future_slot

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_future_slot
open Lantern.Reference
open Lantern.Reference.IsFutureSlot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsFutureSlot.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

private theorem words0_size : words0.size = 14 := by decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses i s
    target := if isCall i then some s.pc else none }

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 56 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 416#64)
private def i1  : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 17#5) (.gpr 1#5) (.gpr 16#5) .xzr
private def i2  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 3#5) (.gpr 1#5) (.gpr 16#5) .xzr
private def i3  : Arm64.Instr := .cbz .W64 true (.gpr 17#5) 16#64
private def i4  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 16#64)
private def i5  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 16#5) .LSL 0
private def i6  : Arm64.Instr := .bCond .CC 8#64
private def i7  : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 3#5) 0#16 0
private def i8  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 640#64)
private def i9  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 2#5) (.gpr 16#5) .LSL 0
private def i10 : Arm64.Instr := .condSelect .W64 .CSINV (.gpr 4#5) (.gpr 4#5) .xzr .CC
private def i11 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0
private def i12 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 0#5) .xzr .xzr .CS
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

/-! ## Arithmetic & Step Lemmas -/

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
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem step_ldr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rt rn : BitVec 5) (off : BitVec 64) (ea : BitVec 64)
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

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPState (s : Arm64.State) (p : Arm64.PState) (r : Arm64.Reg) :
    (s.setPState p).readReg64 r = s.readReg64 r := rfl

private theorem writeReg_W64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    s.writeReg .W64 r v = s.writeReg64 r v := rfl

private theorem step_adds (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hins : ins = .addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0)
    (hrd : rd ≠ 31#5) :
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    let s' := prog.evalInst ins s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = x + y ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  have heval : prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, writeReg_W64, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [readReg64_advancePC, readReg64_setPState, writeReg64_readReg64_same _ _ hrd, addWithCarry64_false_res]
  · dsimp only [Arm64.State.advancePC, Arm64.State.setPState]
    rw [addWithCarry64_false_c]
  · intro k hk
    rw [readReg64_advancePC, readReg64_setPState, writeReg64_readReg64_diff _ _ _ _ hk]

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = (if s.pstate.c = false then s.pc + 8#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = false
  · have hh : ConditionHolds .CC s.pstate = true := by simp [ConditionHolds, hc]
    have hs' : prog.evalInst i6 s = s.setPC (s.pc + 8#64) := by
      simp [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, hh]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.setPC, hc]
  · have hct : s.pstate.c = true := by cases h : s.pstate.c <;> simp_all
    have hh : ConditionHolds .CC s.pstate = false := by simp [ConditionHolds, hct]
    have hs' : prog.evalInst i6 s = s.advancePC := by
      simp [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, hh]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.advancePC, hct]

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = (-1#64) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i7 s = (s.writeReg64 (.gpr 3#5) (-1#64)).advancePC := by
    simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execMoveWide, writeReg_W64]
    have hnot : ~~~(BitVec.zeroExtend 64 (0#16 : BitVec 16) <<< 0) = (-1#64 : BitVec 64) := by decide
    rw [hnot]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same s 3#5 (by decide)]
  · rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk]

private theorem step_i10 (prog : Arm64.Program) (s : Arm64.State) (hc : s.pstate.c = false) :
    let s' := prog.evalInst i10 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hh : ConditionHolds .CC s.pstate = true := by simp [ConditionHolds, hc]
  simp only [Arm64.Program.evalInst, i10, Arm64.execInstWithSvc, execCondSelect, hh, ↓reduceIte,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i11 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 4#5)
    let y := s.readReg64 (.gpr 3#5)
    let s' := prog.evalInst i11 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i11 s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(s.readReg64 (.gpr 3#5))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(s.readReg64 (.gpr 3#5))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i11 Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Arm64.State.advancePC, Arm64.State.setPState, sub_carry64_c]
  · intro k
    simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64,
      Arm64.State.readReg64]

private theorem step_i12 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i12 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = (if s.pstate.c then 0#64 else 1#64) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have hh : ConditionHolds .CS s.pstate = true := by simp [ConditionHolds, hc]
    have heval : prog.evalInst i12 s = (s.writeReg64 (.gpr 0#5) 0#64).advancePC := by
      simp only [Arm64.Program.evalInst, i12, Arm64.execInstWithSvc, execCondSelect, hh, ↓reduceIte,
        writeReg_W64]
      rfl
    rw [heval]
    refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
    · simp only [hc, ↓reduceIte, readReg64_advancePC, writeReg64_readReg64_same s 0#5 (by decide)]
    · rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk]
  · have hcf : s.pstate.c = false := by cases h : s.pstate.c <;> simp_all
    have hh : ConditionHolds .CS s.pstate = false := by simp [ConditionHolds, hcf]
    have heval : prog.evalInst i12 s = (s.writeReg64 (.gpr 0#5) 1#64).advancePC := by
      simp only [Arm64.Program.evalInst, i12, Arm64.execInstWithSvc, execCondSelect, hh,
        Bool.false_eq_true, ↓reduceIte, writeReg_W64]
      rfl
    rw [heval]
    refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte, readReg64_advancePC, writeReg64_readReg64_same s 0#5 (by decide)]
    · rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk]

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i13 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i13, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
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

/-! ## Tail & Execution Proof -/

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hmk : e.mkEvent = mkEv)
    (hload0 : e.prog.CodeLoaded e.state.mem)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (ht_lt : a.current_time_ms < 2 ^ 64)
    (hlatest_lt : latestTime m a < 2 ^ 64 - 1)
    (hcanR_disp : e.state.mem.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) 8 = true)
    (hadd_disp : addr a.store + 640#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))
    (s8 : Arm64.State)
    (hs8_run : s8.status = .Running) (hs8_mem : s8.mem = e.state.mem)
    (hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8)) (hs8_sp : s8.sp = e.state.sp)
    (hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.store)
    (hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.current_time_ms)
    (hs8_x3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (slotTimeSat m a))
    (hs8_pres : (∀ k, 18 ≤ k → k ≤ 30 → s8.readReg64 (.gpr (BitVec.ofNat 5 k)) =
        e.state.readReg64 (.gpr (BitVec.ofNat 5 k)))) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s8 f evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      evs.length = 6 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      f.mem = e.state.mem ∧
      f.readReg64 (argReg 0) = (if latestTime m a < slotTimeSat m a then 1#64 else 0#64) ∧
      Returned e f := by
  have ht_nat : (addr a.current_time_ms).toNat = a.current_time_ms := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt]
  have hdisp_nat : (BitVec.ofNat 64 (maxGossipClockDisparity m a)).toNat = maxGossipClockDisparity m a := by
    dsimp only [maxGossipClockDisparity]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
  have hsat_lt : slotTimeSat m a < 2 ^ 64 := by unfold slotTimeSat; omega
  have hsat_nat : (BitVec.ofNat 64 (slotTimeSat m a)).toNat = slotTimeSat m a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsat_lt]
  have hlatest_64 : a.current_time_ms + maxGossipClockDisparity m a < 2 ^ 64 := by
    have := hlatest_lt; unfold latestTime at this; omega
  -- Step 8: ldr x16, [x0, #640]
  have hfetch8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [← dec8, hs8_pc, hs8_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (by rw [← hprog]; exact hload0) ⟨8, by rw [words0_size]; decide⟩
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Arm64.State, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hst8 := step_ldr e.prog i8 s8 16#5 0#5 640#64 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) rfl (by decide)
    (by rw [hs8_x0, hadd_disp]) (by rw [hs8_mem]; exact hcanR_disp)
  rw [← hs9_eq] at hst8
  obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_x16_0, hs9_regs⟩ := hst8
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs9_mem : s9.mem = e.state.mem := by rw [hs9_mem0, hs8_mem]
  have hs9_run : s9.status = .Running := by rw [hs9_run0, hs8_run]
  have hs9_sp : s9.sp = e.state.sp := by rw [hs9_sp0, hs8_sp]
  have hs9_x16 : s9.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hs9_x16_0, hs8_mem]
    apply BitVec.eq_of_toNat_eq; dsimp only [maxGossipClockDisparity]
    rw [read64_toNat_eq_u64At e.state.mem m hmem0 (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs9_regs 2#5 (by decide), hs8_x2]
  have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (slotTimeSat m a) := by rw [hs9_regs 3#5 (by decide), hs8_x3]
  have hs9_pres : ∀ k, 18 ≤ k → k ≤ 30 → s9.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      e.state.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
    rw [hs9_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 16 at this; omega)]
    exact hs8_pres k hk1 hk2
  -- Step 9: adds x4, x2, x16
  have hfetch9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [← dec9, hs9_pc, hs9_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (by rw [← hprog]; exact hload0) ⟨9, by rw [words0_size]; decide⟩
  obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Arm64.State, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hst9 := step_adds e.prog i9 s9 4#5 2#5 16#5 rfl (by decide)
  rw [← hs10_eq] at hst9
  obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_x4_0, hs10_c0, hs10_regs⟩ := hst9
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs10_pc0, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs10_mem : s10.mem = e.state.mem := by rw [hs10_mem0, hs9_mem]
  have hs10_run : s10.status = .Running := by rw [hs10_run0, hs9_run]
  have hs10_sp : s10.sp = e.state.sp := by rw [hs10_sp0, hs9_sp]
  have hs10_c : s10.pstate.c = false := by
    rw [hs10_c0, hs9_x2, hs9_x16, ht_nat, hdisp_nat]
    exact decide_eq_false (by omega)
  have hs10_x4 : s10.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (latestTime m a) := by
    rw [hs10_x4_0, hs9_x2, hs9_x16]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ht_nat, hdisp_nat, BitVec.toNat_ofNat]
    rfl
  have hs10_x3 : s10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (slotTimeSat m a) := by rw [hs10_regs 3#5 (by decide), hs9_x3]
  have hs10_pres : ∀ k, 18 ≤ k → k ≤ 30 → s10.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      e.state.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
    rw [hs10_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 4 at this; omega)]
    exact hs9_pres k hk1 hk2
  -- Step 10: csinv x4, x4, xzr, lo
  have hfetch10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [← dec10, hs10_pc, hs10_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (by rw [← hprog]; exact hload0) ⟨10, by rw [words0_size]; decide⟩
  obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Arm64.State, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hst10 := step_i10 e.prog s10 hs10_c
  rw [← hs11_eq] at hst10
  obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_x4_0, hs11_regs⟩ := hst10
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs11_mem : s11.mem = e.state.mem := by rw [hs11_mem0, hs10_mem]
  have hs11_run : s11.status = .Running := by rw [hs11_run0, hs10_run]
  have hs11_sp : s11.sp = e.state.sp := by rw [hs11_sp0, hs10_sp]
  have hs11_x4 : s11.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (latestTime m a) := by rw [hs11_x4_0, hs10_x4]
  have hs11_x3 : s11.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (slotTimeSat m a) := by rw [hs11_regs 3#5 (by decide), hs10_x3]
  have hs11_pres : ∀ k, 18 ≤ k → k ≤ 30 → s11.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      e.state.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
    rw [hs11_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 4 at this; omega)]
    exact hs10_pres k hk1 hk2
  -- Step 11: cmp x4, x3
  have hfetch11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [← dec11, hs11_pc, hs11_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (by rw [← hprog]; exact hload0) ⟨11, by rw [words0_size]; decide⟩
  obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Arm64.State, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hst11 := step_i11 e.prog s11
  rw [← hs12_eq] at hst11
  obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, hs12_c0, hs12_regs⟩ := hst11
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hs12_pc0, hs11_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs12_mem : s12.mem = e.state.mem := by rw [hs12_mem0, hs11_mem]
  have hs12_run : s12.status = .Running := by rw [hs12_run0, hs11_run]
  have hs12_sp : s12.sp = e.state.sp := by rw [hs12_sp0, hs11_sp]
  have hs12_c : s12.pstate.c = decide (slotTimeSat m a ≤ latestTime m a) := by
    rw [hs12_c0, hs11_x3, hs11_x4, hsat_nat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show latestTime m a < 2 ^ 64 from hlatest_64)]
  have hs12_pres : ∀ k, 18 ≤ k → k ≤ 30 → s12.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      e.state.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
    rw [hs12_regs]; exact hs11_pres k hk1 hk2
  -- Step 12: cset x0, lo
  have hfetch12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [← dec12, hs12_pc, hs12_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (by rw [← hprog]; exact hload0) ⟨12, by rw [words0_size]; decide⟩
  obtain ⟨s13, hs13_eq⟩ : ∃ s13 : Arm64.State, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have hst12 := step_i12 e.prog s12
  rw [← hs13_eq] at hst12
  obtain ⟨hs13_pc0, hs13_mem0, hs13_run0, hs13_sp0, hs13_x0_0, hs13_regs⟩ := hst12
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
    rw [hs13_pc0, hs12_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs13_mem : s13.mem = e.state.mem := by rw [hs13_mem0, hs12_mem]
  have hs13_run : s13.status = .Running := by rw [hs13_run0, hs12_run]
  have hs13_sp : s13.sp = e.state.sp := by rw [hs13_sp0, hs12_sp]
  have hs13_x0 : s13.readReg64 (.gpr 0#5) = if latestTime m a < slotTimeSat m a then 1#64 else 0#64 := by
    rw [hs13_x0_0, hs12_c]
    by_cases hlt : latestTime m a < slotTimeSat m a
    · have hle : ¬(slotTimeSat m a ≤ latestTime m a) := by omega
      simp [hlt, hle]
    · have hle : slotTimeSat m a ≤ latestTime m a := by omega
      simp [hlt, hle]
  have hs13_pres : ∀ k, 18 ≤ k → k ≤ 30 → s13.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      e.state.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
    rw [hs13_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 0 at this; omega)]
    exact hs12_pres k hk1 hk2
  have hs13_x30 : s13.readReg64 (.gpr 30#5) = ret e := by
    simpa [ret, argReg] using hs13_pres 30 (by omega) (by omega)
  -- Step 13: ret
  have hfetch13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [← dec13, hs13_pc, hs13_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (by rw [← hprog]; exact hload0) ⟨13, by rw [words0_size]; decide⟩
  obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  have hst13 := step_ret e.prog s13 (ret e) hs13_x30
  rw [← hf_eq] at hst13
  obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst13
  have hf_mem : f.mem = e.state.mem := by rw [hf_mem0, hs13_mem]
  have hev8 : (e.mkEvent i8 s8).accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    rw [hmk]; simp [mkEv, i8, dataAccesses, evalAddrMode, hs8_x0, hadd_disp, Arm64.MemWidth.bytes]
  have hev9  : (e.mkEvent i9 s9).accesses = [] := by rw [hmk]; simp [mkEv, i9, dataAccesses]
  have hev10 : (e.mkEvent i10 s10).accesses = [] := by rw [hmk]; simp [mkEv, i10, dataAccesses]
  have hev11 : (e.mkEvent i11 s11).accesses = [] := by rw [hmk]; simp [mkEv, i11, dataAccesses]
  have hev12 : (e.mkEvent i12 s12).accesses = [] := by rw [hmk]; simp [mkEv, i12, dataAccesses]
  have hev13 : (e.mkEvent i13 s13).accesses = [] := by rw [hmk]; simp [mkEv, i13, dataAccesses]
  let evs : List Event :=
    [e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10,
     e.mkEvent i11 s11, e.mkEvent i12 s12, e.mkEvent i13 s13]
  have hdwalk : DWalk e.prog e.mkEvent 0 s8 f evs := by
    refine dwalk_flat_step_eq hs8_run hfetch8 rfl rfl hs9_eq ?_
    refine dwalk_flat_step_eq hs9_run hfetch9 rfl rfl hs10_eq ?_
    refine dwalk_flat_step_eq hs10_run hfetch10 rfl rfl hs11_eq ?_
    refine dwalk_flat_step_eq hs11_run hfetch11 rfl rfl hs12_eq ?_
    refine dwalk_flat_step_eq hs12_run hfetch12 rfl rfl hs13_eq ?_
    rw [hf_eq]; exact DWalk.last hs13_run hfetch13 rfl (by rw [← hf_eq, hf_run0, hs13_run])
  refine ⟨f, evs, hdwalk, ?_, by simp [evs], ?_, ?_, hf_mem, ?_, ?_⟩
  · simp [evs, hev8, hev9, hev10, hev11, hev12, hev13]
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> simp [mkEv]
    · exact hs8_sp
    · exact hs9_sp
    · exact hs10_sp
    · exact hs11_sp
    · exact hs12_sp
    · exact hs13_sp
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hmk] <;> simp [mkEv, isCall, i8, i9, i10, i11, i12, i13]
  · dsimp only [argReg]; rw [hf_regs 0#5, hs13_x0]
  · refine ⟨hf_pc, by rw [hf_sp0, hs13_sp], fun k hk1 hk2 => ?_, ?_⟩
    · dsimp only [argReg]; rw [hf_regs (BitVec.ofNat 5 k)]; exact hs13_pres k (by omega) (by omega)
    · dsimp only [argReg]; rw [hf_regs 18#5]; exact hs13_pres 18 (by omega) (by omega)

private theorem mem_dataBytes_false_two {e : Env} {evs : List Event} {a1 a2 : DataAccess}
    (_ha1 : a1.write = false) (_ha2 : a2.write = false)
    (hflat : evs.flatMap Event.accesses = [a1, a2]) :
    ∀ p ∈ dataBytes e false evs, p ∈ a1.addresses ∨ p ∈ a2.addresses := by
  intro p hp
  simp only [dataBytes, hflat, List.mem_filter, List.mem_flatMap] at hp
  obtain ⟨da, hda, hp_da⟩ := hp.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
  rcases hda.1 with rfl | rfl
  · exact Or.inl hp_da
  · exact Or.inr hp_da

private theorem mem_dataBytes_false_three {e : Env} {evs : List Event} {a1 a2 a3 : DataAccess}
    (_ha1 : a1.write = false) (_ha2 : a2.write = false) (_ha3 : a3.write = false)
    (hflat : evs.flatMap Event.accesses = [a1, a2, a3]) :
    ∀ p ∈ dataBytes e false evs, p ∈ a1.addresses ∨ p ∈ a2.addresses ∨ p ∈ a3.addresses := by
  intro p hp
  simp only [dataBytes, hflat, List.mem_filter, List.mem_flatMap] at hp
  obtain ⟨da, hda, hp_da⟩ := hp.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
  rcases hda.1 with rfl | rfl | rfl
  · exact Or.inl hp_da
  · exact Or.inr (Or.inl hp_da)
  · exact Or.inr (Or.inr hp_da)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
         else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
        [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      evs.length =
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then 11
         else if 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a then 14
         else 13) ∧
      project e f evs =
        { status := if latestTime m a < slotTimeSat m a then 1 else 0
          after := fun p => f.mem.read8 p
          reads := dataBytes e false evs
          writes := dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := evs.length } ∧
      (∀ q, f.mem.read8 q = m q) ∧
      (∀ q ∈ dataBytes e false evs, spec.readable m a q) ∧
      (∀ q ∈ dataBytes e true evs, spec.writable m a q) ∧
      Returned e f := by
  obtain ⟨_, hst_fit, hs_lt, ht_lt, _, hlatest_lt⟩ := hentry
  obtain ⟨hprog, _, hentryOff, hmk⟩ := hfix
  let s0 := e.state
  have hload : e.prog.CodeLoaded s0.mem := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [hentryOff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.store := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.slot := hadm.argRegs 1 (by simp [argsList])
  have hx2 : s0.readReg64 (.gpr 2#5) = addr a.current_time_ms := hadm.argRegs 2 (by simp [argsList])
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_GENESIS_TIME_MS; omega
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS; omega
  have hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY; omega
  have hadd_gen : addr a.store + 16#64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
    simpa [STORE_GENESIS_TIME_MS] using addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hadd_dur : addr a.store + 416#64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using
      addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hadd_disp : addr a.store + 640#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    simpa [STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using
      addr_add_nat a.store 640 (by unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit; omega)
  have hcanR_of : ∀ off, Fits (a.store + off) 8 → off + 8 ≤ STORE_FIXED →
      s0.mem.canRead (addr (a.store + off)) 8 = true := by
    intro off hof hle
    apply canRead8_of_canRead1
    intro j hj
    refine hadm.readPerm _ ?_
    rw [addr_add_nat _ j (by unfold Fits at hof; omega)]
    change Within a.store STORE_FIXED (addr (a.store + off + j))
    dsimp only [Within, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hof; omega)]
    omega
  have hcanR_gen : s0.mem.canRead (addr (a.store + STORE_GENESIS_TIME_MS)) 8 = true :=
    hcanR_of STORE_GENESIS_TIME_MS hgen_fit (by decide)
  have hcanR_dur : s0.mem.canRead (addr (a.store + STORE_SLOT_DURATION_MS)) 8 = true :=
    hcanR_of STORE_SLOT_DURATION_MS hdur_fit (by decide)
  have hcanR_disp : s0.mem.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) 8 = true :=
    hcanR_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide)
  have hs_nat : (addr a.slot).toNat = a.slot := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]
  have hgen_nat : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
    dsimp only [genesisTimeMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
  have hdur_nat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    dsimp only [slotDurationMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
  have hwithin_of : ∀ off, Fits (a.store + off) 8 → off + 8 ≤ STORE_FIXED →
      ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + off), 8⟩, spec.readable m a p := by
    intro off hof hle p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [addr_add_nat _ j (by unfold Fits at hof; omega)]
    change Within a.store STORE_FIXED (addr (a.store + off + j))
    unfold Within Lantern.Reference.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hof; omega)]
    omega
  -- Step 0: ldr x16, [x0, #416]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [← dec0, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using
      fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨0, by rw [words0_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog i0 s0 16#5 0#5 416#64 (addr (a.store + STORE_SLOT_DURATION_MS)) rfl (by decide)
    (by rw [hx0, hadd_dur]) hcanR_dur
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, hs1_x16_0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs1_x16_0]
    apply BitVec.eq_of_toNat_eq; dsimp only [slotDurationMs]
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory (a.store + STORE_SLOT_DURATION_MS),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_pres : ∀ k, 18 ≤ k → k ≤ 30 → s1.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 =>
    hs1_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 16 at this; omega)
  -- Step 1: umulh x17, x1, x16
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨1, by rw [words0_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_i1 e.prog s1
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x17_0, hs2_regs⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x17 : s2.readReg64 (.gpr 17#5) = BitVec.ofNat 64 ((a.slot * slotDurationMs m a) / 2 ^ 64) := by
    rw [hs2_x17_0, hs1_x1, hs1_x16, hs_nat, hdur_nat]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs2_regs 16#5 (by decide), hs1_x16]
  have hs2_pres : ∀ k, 18 ≤ k → k ≤ 30 → s2.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
    rw [hs2_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 17 at this; omega)]
    exact hs1_pres k hk1 hk2
  -- Step 2: mul x3, x1, x16
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨2, by rw [words0_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_i2 e.prog s2
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x3_0, hs3_regs⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ((a.slot * slotDurationMs m a) % 2 ^ 64) := by
    rw [hs3_x3_0, hs2_x1, hs2_x16, hs_nat, hdur_nat]
  have hs3_x17 : s3.readReg64 (.gpr 17#5) = BitVec.ofNat 64 ((a.slot * slotDurationMs m a) / 2 ^ 64) := by
    rw [hs3_regs 17#5 (by decide), hs2_x17]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs 0#5 (by decide), hs2_x0]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs3_regs 2#5 (by decide), hs2_x2]
  have hs3_pres : ∀ k, 18 ≤ k → k ≤ 30 → s3.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
    rw [hs3_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 3 at this; omega)]
    exact hs2_pres k hk1 hk2
  -- Step 3: cbnz x17, #0x10
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [← dec3, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨3, by rw [words0_size]; decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_i3 e.prog s3
  rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst3
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ((a.slot * slotDurationMs m a) % 2 ^ 64) := by
    rw [hs4_regs, hs3_x3]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs, hs3_x0]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs4_regs, hs3_x2]
  have hs4_pres : ∀ k, 18 ≤ k → k ≤ 30 → s4.readReg64 (.gpr (BitVec.ofNat 5 k)) =
      s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
    rw [hs4_regs]; exact hs3_pres k hk1 hk2
  have hev0 : (e.mkEvent i0 s0).accesses = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] := by
    rw [hmk]; simp [mkEv, i0, dataAccesses, evalAddrMode, hx0, hadd_dur, Arm64.MemWidth.bytes]
  have hev1 : (e.mkEvent i1 s1).accesses = [] := by rw [hmk]; simp [mkEv, i1, dataAccesses]
  have hev2 : (e.mkEvent i2 s2).accesses = [] := by rw [hmk]; simp [mkEv, i2, dataAccesses]
  have hev3 : (e.mkEvent i3 s3).accesses = [] := by rw [hmk]; simp [mkEv, i3, dataAccesses]
  have hdiv_lt : (a.slot * slotDurationMs m a) / 2 ^ 64 < 2 ^ 64 := by
    have hd_lt := IsFutureSlot.u64At_lt m (a.store + STORE_SLOT_DURATION_MS)
    change slotDurationMs m a < 2 ^ 64 at hd_lt
    have hmul : a.slot * slotDurationMs m a ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  by_cases hmul : 2 ^ 64 ≤ a.slot * slotDurationMs m a
  · -- Branch 1: mulOvf = true -> jump to 7 (mov x3, #-1) -> 8 (tail)
    have hx17_nz : s3.readReg64 (.gpr 17#5) ≠ 0#64 := by
      rw [hs3_x17]
      intro h0
      have h0' := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt] at h0'
      change (a.slot * slotDurationMs m a) / 2 ^ 64 = 0 at h0'
      omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs4_pc0]; simp [hx17_nz, hs3_pc, BitVec.add_assoc]
    -- Step 7: mov x3, #-1
    have hfetch7 : e.prog.fetchMem s4.mem s4.pc = some i7 := by
      rw [← dec7, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨7, by rw [words0_size]; decide⟩
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Arm64.State, s8 = e.prog.evalInst i7 s4 := ⟨_, rfl⟩
    have hst7 := step_i7 e.prog s4
    rw [← hs8_eq] at hst7
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x3_0, hs8_regs⟩ := hst7
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs8_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs8_mem : s8.mem = s0.mem := by rw [hs8_mem0, hs4_mem]
    have hs8_run : s8.status = .Running := by rw [hs8_run0, hs4_run]
    have hs8_sp : s8.sp = s0.sp := by rw [hs8_sp0, hs4_sp]
    have hsat_eq : slotTimeSat m a = 2 ^ 64 - 1 := by unfold slotTimeSat; omega
    have hs8_x3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (slotTimeSat m a) := by
      rw [hs8_x3_0, hsat_eq]; decide
    have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.store := by rw [hs8_regs 0#5 (by decide), hs4_x0]
    have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs8_regs 2#5 (by decide), hs4_x2]
    have hs8_pres : ∀ k, 18 ≤ k → k ≤ 30 → s8.readReg64 (.gpr (BitVec.ofNat 5 k)) =
        s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
      rw [hs8_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 3 at this; omega)]
      exact hs4_pres k hk1 hk2
    obtain ⟨f, evs_t, hdwalk_t, hflat_t, hlen_t, hsp_t, hnc_t, hf_mem, hf_x0, hf_ret⟩ :=
      eval_tail e m a hprog hmk hload hadm.memory ht_lt hlatest_lt hcanR_disp hadd_disp
        s8 hs8_run hs8_mem hs8_pc hs8_sp hs8_x0 hs8_x2 hs8_x3 hs8_pres
    have hev7 : (e.mkEvent i7 s4).accesses = [] := by rw [hmk]; simp [mkEv, i7, dataAccesses]
    let evs : List Event :=
      e.mkEvent i0 s0 :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 ::
      e.mkEvent i3 s3 :: e.mkEvent i7 s4 :: evs_t
    have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      exact dwalk_flat_step_eq hs4_run hfetch7 rfl rfl hs8_eq hdwalk_t
    have hflat : evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++ [] ++
        [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
      simp [evs, hev0, hev1, hev2, hev3, hev7, hflat_t]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hev_t
      · rw [hmk]; simp [mkEv, isCall, i0]
      · rw [hmk]; simp [mkEv, isCall, i1]
      · rw [hmk]; simp [mkEv, isCall, i2]
      · rw [hmk]; simp [mkEv, isCall, i3]
      · rw [hmk]; simp [mkEv, isCall, i7]
      · exact hnc_t ev hev_t
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hev_t
      · rw [hmk]; rfl
      · rw [hmk]; exact hs1_sp
      · rw [hmk]; exact hs2_sp
      · rw [hmk]; exact hs3_sp
      · rw [hmk]; exact hs4_sp
      · exact hsp_t ev hev_t
    have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      rcases mem_dataBytes_false_two rfl rfl (by simpa using hflat) p hp with hp1 | hp2
      · exact hwithin_of STORE_SLOT_DURATION_MS hdur_fit (by decide) p hp1
      · exact hwithin_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide) p hp2
    have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
      intro p hp
      simp [dataBytes, hflat] at hp
    refine ⟨f, evs, hdwalk, ?_, ?_, ?_, fun q => by rw [hf_mem, hadm.memory q], hreads_in, hwrites_in, hf_ret⟩
    · simp [hmul, hflat]
    · simp [hmul, evs, hlen_t]
    · dsimp only [project]
      rw [hf_x0, hcalls, hstk]
      by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]
  · -- Branch 2: mulOvf = false -> fall through to 4 (ldr x16, [x0, #16])
    have hmul_lt : a.slot * slotDurationMs m a < 2 ^ 64 := by omega
    have hx17_z : ¬(s3.readReg64 (.gpr 17#5) ≠ 0#64) := by
      rw [hs3_x17, Nat.div_eq_of_lt hmul_lt]
      decide
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0]; simp [hx17_z, hs3_pc, BitVec.add_assoc]
    -- Step 4: ldr x16, [x0, #16]
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [← dec4, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨4, by rw [words0_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hst4 := step_ldr e.prog i4 s4 16#5 0#5 16#64 (addr (a.store + STORE_GENESIS_TIME_MS)) rfl (by decide)
      (by rw [hs4_x0, hadd_gen]) (by rw [hs4_mem]; exact hcanR_gen)
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x16_0, hs5_regs⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_x16_0, hs4_mem]
      apply BitVec.eq_of_toNat_eq; dsimp only [genesisTimeMs]
      rw [read64_toNat_eq_u64At s0.mem m hadm.memory (a.store + STORE_GENESIS_TIME_MS),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
    have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (a.slot * slotDurationMs m a) := by
      rw [hs5_regs 3#5 (by decide), hs4_x3, Nat.mod_eq_of_lt hmul_lt]
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by rw [hs5_regs 0#5 (by decide), hs4_x0]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_pres : ∀ k, 18 ≤ k → k ≤ 30 → s5.readReg64 (.gpr (BitVec.ofNat 5 k)) =
        s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
      rw [hs5_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 16 at this; omega)]
      exact hs4_pres k hk1 hk2
    -- Step 5: adds x3, x3, x16
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [← dec5, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨5, by rw [words0_size]; decide⟩
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hst5 := step_adds e.prog i5 s5 3#5 3#5 16#5 rfl (by decide)
    rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x3_0, hs6_c0, hs6_regs⟩ := hst5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_sp0, hs5_sp]
    have hprod_nat : (BitVec.ofNat 64 (a.slot * slotDurationMs m a)).toNat = a.slot * slotDurationMs m a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt]
    have hs6_c : s6.pstate.c = decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs6_c0, hs5_x3, hs5_x16, hprod_nat, hgen_nat]
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs6_x3_0, hs5_x3, hs5_x16]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hprod_nat, hgen_nat, BitVec.toNat_ofNat]
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.store := by rw [hs6_regs 0#5 (by decide), hs5_x0]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs6_regs 2#5 (by decide), hs5_x2]
    have hs6_pres : ∀ k, 18 ≤ k → k ≤ 30 → s6.readReg64 (.gpr (BitVec.ofNat 5 k)) =
        s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
      rw [hs6_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 3 at this; omega)]
      exact hs5_pres k hk1 hk2
    -- Step 6: b.lo #0x8
    have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [← dec6, hs6_pc, hs6_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨6, by rw [words0_size]; decide⟩
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hst6 := step_i6 e.prog s6
    rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_regs⟩ := hst6
    have hs7_mem : s7.mem = s0.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
    have hs7_x3 : s7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs7_regs, hs6_x3]
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.store := by rw [hs7_regs, hs6_x0]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs7_regs, hs6_x2]
    have hs7_pres : ∀ k, 18 ≤ k → k ≤ 30 → s7.readReg64 (.gpr (BitVec.ofNat 5 k)) =
        s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
      rw [hs7_regs]; exact hs6_pres k hk1 hk2
    have hev4 : (e.mkEvent i4 s4).accesses = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
      rw [hmk]; simp [mkEv, i4, dataAccesses, evalAddrMode, hs4_x0, hadd_gen, Arm64.MemWidth.bytes]
    have hev5 : (e.mkEvent i5 s5).accesses = [] := by rw [hmk]; simp [mkEv, i5, dataAccesses]
    have hev6 : (e.mkEvent i6 s6).accesses = [] := by rw [hmk]; simp [mkEv, i6, dataAccesses]
    by_cases hadd : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a
    · -- Branch 2a: addOvf = true -> fall through to 7 (mov x3, #-1) -> 8 (tail)
      have hs6_cf : ¬(s6.pstate.c = false) := by rw [hs6_c, decide_eq_true hadd]; decide
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
        rw [hs7_pc0]; simp [hs6_cf, hs6_pc, BitVec.add_assoc]
      have hfetch7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
        rw [← dec7, hs7_pc, hs7_mem, hprog]
        exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨7, by rw [words0_size]; decide⟩
      obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Arm64.State, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
      have hst7 := step_i7 e.prog s7
      rw [← hs8_eq] at hst7
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x3_0, hs8_regs⟩ := hst7
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs8_mem : s8.mem = s0.mem := by rw [hs8_mem0, hs7_mem]
      have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
      have hs8_sp : s8.sp = s0.sp := by rw [hs8_sp0, hs7_sp]
      have hsat_eq : slotTimeSat m a = 2 ^ 64 - 1 := by unfold slotTimeSat; omega
      have hs8_x3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (slotTimeSat m a) := by
        rw [hs8_x3_0, hsat_eq]; decide
      have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.store := by rw [hs8_regs 0#5 (by decide), hs7_x0]
      have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.current_time_ms := by rw [hs8_regs 2#5 (by decide), hs7_x2]
      have hs8_pres : ∀ k, 18 ≤ k → k ≤ 30 → s8.readReg64 (.gpr (BitVec.ofNat 5 k)) =
          s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := fun k hk1 hk2 => by
        rw [hs8_regs _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 3 at this; omega)]
        exact hs7_pres k hk1 hk2
      obtain ⟨f, evs_t, hdwalk_t, hflat_t, hlen_t, hsp_t, hnc_t, hf_mem, hf_x0, hf_ret⟩ :=
        eval_tail e m a hprog hmk hload hadm.memory ht_lt hlatest_lt hcanR_disp hadd_disp
          s8 hs8_run hs8_mem hs8_pc hs8_sp hs8_x0 hs8_x2 hs8_x3 hs8_pres
      have hev7 : (e.mkEvent i7 s7).accesses = [] := by rw [hmk]; simp [mkEv, i7, dataAccesses]
      let evs : List Event :=
        e.mkEvent i0 s0 :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 ::
        e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: e.mkEvent i5 s5 ::
        e.mkEvent i6 s6 :: e.mkEvent i7 s7 :: evs_t
      have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
        refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
        refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
        refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
        refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
        refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
        refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
        refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
        exact dwalk_flat_step_eq hs7_run hfetch7 rfl rfl hs8_eq hdwalk_t
      have hflat : evs.flatMap Event.accesses =
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩,
           ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
        simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hflat_t]
      have hcalls : calls e evs = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_t
        · rw [hmk]; simp [mkEv, isCall, i0]
        · rw [hmk]; simp [mkEv, isCall, i1]
        · rw [hmk]; simp [mkEv, isCall, i2]
        · rw [hmk]; simp [mkEv, isCall, i3]
        · rw [hmk]; simp [mkEv, isCall, i4]
        · rw [hmk]; simp [mkEv, isCall, i5]
        · rw [hmk]; simp [mkEv, isCall, i6]
        · rw [hmk]; simp [mkEv, isCall, i7]
        · exact hnc_t ev hev_t
      have hstk : stackUse e evs = 0 := by
        apply stackUse_eq_zero_of_sp; intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_t
        · rw [hmk]; rfl
        · rw [hmk]; exact hs1_sp
        · rw [hmk]; exact hs2_sp
        · rw [hmk]; exact hs3_sp
        · rw [hmk]; exact hs4_sp
        · rw [hmk]; exact hs5_sp
        · rw [hmk]; exact hs6_sp
        · rw [hmk]; exact hs7_sp
        · exact hsp_t ev hev_t
      have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
        intro p hp
        rcases mem_dataBytes_false_three rfl rfl rfl hflat p hp with hp1 | hp2 | hp3
        · exact hwithin_of STORE_SLOT_DURATION_MS hdur_fit (by decide) p hp1
        · exact hwithin_of STORE_GENESIS_TIME_MS hgen_fit (by decide) p hp2
        · exact hwithin_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide) p hp3
      have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
        intro p hp
        simp [dataBytes, hflat] at hp
      refine ⟨f, evs, hdwalk, ?_, ?_, ?_, fun q => by rw [hf_mem, hadm.memory q], hreads_in, hwrites_in, hf_ret⟩
      · simp [hmul, hflat]
      · simp [hmul, hadd, evs, hlen_t]
      · dsimp only [project]
        rw [hf_x0, hcalls, hstk]
        by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]
    · -- Branch 2b: addOvf = false -> jump directly to 8 (tail)
      have hs6_cc : s6.pstate.c = false := by rw [hs6_c, decide_eq_false hadd]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs7_pc0]; simp [hs6_cc, hs6_pc, BitVec.add_assoc]
      have hsat_eq : slotTimeSat m a = a.slot * slotDurationMs m a + genesisTimeMs m a := by
        unfold slotTimeSat; omega
      have hs7_x3' : s7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (slotTimeSat m a) := by
        rw [hs7_x3, hsat_eq]
      obtain ⟨f, evs_t, hdwalk_t, hflat_t, hlen_t, hsp_t, hnc_t, hf_mem, hf_x0, hf_ret⟩ :=
        eval_tail e m a hprog hmk hload hadm.memory ht_lt hlatest_lt hcanR_disp hadd_disp
          s7 hs7_run hs7_mem hs7_pc hs7_sp hs7_x0 hs7_x2 hs7_x3' hs7_pres
      let evs : List Event :=
        e.mkEvent i0 s0 :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 ::
        e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: e.mkEvent i5 s5 ::
        e.mkEvent i6 s6 :: evs_t
      have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
        refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
        refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
        refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
        refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
        refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
        refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
        exact dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq hdwalk_t
      have hflat : evs.flatMap Event.accesses =
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩,
           ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
        simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hflat_t]
      have hcalls : calls e evs = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_t
        · rw [hmk]; simp [mkEv, isCall, i0]
        · rw [hmk]; simp [mkEv, isCall, i1]
        · rw [hmk]; simp [mkEv, isCall, i2]
        · rw [hmk]; simp [mkEv, isCall, i3]
        · rw [hmk]; simp [mkEv, isCall, i4]
        · rw [hmk]; simp [mkEv, isCall, i5]
        · rw [hmk]; simp [mkEv, isCall, i6]
        · exact hnc_t ev hev_t
      have hstk : stackUse e evs = 0 := by
        apply stackUse_eq_zero_of_sp; intro ev hev
        simp only [evs, List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev_t
        · rw [hmk]; rfl
        · rw [hmk]; exact hs1_sp
        · rw [hmk]; exact hs2_sp
        · rw [hmk]; exact hs3_sp
        · rw [hmk]; exact hs4_sp
        · rw [hmk]; exact hs5_sp
        · rw [hmk]; exact hs6_sp
        · exact hsp_t ev hev_t
      have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
        intro p hp
        rcases mem_dataBytes_false_three rfl rfl rfl hflat p hp with hp1 | hp2 | hp3
        · exact hwithin_of STORE_SLOT_DURATION_MS hdur_fit (by decide) p hp1
        · exact hwithin_of STORE_GENESIS_TIME_MS hgen_fit (by decide) p hp2
        · exact hwithin_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide) p hp3
      have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
        intro p hp
        simp [dataBytes, hflat] at hp
      refine ⟨f, evs, hdwalk, ?_, ?_, ?_, fun q => by rw [hf_mem, hadm.memory q], hreads_in, hwrites_in, hf_ret⟩
      · simp [hmul, hflat]
      · simp [hmul, hadd, evs, hlen_t]
      · dsimp only [project]
        rw [hf_x0, hcalls, hstk]
        by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry ⟨hfix, hadm⟩
  obtain ⟨f, evs, hdwalk, _, hlen, hproj, hafter, hreads, hwrites, hret⟩ :=
    eval_fn e m a hentry hfix hadm
  refine ⟨⟨f, project e f evs, evs, hdwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hdwalk', hproj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdwalk hdwalk'
  rw [hproj', hproj]
  refine ⟨?_, hret⟩
  refine
    { result := (result_iff hentry).mpr ⟨hafter, by
        by_cases hlt : latestTime m a < slotTimeSat m a <;> simp only [hlt, ↓reduceIte]⟩
      writes := fun p hp => by
        have h := hwrites p hp
        simp only [spec, IsFutureSlot.spec, writable] at h
      reads := fun p hp => Or.inl (hreads p hp)
      unchanged := fun p _ _ _ => hafter p
      rollback := fun _ p _ => hafter p
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by cases hc
      stack := by dsimp only [spec, IsFutureSlot.spec, stackBytes]; exact Nat.le_refl _
      steps := by
        rw [hlen]
        dsimp only [stepBound]
        by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a
        · simp only [h1, ↓reduceIte]; decide
        · by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a
          · simp only [h1, h2, ↓reduceIte]; decide
          · simp only [h1, h2, ↓reduceIte]; decide
      effects := rfl }

private theorem u64At_eq_of_readable {m1 m2 : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits a.store STORE_FIXED)
    (hagree : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p)
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) :
    u64At m1 (a.store + off) = u64At m2 (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 →
      readLE m1 (a.store + off + k) w = readLE m2 (a.store + off + k) w := by
    intro w
    induction w with
    | zero => intro k _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hlt : a.store + off + k < 2 ^ 64 := by unfold Fits at hfit; omega
      have haddr : (addr (a.store + off + k)).toNat = a.store + off + k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hwithin : spec.readable m1 a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        rw [Within, haddr]; omega
      have hbyte : m1 (addr (a.store + off + k)) = m2 (addr (a.store + off + k)) :=
        hagree _ hwithin (by simp [spec, IsFutureSlot.spec])
      have htail := ih (k + 1) (by omega)
      rw [← Nat.add_assoc] at htail
      rw [hbyte, htail]
  exact hstep 8 0 (by omega)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩ hsame hpub ⟨evs₁, hdw₁, hpr₁⟩ ⟨evs₂, hdw₂, hpr₂⟩
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htext_eq, _, hstk_eq, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : (fun p => !(decide (stack e₁ p)) && !(decide (image e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (image e₂ p))) := by
    funext p
    have h1 : decide (stack e₁ p) = decide (stack e₂ p) := by
      have hs : stack e₁ p ↔ stack e₂ p := by simp [stack, hsp_eq, hstk_eq]
      by_cases h : stack e₁ p
      · simp [h, hs.mp h]
      · simp [h, mt hs.mpr h]
    have h2 : decide (image e₁ p) = decide (image e₂ p) := by
      have hi : image e₁ p ↔ image e₂ p := by simp [image, hbase_eq, htext_eq]
      by_cases h : image e₁ p
      · simp [h, hi.mp h]
      · simp [h, mt hi.mpr h]
    rw [h1, h2]
  obtain ⟨f₁', evs₁', hdw₁', hflat₁, hlen₁, hproj₁, _⟩ := eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨f₂', evs₂', hdw₂', hflat₂, hlen₂, hproj₂, _⟩ := eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw₂'
  have hdur : slotDurationMs m₁ a = slotDurationMs m₂ a :=
    u64At_eq_of_readable hent₁.2.1 hpub STORE_SLOT_DURATION_MS (by decide)
  have hgen : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_eq_of_readable hent₁.2.1 hpub STORE_GENESIS_TIME_MS (by decide)
  rw [hpr₁, hpr₂, hproj₁, hproj₂]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · unfold dataBytes
    rw [hflat₁, hflat₂, hdur, hfilt_eq]
  · unfold dataBytes
    rw [hflat₁, hflat₂, hdur, hfilt_eq]
  · rw [hlen₁, hlen₂, hdur, hgen]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x1000#64
  let prog : Arm64.Program := Arm64.Program.ofWords base words0.toList
  let a : Args := ⟨0x20000, 5, 1000⟩
  let codeMem : Arm64.Memory := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then codeMem.cells p
        else if p = addr (a.store + STORE_SLOT_DURATION_MS) then some (some Perm.ro, 1#8)
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED then some (some Perm.ro, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    ((((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.store)).write
      1#5 (addr a.slot)).write
      2#5 (addr a.current_time_ms)).write
      30#5 0x3000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x100000#64
      pc := base
      pstate := {}
      mem := mem
      status := .Running }
  let e : Env :=
    { base := base
      prog := prog
      textBytes := 56
      calleeName := fun _ => ""
      state := s
      stackBytes := 0
      mkEvent := mkEv
      entryOffset := 0 }
  have hlen : prog.code.length = 56 := by
    rw [ofWords_code_length, Array.length_toList, words0_size]
  have hcm := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi56 : i < 56 := by rw [← hlen]; exact hi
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
  have hnot_code_store : ∀ p : BitVec 64, 0x20000 ≤ p.toNat → p.toNat < 0x20000 + STORE_FIXED →
      ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
    intro p hp1 hp2
    rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 56); omega
  have hdur_nz : slotDurationMs (fun p => mem.read8 p) a ≠ 0 := by
    have hnc : ¬(base.toNat ≤ (addr (a.store + STORE_SLOT_DURATION_MS)).toNat ∧
        (addr (a.store + STORE_SLOT_DURATION_MS)).toNat < base.toNat + prog.code.length) := by
      rw [hlen]
      change ¬(0x1000 ≤ (addr (a.store + STORE_SLOT_DURATION_MS)).toNat ∧
        (addr (a.store + STORE_SLOT_DURATION_MS)).toNat < 0x1000 + 56)
      simp only [addr, BitVec.toNat_ofNat, a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS]
      omega
    have hcell : mem.cells (addr (a.store + STORE_SLOT_DURATION_MS)) = some (some Perm.ro, 1#8) := by
      dsimp only [mem]
      rw [ite_eq_right hnc, ite_eq_left rfl]
    have hread : mem.read8 (addr (a.store + STORE_SLOT_DURATION_MS)) = 1#8 := by
      simp [Arm64.Memory.read8, hcell]
    have hbyte0 : (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      simp [byteAt, hread]; decide
    have hu : slotDurationMs (fun p => mem.read8 p) a =
        (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS)).toNat +
          256 * readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS + 1) 7 := rfl
    rw [hu, hbyte0]
    omega
  have hdisp_zero : maxGossipClockDisparity (fun p => mem.read8 p) a = 0 := by
    have hbyte : ∀ k, k < 8 → mem.read8 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)) = 0#8 := by
      intro k hk
      have h1 : 0x20000 ≤ (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat := by
        rw [BitVec.toNat_ofNat]; simp only [a, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY]; omega
      have h2 : (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat < 0x20000 + STORE_FIXED := by
        rw [BitVec.toNat_ofNat]; simp only [a, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_FIXED, CONFIG_SIZE]; omega
      have hnc := hnot_code_store _ h1 h2
      have hne : addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) ≠
          addr (a.store + STORE_SLOT_DURATION_MS) := by
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [a, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_SLOT_DURATION_MS, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, CONFIG_SLOT_DURATION_MS] at ht
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht
        omega
      have hcell : mem.cells (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)) =
          some (some Perm.ro, 0#8) := by
        dsimp only [mem]
        rw [ite_eq_right hnc, ite_eq_right hne, ite_eq_left ⟨h1, h2⟩]
      simp [Arm64.Memory.read8, hcell]
    have hstep : ∀ w k, k + w ≤ 8 →
        readLE (fun p => mem.read8 p) (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w = 0 := by
      intro w
      induction w with
      | zero => intro k _; rfl
      | succ w ih =>
        intro k hk
        unfold readLE byteAt
        dsimp only
        rw [hbyte k (by omega)]
        have htail := ih (k + 1) (by omega)
        rw [← Nat.add_assoc] at htail
        rw [htail]
        rfl
    exact hstep 8 0 (by omega)
  have hlatest_lt : latestTime (fun p => mem.read8 p) a < 2 ^ 64 - 1 := by
    unfold latestTime; rw [hdisp_zero]; simp only [a]; omega
  refine ⟨e, fun p => mem.read8 p, a, ⟨by decide,
    by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide,
    by decide, by decide, hdur_nz, hlatest_lt⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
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
          simp [e, s, regs0, argReg, argsList, a, addr, Arm64.State.readReg64,
            Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, a] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [stack, e, s] at hp; omega
      dataApart := fun _ hw => by cases hw
      stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED at hp
        have hnc := hnot_code_store p hp.1 hp.2
        by_cases heq : p = addr (a.store + STORE_SLOT_DURATION_MS)
        · have hcell : mem.cells p = some (some Perm.ro, 1#8) := by
            dsimp only [mem]; rw [ite_eq_right hnc, ite_eq_left heq]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            rw [ite_eq_right hnc, ite_eq_right heq, ite_eq_left (by simpa [STORE_FIXED, STORE_CONFIG, CONFIG_SIZE] using hp)]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun _ hw => by cases hw }

end Lantern.ARM64.lantern_is_future_slot
