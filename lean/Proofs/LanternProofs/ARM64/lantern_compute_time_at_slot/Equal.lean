import LanternReference.ComputeTimeAtSlot
import LanternModels.ARM64.lantern_compute_time_at_slotImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compute_time_at_slot` on ARM64
(`Armv8.0-A`, AAPCS64 2026Q3) across all 8 forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 supported OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_compute_time_at_slot

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_time_at_slot
open Lantern.Reference
open Lantern.Reference.ComputeTimeAtSlot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeTimeAtSlot.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 18

private theorem words0_size : words0.size = 20 := by decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses i s
    target := if isCall i then some s.pc else none }

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 80 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0#64)
private def i1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 1#5) 0#64)
private def i2  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 6#5) 1000#16 0
private def i3  : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 7#5) 0#16 0
private def i4  : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 8#5) (.gpr 4#5) (.gpr 6#5) .xzr
private def i5  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 4#5) (.gpr 6#5) .xzr
private def i6  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0#12 false
private def i7  : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 9#5) (.gpr 9#5) (.gpr 7#5) .EQ
private def i8  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 7#5) (.Offset (.gpr 2#5) 120#64)
private def i9  : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 8#5) (.gpr 5#5) (.gpr 7#5) .xzr
private def i10 : Arm64.Instr := .cbz .W64 true (.gpr 8#5) 32#64
private def i11 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 5#5) (.gpr 7#5) .xzr
private def i12 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) .LSL 0
private def i13 : Arm64.Instr := .bCond .CS 20#64
private def i14 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 9#5) (.gpr 9#5) (.gpr 6#5)
private def i15 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 3#5) 0#64)
private def i16 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i17 : Arm64.Instr := .ret (.gpr 30#5)
private def i18 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i19 : Arm64.Instr := .ret (.gpr 30#5)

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

private inductive Path where
  | ok
  | ovMul
  | ovAdd
  deriving DecidableEq

private def expectedSteps : Path → Nat
  | .ok => 18
  | .ovAdd => 16
  | .ovMul => 13

private def pathOf (m : Lantern.Reference.Memory) (a : Args) : Path :=
  if slotVal m a * slotDurationMs m a < 2 ^ 64 then
    if genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64 then
      .ok
    else
      .ovAdd
  else
    .ovMul

private def expectedAccesses (a : Args) (path : Path) : List DataAccess :=
  let base :=
    [⟨false, addr a.genesisTime, 8⟩,
     ⟨false, addr a.slot, 8⟩,
     ⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩]
  if path = .ok then base ++ [⟨true, addr a.out, 8⟩] else base

/-! ## Arithmetic & Step Lemmas -/

private theorem umulh_val (x y : BitVec 64) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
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

private theorem sub_zero64_z (x : BitVec 64) :
    (AddWithCarry64 x (~~~0#64) true).2.z = (x == 0#64) := by
  unfold AddWithCarry64
  dsimp only
  have hres : ((1#65 + ((~~~0#64).setWidth 65 + x.setWidth 65)).truncate 64) = x := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
    have hnot : ((~~~0#64 : BitVec 64).setWidth 65).toNat = 2 ^ 64 - 1 := by decide
    have hx65 : (x.setWidth 65).toNat = x.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have hinner : ((~~~0#64).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 + x.toNat := by
      rw [BitVec.toNat_add, hnot, hx65]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (1#65 + ((~~~0#64).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat := by
      rw [BitVec.toNat_add, h1, hinner, Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 1 + x.toNat) < 2 ^ 65)]; omega
    dsimp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, hsum]
    omega
  change (((1#65 + ((~~~0#64).setWidth 65 + x.setWidth 65)).truncate 64) == 0#64) = (x == 0#64)
  rw [hres]

private theorem step_ldr (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hins : ins = .ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off))
    (hrt : rt ≠ 31#5) (hea : s.readReg64 (.gpr rn) + off = ea)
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

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (imm : BitVec 16) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    BitVec.shiftLeft_zero, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
    (∀ k : BitVec 5, k ≠ 7#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hval : ~~~((0#16 : BitVec 16).zeroExtend 64 <<< 0) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execMoveWide,
    hval, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_umulh (prog : Arm64.Program) (s : Arm64.State) (rd rn rm : BitVec 5)
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 .UMULH (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) / 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC, umulh_val]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_mul (prog : Arm64.Program) (s : Arm64.State) (rd rn rm : BitVec 5)
    (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) % 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  have hmul : s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3, hxzr,
    BitVec.zero_add, hmul, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.z = (s.readReg64 (.gpr 8#5) == 0#64) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execAddSubImm,
    evalAddSub, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setPState,
    Arm64.State.writeReg, Arm64.State.writeReg64]
  refine ⟨trivial, trivial, trivial, trivial, ?_, fun _ => rfl⟩
  simp only [Arm64.State.readReg, Arm64.State.readReg64]
  have h0 : (0#12 : BitVec 12).zeroExtend 64 = 0#64 := by decide
  rw [h0]
  exact sub_zero64_z _

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 9#5) =
      (if s.pstate.z then s.readReg64 (.gpr 9#5) else s.readReg64 (.gpr 7#5)) ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hcond : ConditionHolds .EQ s.pstate = s.pstate.z := rfl
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execCondSelect, hcond,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 9#5) = _
  rw [writeReg64_readReg64_same _ _ (by decide)]

private theorem step_i10 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i10 s
    s'.pc = (if s.readReg64 (.gpr 8#5) ≠ 0#64 then s.pc + 32#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr 8#5) = 0#64
  · have hcond : ((s.readReg64 (.gpr 8#5) == 0#64) != true) = false := by simp [hz]
    have hs' : prog.evalInst i10 s = s.advancePC := by
      simp only [Arm64.Program.evalInst, i10, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.advancePC, hz]
  · have hcond : ((s.readReg64 (.gpr 8#5) == 0#64) != true) = true := by simp [hz]
    have hs' : prog.evalInst i10 s = s.setPC (s.pc + 32#64) := by
      simp only [Arm64.Program.evalInst, i10, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.setPC, hz]

private theorem step_i12 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 9#5)
    let y := s.readReg64 (.gpr 8#5)
    let s' := prog.evalInst i12 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 9#5) = x + y ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i12 s =
      ((s.writeReg64 (.gpr 9#5) (AddWithCarry64 (s.readReg64 (.gpr 9#5)) (s.readReg64 (.gpr 8#5)) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 9#5)) (s.readReg64 (.gpr 8#5)) false).2).advancePC := by
    unfold Arm64.Program.evalInst i12 Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 9#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
  · exact addWithCarry64_false_c _ _
  · intro k hk
    change (s.writeReg64 (.gpr 9#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i13 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i13 s
    s'.pc = (if s.pstate.c then s.pc + 20#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i13 s =
      if ConditionHolds .CS s.pstate then s.setPC (s.pc + 20#64) else s.advancePC := rfl
  have hcond : ConditionHolds .CS s.pstate = s.pstate.c := rfl
  rw [heval, hcond]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i14 (prog : Arm64.Program) (s : Arm64.State)
    (hx6 : s.readReg64 (.gpr 6#5) ≠ 0#64) :
    let s' := prog.evalInst i14 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) / s.readReg64 (.gpr 6#5) ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hne : (s.readReg64 (.gpr 6#5) == 0#64) = false := beq_false_of_ne hx6
  simp only [Arm64.Program.evalInst, i14, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, hne, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i15 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx3 : s.readReg64 (.gpr 3#5) = dst) (hx9 : s.readReg64 (.gpr 9#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i15 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i15, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, hx3, hx9, BitVec.add_zero,
    Arm64.MemWidth.bytes, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (i : Arm64.Instr)
    (hi : i = .ret (.gpr 30#5)) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hi
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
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

private theorem dataAccesses_ldr (s : Arm64.State) (rt rn : BitVec 5) (off : BitVec 64) :
    dataAccesses (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      [⟨false, s.readReg64 (.gpr rn) + off, 8⟩] := by
  simp [dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes]

private theorem dataAccesses_str (s : Arm64.State) (rt rn : BitVec 5) (off : BitVec 64) :
    dataAccesses (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      [⟨true, s.readReg64 (.gpr rn) + off, 8⟩] := by
  simp [dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes]

private theorem within_of_add {a j : Nat} (hfit : Fits a 8) (hj : j < 8) :
    Within a 8 (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within Lantern.Reference.addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem write64_CodeLoaded (base : BitVec 64)
    (mem : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hload : (Arm64.Program.ofWords base words0.toList).CodeLoaded mem)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat 80 p) :
    (Arm64.Program.ofWords base words0.toList).CodeLoaded (mem.write64 (addr a) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨h1, h2, hcode⟩ := hload
  have hlen : (Arm64.Program.ofWords base words0.toList).code.length = 80 := by
    rw [ofWords_code_length, Array.length_toList, words0_size]
  refine ⟨h1, h2, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hcode i hi
  have hi80 : i < 80 := by rw [← hlen]; exact hi
  have hbase_eq : (Arm64.Program.ofWords base words0.toList).base = base := rfl
  have hsub : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [hbase_eq, hlen] at h2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    unfold Within; rw [hsub]; omega
  refine ⟨?_, ?_, ?_⟩
  · change (mem.write64 (addr a) v).read8 (base + BitVec.ofNat 64 i) =
      (Arm64.Program.ofWords base words0.toList).code[i]
    rw [read8_write64_outside mem a hfit v _ hnw]; exact hr
  · rw [perm_write64]; exact hp
  · rw [isLazyFree_write64_false mem (addr a) _ v hl]

private theorem u64At_eq_of_public {m₁ m₂ : Lantern.Reference.Memory} (a : Args)
    {base : Nat} (hread : ∀ j < 8, spec.readable m₁ a (addr (base + j)))
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ base = u64At m₂ base := by
  have hbyte : ∀ j < 8, byteAt m₁ (base + j) = byteAt m₂ (base + j) := by
    intro j hj; unfold byteAt; congr 1
    exact hpub (addr (base + j)) (hread j hj) (by intro hs; cases hs)
  have h0 := hbyte 0 (by omega)
  have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega)
  have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega)
  have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega)
  have h7 := hbyte 7 (by omega)
  simp only [u64At, readLE, Nat.add_zero] at *
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## Execution & Guarantees Proof -/

private theorem exec_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = expectedAccesses a (pathOf m a) ∧
      (project e f evs).status = (if pathOf m a = .ok then Status.OK else Status.INVALID_OVERFLOW) ∧
      calls e evs = [] ∧
      stackUse e evs ≤ spec.stackBound .arm64 m a ∧
      evs.length = expectedSteps (pathOf m a) ∧
      (pathOf m a = .ok →
        HoldsU64 (fun p => f.mem.read8 p) a.out
          ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      Returned e f := by
  obtain ⟨_, hg_fit, _, hs_fit, _, hcfg_fit, _, hout_fit, _, _, _⟩ := hent
  obtain ⟨hprog, htb, hentry, hmk⟩ := hfix
  let s0 := e.state
  have hload : e.prog.CodeLoaded s0.mem := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [hentry] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.genesisTime := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.slot := hadm.argRegs 1 (by simp [argsList])
  have hx2 : s0.readReg64 (.gpr 2#5) = addr a.config := hadm.argRegs 2 (by simp [argsList])
  have hx3 : s0.readReg64 (.gpr 3#5) = addr a.out := hadm.argRegs 3 (by simp [argsList])
  have hdur_fit : Fits (a.config + CONFIG_SLOT_DURATION_MS) 8 := by
    dsimp only [Fits, CONFIG_SIZE] at hcfg_fit
    dsimp only [Fits, CONFIG_SLOT_DURATION_MS]
    omega
  have hadd_dur : addr a.config + 120#64 = addr (a.config + CONFIG_SLOT_DURATION_MS) := by
    rw [show (120#64 : BitVec 64) = BitVec.ofNat 64 120 from rfl]
    simpa [CONFIG_SLOT_DURATION_MS] using addr_add_nat a.config 120 (by unfold Fits CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hcanR_g : s0.mem.canRead (addr a.genesisTime) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hadm.readPerm _ (Or.inl (within_of_add hg_fit hj))
  have hcanR_s : s0.mem.canRead (addr a.slot) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hadm.readPerm _ (Or.inr (Or.inl (within_of_add hs_fit hj)))
  have hcanR_dur : s0.mem.canRead (addr (a.config + CONFIG_SLOT_DURATION_MS)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    rw [addr_add_nat _ j (by unfold Fits at hdur_fit; omega)]
    apply hadm.readPerm
    change Within a.genesisTime 8 _ ∨ Within a.slot 8 _ ∨ Within a.config CONFIG_SIZE _
    unfold Within Lantern.Reference.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdur_fit; omega)]
    unfold Fits CONFIG_SIZE at hcfg_fit
    unfold CONFIG_SLOT_DURATION_MS CONFIG_SIZE; right; right; omega
  have hcanW_o : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    exact (hadm.writePerm _ (within_of_add hout_fit hj)).2
  have hg_nat : (BitVec.ofNat 64 (genesisTimeVal m a)).toNat = genesisTimeVal m a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ComputeTimeAtSlot.u64At_lt m a.genesisTime)
  have hs_nat : (BitVec.ofNat 64 (slotVal m a)).toNat = slotVal m a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ComputeTimeAtSlot.u64At_lt m a.slot)
  have hdur_nat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ComputeTimeAtSlot.u64At_lt m (a.config + CONFIG_SLOT_DURATION_MS))
  have hgms_nat : (BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a))).toNat =
      genesisTimeMsVal (genesisTimeVal m a) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMsVal_lt _)]
  -- Step 0: ldr x4, [x0]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [← dec0, hpc0, hprog]
    simpa using fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨0, by rw [words0_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog i0 s0 4#5 0#5 0#64 (addr a.genesisTime) rfl (by decide)
    (by rw [hx0, BitVec.add_zero]) hcanR_g
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x4_0, hs1_regs0⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_mem : s1.mem = s0.mem := hs1_mem0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_sp : s1.sp = s0.sp := hs1_sp0
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs1_x4_0]
    apply BitVec.eq_of_toNat_eq; dsimp only [genesisTimeVal]
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory a.genesisTime]; exact hg_nat.symm
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs1_regs0 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.config := by rw [hs1_regs0 2#5 (by decide), hx2]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr a.out := by rw [hs1_regs0 3#5 (by decide), hx3]
  -- Step 1: ldr x5, [x1]
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨1, by rw [words0_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_ldr e.prog i1 s1 5#5 1#5 0#64 (addr a.slot) rfl (by decide)
    (by rw [hs1_x1, BitVec.add_zero]) (by rw [hs1_mem]; exact hcanR_s)
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x5_0, hs2_regs0⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs2_x5_0, hs1_mem]
    apply BitVec.eq_of_toNat_eq; dsimp only [slotVal]
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory a.slot]; exact hs_nat.symm
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs2_regs0 4#5 (by decide), hs1_x4]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.config := by rw [hs2_regs0 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = addr a.out := by rw [hs2_regs0 3#5 (by decide), hs1_x3]
  -- Step 2: mov x6, #1000
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨2, by rw [words0_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_movz e.prog s2 6#5 1000#16 (by decide)
  dsimp only [i2] at hs3_eq
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x6_0, hs3_regs0⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_x6 : s3.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs3_x6_0]; decide
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs3_regs0 4#5 (by decide), hs2_x4]
  have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs3_regs0 5#5 (by decide), hs2_x5]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.config := by rw [hs3_regs0 2#5 (by decide), hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr a.out := by rw [hs3_regs0 3#5 (by decide), hs2_x3]
  -- Step 3: mov x7, #-1
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [← dec3, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨3, by rw [words0_size]; decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_i3 e.prog s3
  rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_x7, hs4_regs0⟩ := hst3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs4_regs0 4#5 (by decide), hs3_x4]
  have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs4_regs0 5#5 (by decide), hs3_x5]
  have hs4_x6 : s4.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs4_regs0 6#5 (by decide), hs3_x6]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.config := by rw [hs4_regs0 2#5 (by decide), hs3_x2]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = addr a.out := by rw [hs4_regs0 3#5 (by decide), hs3_x3]
  -- Step 4: umulh x8, x4, x6
  have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [← dec4, hs4_pc, hs4_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨4, by rw [words0_size]; decide⟩
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hst4 := step_umulh e.prog s4 8#5 4#5 6#5 (by decide)
  dsimp only [i4] at hs5_eq
  rw [← hs5_eq] at hst4
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x8_0, hs5_regs0⟩ := hst4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
  have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
  have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
  have hs5_x8 : s5.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ((genesisTimeVal m a * 1000) / 2 ^ 64) := by
    rw [hs5_x8_0, hs4_x4, hs4_x6, hg_nat]; rfl
  have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs5_regs0 4#5 (by decide), hs4_x4]
  have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs5_regs0 5#5 (by decide), hs4_x5]
  have hs5_x6 : s5.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs5_regs0 6#5 (by decide), hs4_x6]
  have hs5_x7 : s5.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
    rw [hs5_regs0 7#5 (by decide), hs4_x7]
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.config := by rw [hs5_regs0 2#5 (by decide), hs4_x2]
  have hs5_x3 : s5.readReg64 (.gpr 3#5) = addr a.out := by rw [hs5_regs0 3#5 (by decide), hs4_x3]
  -- Step 5: mul x9, x4, x6
  have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [← dec5, hs5_pc, hs5_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨5, by rw [words0_size]; decide⟩
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hst5 := step_mul e.prog s5 9#5 4#5 6#5 (by decide)
  dsimp only [i5] at hs6_eq
  rw [← hs6_eq] at hst5
  obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_x9_0, hs6_regs0⟩ := hst5
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_mem : s6.mem = s0.mem := by rw [hs6_mem0, hs5_mem]
  have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
  have hs6_sp : s6.sp = s0.sp := by rw [hs6_sp0, hs5_sp]
  have hs6_x9 : s6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((genesisTimeVal m a * 1000) % 2 ^ 64) := by
    rw [hs6_x9_0, hs5_x4, hs5_x6, hg_nat]; rfl
  have hs6_x8 : s6.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ((genesisTimeVal m a * 1000) / 2 ^ 64) := by
    rw [hs6_regs0 8#5 (by decide), hs5_x8]
  have hs6_x5 : s6.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs6_regs0 5#5 (by decide), hs5_x5]
  have hs6_x6 : s6.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs6_regs0 6#5 (by decide), hs5_x6]
  have hs6_x7 : s6.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
    rw [hs6_regs0 7#5 (by decide), hs5_x7]
  have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.config := by rw [hs6_regs0 2#5 (by decide), hs5_x2]
  have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr a.out := by rw [hs6_regs0 3#5 (by decide), hs5_x3]
  -- Step 6: cmp x8, #0
  have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [← dec6, hs6_pc, hs6_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨6, by rw [words0_size]; decide⟩
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hst6 := step_i6 e.prog s6
  rw [← hs7_eq] at hst6
  obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_z0, hs7_regs0⟩ := hst6
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
    rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs7_mem : s7.mem = s0.mem := by rw [hs7_mem0, hs6_mem]
  have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
  have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
  have hg_lt := ComputeTimeAtSlot.u64At_lt m a.genesisTime
  have hg_q_lt : (genesisTimeVal m a * 1000) / 2 ^ 64 < 2 ^ 64 := by
    have : genesisTimeVal m a * 1000 < 2 ^ 64 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 1000 (Nat.le_pred_of_lt hg_lt)) (by decide)
    exact Nat.div_lt_of_lt_mul this
  have hs7_z : s7.pstate.z = decide (genesisTimeVal m a * 1000 < 2 ^ 64) := by
    rw [hs7_z0, hs6_x8]
    by_cases hc : genesisTimeVal m a * 1000 < 2 ^ 64
    · have hz : (genesisTimeVal m a * 1000) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hc
      simp [hc, hz]
    · have hpos : 0 < (genesisTimeVal m a * 1000) / 2 ^ 64 :=
        Nat.div_pos (Nat.le_of_not_lt hc) (by decide)
      have hne : BitVec.ofNat 64 ((genesisTimeVal m a * 1000) / 2 ^ 64) ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg_q_lt] at this
        exact Nat.ne_of_gt hpos this
      simp [hc, hne]
  have hs7_x9 : s7.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((genesisTimeVal m a * 1000) % 2 ^ 64) := by
    rw [hs7_regs0, hs6_x9]
  have hs7_x5 : s7.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by rw [hs7_regs0, hs6_x5]
  have hs7_x6 : s7.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs7_regs0, hs6_x6]
  have hs7_x7 : s7.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (2 ^ 64 - 1) := by rw [hs7_regs0, hs6_x7]
  have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.config := by rw [hs7_regs0, hs6_x2]
  have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr a.out := by rw [hs7_regs0, hs6_x3]
  -- Step 7: csel x9, x9, x7, eq
  have hfetch7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [← dec7, hs7_pc, hs7_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨7, by rw [words0_size]; decide⟩
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Arm64.State, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hst7 := step_i7 e.prog s7
  rw [← hs8_eq] at hst7
  obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x9_0, hs8_regs0⟩ := hst7
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
    rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs8_mem : s8.mem = s0.mem := by rw [hs8_mem0, hs7_mem]
  have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
  have hs8_sp : s8.sp = s0.sp := by rw [hs8_sp0, hs7_sp]
  have hs8_x9 : s8.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs8_x9_0, hs7_z, hs7_x9, hs7_x7]
    unfold genesisTimeMsVal
    by_cases hc : genesisTimeVal m a * 1000 < 2 ^ 64
    · simp [hc, Nat.mod_eq_of_lt hc]
    · simp [hc]
  have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs8_regs0 5#5 (by decide), hs7_x5]
  have hs8_x6 : s8.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs8_regs0 6#5 (by decide), hs7_x6]
  have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.config := by rw [hs8_regs0 2#5 (by decide), hs7_x2]
  have hs8_x3 : s8.readReg64 (.gpr 3#5) = addr a.out := by rw [hs8_regs0 3#5 (by decide), hs7_x3]
  -- Step 8: ldr x7, [x2, #120]
  have hfetch8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [← dec8, hs8_pc, hs8_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨8, by rw [words0_size]; decide⟩
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Arm64.State, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hst8 := step_ldr e.prog i8 s8 7#5 2#5 120#64 (addr (a.config + CONFIG_SLOT_DURATION_MS)) rfl (by decide)
    (by rw [hs8_x2, hadd_dur]) (by rw [hs8_mem]; exact hcanR_dur)
  rw [← hs9_eq] at hst8
  obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, _, hs9_x7_0, hs9_regs0⟩ := hst8
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs9_mem : s9.mem = s0.mem := by rw [hs9_mem0, hs8_mem]
  have hs9_run : s9.status = .Running := by rw [hs9_run0, hs8_run]
  have hs9_sp : s9.sp = s0.sp := by rw [hs9_sp0, hs8_sp]
  have hs9_x7 : s9.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs9_x7_0, hs8_mem]
    apply BitVec.eq_of_toNat_eq; dsimp only [slotDurationMs]
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory (a.config + CONFIG_SLOT_DURATION_MS)]; exact hdur_nat.symm
  have hs9_x5 : s9.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs9_regs0 5#5 (by decide), hs8_x5]
  have hs9_x6 : s9.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs9_regs0 6#5 (by decide), hs8_x6]
  have hs9_x9 : s9.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs9_regs0 9#5 (by decide), hs8_x9]
  have hs9_x3 : s9.readReg64 (.gpr 3#5) = addr a.out := by rw [hs9_regs0 3#5 (by decide), hs8_x3]
  -- Step 9: umulh x8, x5, x7
  have hfetch9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [← dec9, hs9_pc, hs9_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨9, by rw [words0_size]; decide⟩
  obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Arm64.State, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hst9 := step_umulh e.prog s9 8#5 5#5 7#5 (by decide)
  dsimp only [i9] at hs10_eq
  rw [← hs10_eq] at hst9
  obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, _, hs10_x8_0, hs10_regs0⟩ := hst9
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs10_pc0, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs10_mem : s10.mem = s0.mem := by rw [hs10_mem0, hs9_mem]
  have hs10_run : s10.status = .Running := by rw [hs10_run0, hs9_run]
  have hs10_sp : s10.sp = s0.sp := by rw [hs10_sp0, hs9_sp]
  have hs10_x8 : s10.readReg64 (.gpr 8#5) =
      BitVec.ofNat 64 ((slotVal m a * slotDurationMs m a) / 2 ^ 64) := by
    rw [hs10_x8_0, hs9_x5, hs9_x7, hs_nat, hdur_nat]
  have hs10_x5 : s10.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs10_regs0 5#5 (by decide), hs9_x5]
  have hs10_x6 : s10.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs10_regs0 6#5 (by decide), hs9_x6]
  have hs10_x7 : s10.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs10_regs0 7#5 (by decide), hs9_x7]
  have hs10_x9 : s10.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs10_regs0 9#5 (by decide), hs9_x9]
  have hs10_x3 : s10.readReg64 (.gpr 3#5) = addr a.out := by rw [hs10_regs0 3#5 (by decide), hs9_x3]
  -- Step 10: cbnz x8, +0x20
  have hfetch10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [← dec10, hs10_pc, hs10_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨10, by rw [words0_size]; decide⟩
  obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Arm64.State, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hst10 := step_i10 e.prog s10
  rw [← hs11_eq] at hst10
  obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_regs0⟩ := hst10
  have hs11_mem : s11.mem = s0.mem := by rw [hs11_mem0, hs10_mem]
  have hs11_run : s11.status = .Running := by rw [hs11_run0, hs10_run]
  have hs11_sp : s11.sp = s0.sp := by rw [hs11_sp0, hs10_sp]
  have hs11_x5 : s11.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (slotVal m a) := by rw [hs11_regs0, hs10_x5]
  have hs11_x6 : s11.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs11_regs0, hs10_x6]
  have hs11_x7 : s11.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (slotDurationMs m a) := by rw [hs11_regs0, hs10_x7]
  have hs11_x9 : s11.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs11_regs0, hs10_x9]
  have hs11_x3 : s11.readReg64 (.gpr 3#5) = addr a.out := by rw [hs11_regs0, hs10_x3]
  -- Shared event accesses
  have hev0 : (e.mkEvent i0 s0).accesses = [⟨false, addr a.genesisTime, 8⟩] := by
    rw [hmk]; simp only [mkEv, i0, dataAccesses_ldr, hx0, BitVec.add_zero]
  have hev1 : (e.mkEvent i1 s1).accesses = [⟨false, addr a.slot, 8⟩] := by
    rw [hmk]; simp only [mkEv, i1, dataAccesses_ldr, hs1_x1, BitVec.add_zero]
  have hev2 : (e.mkEvent i2 s2).accesses = [] := by rw [hmk]; simp [mkEv, i2, dataAccesses]
  have hev3 : (e.mkEvent i3 s3).accesses = [] := by rw [hmk]; simp [mkEv, i3, dataAccesses]
  have hev4 : (e.mkEvent i4 s4).accesses = [] := by rw [hmk]; simp [mkEv, i4, dataAccesses]
  have hev5 : (e.mkEvent i5 s5).accesses = [] := by rw [hmk]; simp [mkEv, i5, dataAccesses]
  have hev6 : (e.mkEvent i6 s6).accesses = [] := by rw [hmk]; simp [mkEv, i6, dataAccesses]
  have hev7 : (e.mkEvent i7 s7).accesses = [] := by rw [hmk]; simp [mkEv, i7, dataAccesses]
  have hev8 : (e.mkEvent i8 s8).accesses = [⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩] := by
    rw [hmk]; simp only [mkEv, i8, dataAccesses_ldr, hs8_x2, hadd_dur]
  have hev9 : (e.mkEvent i9 s9).accesses = [] := by rw [hmk]; simp [mkEv, i9, dataAccesses]
  have hev10 : (e.mkEvent i10 s10).accesses = [] := by rw [hmk]; simp [mkEv, i10, dataAccesses]
  have hreads_in_base : ∀ p ∈ ((([⟨false, addr a.genesisTime, 8⟩, ⟨false, addr a.slot, 8⟩,
      ⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩].filter fun a => a.write == false).flatMap
      DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (image e p)),
      spec.readable m a p := by
    intro p hp
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_filter, List.mem_append] at hp
    rcases hp.1 with hp1 | hp2 | hp3
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩
      exact Or.inl (within_of_add hg_fit hj)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp2
      rcases hp2 with ⟨j, hj, rfl⟩
      exact Or.inr (Or.inl (within_of_add hs_fit hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp3
      rcases hp3 with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by dsimp only [CONFIG_SLOT_DURATION_MS] at *; unfold Fits at hdur_fit; omega)]
      dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [CONFIG_SLOT_DURATION_MS] at *; unfold Fits at hdur_fit; omega)]
      dsimp only [Fits, CONFIG_SIZE] at hcfg_fit
      dsimp only [CONFIG_SLOT_DURATION_MS, CONFIG_SIZE]; right; right; omega
  have hprod_lt : slotVal m a * slotDurationMs m a < 2 ^ 64 * 2 ^ 64 := by
    have hs_lt := ComputeTimeAtSlot.u64At_lt m a.slot
    have hd_lt := ComputeTimeAtSlot.u64At_lt m (a.config + CONFIG_SLOT_DURATION_MS)
    have : slotVal m a * slotDurationMs m a ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hq_lt : (slotVal m a * slotDurationMs m a) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod_lt
  by_cases hmul : slotVal m a * slotDurationMs m a < 2 ^ 64
  · have hq0 : (slotVal m a * slotDurationMs m a) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hmul
    have hx8_0 : s10.readReg64 (.gpr 8#5) = 0#64 := by rw [hs10_x8, hq0]
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
      rw [hs11_pc0, ite_eq_right (by simp [hx8_0]), hs10_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 11: mul x8, x5, x7
    have hfetch11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
      rw [← dec11, hs11_pc, hs11_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨11, by rw [words0_size]; decide⟩
    obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Arm64.State, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
    have hst11 := step_mul e.prog s11 8#5 5#5 7#5 (by decide)
    dsimp only [i11] at hs12_eq
    rw [← hs12_eq] at hst11
    obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, _, hs12_x8_0, hs12_regs0⟩ := hst11
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      rw [hs12_pc0, hs11_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs12_mem : s12.mem = s0.mem := by rw [hs12_mem0, hs11_mem]
    have hs12_run : s12.status = .Running := by rw [hs12_run0, hs11_run]
    have hs12_sp : s12.sp = s0.sp := by rw [hs12_sp0, hs11_sp]
    have hs12_x8 : s12.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (slotVal m a * slotDurationMs m a) := by
      rw [hs12_x8_0, hs11_x5, hs11_x7, hs_nat, hdur_nat, Nat.mod_eq_of_lt hmul]
    have hs12_x9 : s12.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
      rw [hs12_regs0 9#5 (by decide), hs11_x9]
    have hs12_x6 : s12.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs12_regs0 6#5 (by decide), hs11_x6]
    have hs12_x3 : s12.readReg64 (.gpr 3#5) = addr a.out := by rw [hs12_regs0 3#5 (by decide), hs11_x3]
    have hprod_nat : (BitVec.ofNat 64 (slotVal m a * slotDurationMs m a)).toNat =
        slotVal m a * slotDurationMs m a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul]
    -- Step 12: adds x9, x9, x8
    have hfetch12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
      rw [← dec12, hs12_pc, hs12_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨12, by rw [words0_size]; decide⟩
    obtain ⟨s13, hs13_eq⟩ : ∃ s13 : Arm64.State, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
    have hst12 := step_i12 e.prog s12
    rw [← hs13_eq] at hst12
    obtain ⟨hs13_pc0, hs13_mem0, hs13_run0, hs13_sp0, hs13_x9_0, hs13_c0, hs13_regs0⟩ := hst12
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      rw [hs13_pc0, hs12_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs13_mem : s13.mem = s0.mem := by rw [hs13_mem0, hs12_mem]
    have hs13_run : s13.status = .Running := by rw [hs13_run0, hs12_run]
    have hs13_sp : s13.sp = s0.sp := by rw [hs13_sp0, hs12_sp]
    have hs13_c : s13.pstate.c =
        decide (2 ^ 64 ≤ genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) := by
      rw [hs13_c0, hs12_x9, hs12_x8, hgms_nat, hprod_nat]
    have hs13_x9 : s13.readReg64 (.gpr 9#5) =
        BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) +
        BitVec.ofNat 64 (slotVal m a * slotDurationMs m a) := by
      rw [hs13_x9_0, hs12_x9, hs12_x8]
    have hs13_x6 : s13.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs13_regs0 6#5 (by decide), hs12_x6]
    have hs13_x3 : s13.readReg64 (.gpr 3#5) = addr a.out := by rw [hs13_regs0 3#5 (by decide), hs12_x3]
    -- Step 13: b.cs +0x14
    have hfetch13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
      rw [← dec13, hs13_pc, hs13_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨13, by rw [words0_size]; decide⟩
    obtain ⟨s14, hs14_eq⟩ : ∃ s14 : Arm64.State, s14 = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
    have hst13 := step_i13 e.prog s13
    rw [← hs14_eq] at hst13
    obtain ⟨hs14_pc0, hs14_mem0, hs14_run0, hs14_sp0, hs14_regs0⟩ := hst13
    have hs14_mem : s14.mem = s0.mem := by rw [hs14_mem0, hs13_mem]
    have hs14_run : s14.status = .Running := by rw [hs14_run0, hs13_run]
    have hs14_sp : s14.sp = s0.sp := by rw [hs14_sp0, hs13_sp]
    have hev11 : (e.mkEvent i11 s11).accesses = [] := by rw [hmk]; simp [mkEv, i11, dataAccesses]
    have hev12 : (e.mkEvent i12 s12).accesses = [] := by rw [hmk]; simp [mkEv, i12, dataAccesses]
    have hev13 : (e.mkEvent i13 s13).accesses = [] := by rw [hmk]; simp [mkEv, i13, dataAccesses]
    by_cases hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64
    · have hpath_eq : pathOf m a = .ok := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_left hadd]
      have hc_f : s13.pstate.c = false := by rw [hs13_c]; exact decide_eq_false (by omega)
      have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
        rw [hs14_pc0, hc_f, ite_eq_right (by decide), hs13_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      have hs14_x9 : s14.readReg64 (.gpr 9#5) =
          BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) := by
        rw [hs14_regs0, hs13_x9]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hgms_nat, hprod_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadd]
      have hs14_x6 : s14.readReg64 (.gpr 6#5) = 1000#64 := by rw [hs14_regs0, hs13_x6]
      have hs14_x3 : s14.readReg64 (.gpr 3#5) = addr a.out := by rw [hs14_regs0, hs13_x3]
      have hs14_x6_nz : s14.readReg64 (.gpr 6#5) ≠ 0#64 := by rw [hs14_x6]; decide
      -- Step 14: udiv x9, x9, x6
      have hfetch14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
        rw [← dec14, hs14_pc, hs14_mem, hprog]
        exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨14, by rw [words0_size]; decide⟩
      obtain ⟨s15, hs15_eq⟩ : ∃ s15 : Arm64.State, s15 = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
      have hst14 := step_i14 e.prog s14 hs14_x6_nz
      rw [← hs15_eq] at hst14
      obtain ⟨hs15_pc0, hs15_mem0, hs15_run0, hs15_sp0, hs15_x9_0, hs15_regs0⟩ := hst14
      have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
        rw [hs15_pc0, hs14_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs15_mem : s15.mem = s0.mem := by rw [hs15_mem0, hs14_mem]
      have hs15_run : s15.status = .Running := by rw [hs15_run0, hs14_run]
      have hs15_sp : s15.sp = s0.sp := by rw [hs15_sp0, hs14_sp]
      have hdiv_lt : (genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000 < 2 ^ 64 := by
        omega
      have hs15_x9 : s15.readReg64 (.gpr 9#5) =
          BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000) := by
        rw [hs15_x9_0, hs14_x9, hs14_x6]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadd,
          show (1000#64 : BitVec 64).toNat = 1000 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]
      have hs15_x3 : s15.readReg64 (.gpr 3#5) = addr a.out := by rw [hs15_regs0 3#5 (by decide), hs14_x3]
      -- Step 15: str x9, [x3]
      have hfetch15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
        rw [← dec15, hs15_pc, hs15_mem, hprog]
        exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨15, by rw [words0_size]; decide⟩
      obtain ⟨s16, hs16_eq⟩ : ∃ s16 : Arm64.State, s16 = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
      have hst15 := step_i15 e.prog s15 (addr a.out)
        (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000))
        hs15_x3 hs15_x9 (by rw [hs15_mem]; exact hcanW_o)
      rw [← hs16_eq] at hst15
      obtain ⟨hs16_pc0, hs16_mem0, hs16_run0, hs16_sp0, hs16_regs0⟩ := hst15
      have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
        rw [hs16_pc0, hs15_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs16_mem : s16.mem = s0.mem.write64 (addr a.out)
          (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) := by
        rw [hs16_mem0, hs15_mem]
      have hs16_run : s16.status = .Running := by rw [hs16_run0, hs15_run]
      have hs16_sp : s16.sp = s0.sp := by rw [hs16_sp0, hs15_sp]
      have hapart_img : ∀ p, Within a.out 8 p → ¬Within e.base.toNat 80 p := by
        intro p hp himg
        exact hadm.dataApart p hp (by simpa [image, htb] using himg)
      have hs16_load : e.prog.CodeLoaded s16.mem := by
        rw [hs16_mem, hprog]
        exact write64_CodeLoaded e.base s0.mem a.out _ hout_fit (by rw [← hprog]; exact hload) hapart_img
      -- Step 16: mov x0, #0
      have hfetch16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by
        rw [← dec16, hs16_pc, hprog]
        exact fetch_word_at e.base words0 s16.mem (by rw [← hprog]; exact hs16_load) ⟨16, by rw [words0_size]; decide⟩
      obtain ⟨s17, hs17_eq⟩ : ∃ s17 : Arm64.State, s17 = e.prog.evalInst i16 s16 := ⟨_, rfl⟩
      have hst16 := step_movz e.prog s16 0#5 0#16 (by decide)
      dsimp only [i16] at hs17_eq
      rw [← hs17_eq] at hst16
      obtain ⟨hs17_pc0, hs17_mem0, hs17_run0, hs17_sp0, _, hs17_x0_0, hs17_regs0⟩ := hst16
      have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
        rw [hs17_pc0, hs16_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs17_mem : s17.mem = s16.mem := hs17_mem0
      have hs17_run : s17.status = .Running := by rw [hs17_run0, hs16_run]
      have hs17_sp : s17.sp = s0.sp := by rw [hs17_sp0, hs16_sp]
      have hs17_x0 : s17.readReg64 (.gpr 0#5) = 0#64 := by rw [hs17_x0_0]; decide
      have hs17_load : e.prog.CodeLoaded s17.mem := hs17_mem ▸ hs16_load
      have hs17_x30 : s17.readReg64 (.gpr 30#5) = ret e := by
        rw [hs17_regs0 30#5 (by decide), hs16_regs0, hs15_regs0 30#5 (by decide), hs14_regs0,
          hs13_regs0 30#5 (by decide), hs12_regs0 30#5 (by decide), hs11_regs0, hs10_regs0 30#5 (by decide),
          hs9_regs0 30#5 (by decide), hs8_regs0 30#5 (by decide), hs7_regs0, hs6_regs0 30#5 (by decide),
          hs5_regs0 30#5 (by decide), hs4_regs0 30#5 (by decide), hs3_regs0 30#5 (by decide),
          hs2_regs0 30#5 (by decide), hs1_regs0 30#5 (by decide)]; rfl
      -- Step 17: ret
      have hfetch17 : e.prog.fetchMem s17.mem s17.pc = some i17 := by
        rw [← dec17, hs17_pc, hprog]
        exact fetch_word_at e.base words0 s17.mem (by rw [← hprog]; exact hs17_load) ⟨17, by rw [words0_size]; decide⟩
      obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i17 s17 := ⟨_, rfl⟩
      have hst17 := step_ret e.prog i17 rfl s17 (ret e) hs17_x30
      rw [← hf_eq] at hst17
      obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst17
      have hf_mem : f.mem = s0.mem.write64 (addr a.out)
          (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) := by
        rw [hf_mem0, hs17_mem, hs16_mem]
      have hev14 : (e.mkEvent i14 s14).accesses = [] := by rw [hmk]; simp [mkEv, i14, dataAccesses]
      have hev15 : (e.mkEvent i15 s15).accesses = [⟨true, addr a.out, 8⟩] := by
        rw [hmk]; simp only [mkEv, i15, dataAccesses_str, hs15_x3, BitVec.add_zero]
      have hev16 : (e.mkEvent i16 s16).accesses = [] := by rw [hmk]; simp [mkEv, i16, dataAccesses]
      have hev17 : (e.mkEvent i17 s17).accesses = [] := by rw [hmk]; simp [mkEv, i17, dataAccesses]
      let evs : List Event :=
        [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
         e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7,
         e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11,
         e.mkEvent i12 s12, e.mkEvent i13 s13, e.mkEvent i14 s14, e.mkEvent i15 s15,
         e.mkEvent i16 s16, e.mkEvent i17 s17]
      have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
        refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
        refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
        refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
        refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
        refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
        refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
        refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
        refine dwalk_flat_step_eq hs7_run hfetch7 rfl rfl hs8_eq ?_
        refine dwalk_flat_step_eq hs8_run hfetch8 rfl rfl hs9_eq ?_
        refine dwalk_flat_step_eq hs9_run hfetch9 rfl rfl hs10_eq ?_
        refine dwalk_flat_step_eq hs10_run hfetch10 rfl rfl hs11_eq ?_
        refine dwalk_flat_step_eq hs11_run hfetch11 rfl rfl hs12_eq ?_
        refine dwalk_flat_step_eq hs12_run hfetch12 rfl rfl hs13_eq ?_
        refine dwalk_flat_step_eq hs13_run hfetch13 rfl rfl hs14_eq ?_
        refine dwalk_flat_step_eq hs14_run hfetch14 rfl rfl hs15_eq ?_
        refine dwalk_flat_step_eq hs15_run hfetch15 rfl rfl hs16_eq ?_
        refine dwalk_flat_step_eq hs16_run hfetch16 rfl rfl hs17_eq ?_
        rw [hf_eq]; exact DWalk.last hs17_run hfetch17 rfl (by rw [← hf_eq, hf_run0, hs17_run])
      have hflat : evs.flatMap Event.accesses = expectedAccesses a (pathOf m a) := by
        rw [hpath_eq]; unfold expectedAccesses
        simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10,
          hev11, hev12, hev13, hev14, hev15, hev16, hev17]
      have hcalls : calls e evs = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mkEv] <;> decide
      have hstk : stackUse e evs = 0 := by
        apply stackUse_eq_zero_of_sp; intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hmk]; rfl
        · rw [hmk]; exact hs1_sp
        · rw [hmk]; exact hs2_sp
        · rw [hmk]; exact hs3_sp
        · rw [hmk]; exact hs4_sp
        · rw [hmk]; exact hs5_sp
        · rw [hmk]; exact hs6_sp
        · rw [hmk]; exact hs7_sp
        · rw [hmk]; exact hs8_sp
        · rw [hmk]; exact hs9_sp
        · rw [hmk]; exact hs10_sp
        · rw [hmk]; exact hs11_sp
        · rw [hmk]; exact hs12_sp
        · rw [hmk]; exact hs13_sp
        · rw [hmk]; exact hs14_sp
        · rw [hmk]; exact hs15_sp
        · rw [hmk]; exact hs16_sp
        · rw [hmk]; exact hs17_sp
      have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
        intro p hp
        unfold dataBytes at hp
        rw [hflat, hpath_eq] at hp
        dsimp only [expectedAccesses] at hp
        rw [ite_eq_left rfl, List.filter_append] at hp
        exact hreads_in_base p (by simpa using hp)
      have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
        intro p hp
        unfold dataBytes at hp
        rw [hflat, hpath_eq] at hp
        dsimp only [expectedAccesses] at hp
        rw [ite_eq_left rfl, List.filter_append] at hp
        have hp1 : p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩ := (by simpa using hp : _ ∧ _).1
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
        rcases hp1 with ⟨j, hj, rfl⟩
        exact within_of_add hout_fit hj
      refine ⟨f, evs, hdwalk, hflat, ?_, hcalls, by rw [hstk]; simp, by rw [hpath_eq]; rfl,
        fun _ => ?_, fun p hnw => ?_, hreads_in, hwrites_in, ?_⟩
      · rw [hpath_eq]; dsimp only [project, argReg]
        rw [ite_eq_left rfl, hf_regs 0#5, hs17_x0]; decide
      · refine ⟨hdiv_lt, ?_⟩
        rw [hf_mem]
        rw [readLE_write64 s0.mem a.out _ hout_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]
      · rw [hf_mem, read8_write64_outside s0.mem a.out hout_fit _ p hnw, hadm.memory p]
      · refine ⟨hf_pc, by rw [hf_sp0, hs17_sp], fun k hk1 hk2 => ?_, ?_⟩
        · dsimp only [argReg]
          have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 0 at this; omega
          have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 6 at this; omega
          have hne7 : BitVec.ofNat 5 k ≠ 7#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 7 at this; omega
          have hne8 : BitVec.ofNat 5 k ≠ 8#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 8 at this; omega
          have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 9 at this; omega
          have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 4 at this; omega
          have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 5 at this; omega
          rw [hf_regs _, hs17_regs0 _ hne0, hs16_regs0, hs15_regs0 _ hne9, hs14_regs0,
            hs13_regs0 _ hne9, hs12_regs0 _ hne8, hs11_regs0, hs10_regs0 _ hne8,
            hs9_regs0 _ hne7, hs8_regs0 _ hne9, hs7_regs0, hs6_regs0 _ hne9,
            hs5_regs0 _ hne8, hs4_regs0 _ hne7, hs3_regs0 _ hne6, hs2_regs0 _ hne5, hs1_regs0 _ hne4]
        · dsimp only [argReg]
          rw [hf_regs _, hs17_regs0 _ (by decide), hs16_regs0, hs15_regs0 _ (by decide), hs14_regs0,
            hs13_regs0 _ (by decide), hs12_regs0 _ (by decide), hs11_regs0, hs10_regs0 _ (by decide),
            hs9_regs0 _ (by decide), hs8_regs0 _ (by decide), hs7_regs0, hs6_regs0 _ (by decide),
            hs5_regs0 _ (by decide), hs4_regs0 _ (by decide), hs3_regs0 _ (by decide),
            hs2_regs0 _ (by decide), hs1_regs0 _ (by decide)]
    · -- Overflow at add
      have hpath_eq : pathOf m a = .ovAdd := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_right hadd]
      have hc_t : s13.pstate.c = true := by rw [hs13_c]; exact decide_eq_true (by omega)
      have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
        rw [hs14_pc0, hc_t, ite_eq_left rfl, hs13_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- Step 18: mov x0, #4
      have hfetch18 : e.prog.fetchMem s14.mem s14.pc = some i18 := by
        rw [← dec18, hs14_pc, hs14_mem, hprog]
        exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨18, by rw [words0_size]; decide⟩
      obtain ⟨s15, hs15_eq⟩ : ∃ s15 : Arm64.State, s15 = e.prog.evalInst i18 s14 := ⟨_, rfl⟩
      have hst18 := step_movz e.prog s14 0#5 4#16 (by decide)
      dsimp only [i18] at hs15_eq
      rw [← hs15_eq] at hst18
      obtain ⟨hs15_pc0, hs15_mem0, hs15_run0, hs15_sp0, _, hs15_x0_0, hs15_regs0⟩ := hst18
      have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
        rw [hs15_pc0, hs14_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs15_mem : s15.mem = s0.mem := by rw [hs15_mem0, hs14_mem]
      have hs15_run : s15.status = .Running := by rw [hs15_run0, hs14_run]
      have hs15_sp : s15.sp = s0.sp := by rw [hs15_sp0, hs14_sp]
      have hs15_x0 : s15.readReg64 (.gpr 0#5) = 4#64 := by rw [hs15_x0_0]; decide
      have hs15_x30 : s15.readReg64 (.gpr 30#5) = ret e := by
        rw [hs15_regs0 30#5 (by decide), hs14_regs0, hs13_regs0 30#5 (by decide),
          hs12_regs0 30#5 (by decide), hs11_regs0, hs10_regs0 30#5 (by decide),
          hs9_regs0 30#5 (by decide), hs8_regs0 30#5 (by decide), hs7_regs0,
          hs6_regs0 30#5 (by decide), hs5_regs0 30#5 (by decide), hs4_regs0 30#5 (by decide),
          hs3_regs0 30#5 (by decide), hs2_regs0 30#5 (by decide), hs1_regs0 30#5 (by decide)]; rfl
      -- Step 19: ret
      have hfetch19 : e.prog.fetchMem s15.mem s15.pc = some i19 := by
        rw [← dec19, hs15_pc, hs15_mem, hprog]
        exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨19, by rw [words0_size]; decide⟩
      obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i19 s15 := ⟨_, rfl⟩
      have hst19 := step_ret e.prog i19 rfl s15 (ret e) hs15_x30
      rw [← hf_eq] at hst19
      obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst19
      have hf_mem : f.mem = s0.mem := by rw [hf_mem0, hs15_mem]
      have hev18 : (e.mkEvent i18 s14).accesses = [] := by rw [hmk]; simp [mkEv, i18, dataAccesses]
      have hev19 : (e.mkEvent i19 s15).accesses = [] := by rw [hmk]; simp [mkEv, i19, dataAccesses]
      let evs : List Event :=
        [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
         e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7,
         e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11,
         e.mkEvent i12 s12, e.mkEvent i13 s13, e.mkEvent i18 s14, e.mkEvent i19 s15]
      have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
        refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
        refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
        refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
        refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
        refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
        refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
        refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
        refine dwalk_flat_step_eq hs7_run hfetch7 rfl rfl hs8_eq ?_
        refine dwalk_flat_step_eq hs8_run hfetch8 rfl rfl hs9_eq ?_
        refine dwalk_flat_step_eq hs9_run hfetch9 rfl rfl hs10_eq ?_
        refine dwalk_flat_step_eq hs10_run hfetch10 rfl rfl hs11_eq ?_
        refine dwalk_flat_step_eq hs11_run hfetch11 rfl rfl hs12_eq ?_
        refine dwalk_flat_step_eq hs12_run hfetch12 rfl rfl hs13_eq ?_
        refine dwalk_flat_step_eq hs13_run hfetch13 rfl rfl hs14_eq ?_
        refine dwalk_flat_step_eq hs14_run hfetch18 rfl rfl hs15_eq ?_
        rw [hf_eq]; exact DWalk.last hs15_run hfetch19 rfl (by rw [← hf_eq, hf_run0, hs15_run])
      have hflat : evs.flatMap Event.accesses = expectedAccesses a (pathOf m a) := by
        rw [hpath_eq]; unfold expectedAccesses
        simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10,
          hev11, hev12, hev13, hev18, hev19]
      have hcalls : calls e evs = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mkEv] <;> decide
      have hstk : stackUse e evs = 0 := by
        apply stackUse_eq_zero_of_sp; intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hmk]; rfl
        · rw [hmk]; exact hs1_sp
        · rw [hmk]; exact hs2_sp
        · rw [hmk]; exact hs3_sp
        · rw [hmk]; exact hs4_sp
        · rw [hmk]; exact hs5_sp
        · rw [hmk]; exact hs6_sp
        · rw [hmk]; exact hs7_sp
        · rw [hmk]; exact hs8_sp
        · rw [hmk]; exact hs9_sp
        · rw [hmk]; exact hs10_sp
        · rw [hmk]; exact hs11_sp
        · rw [hmk]; exact hs12_sp
        · rw [hmk]; exact hs13_sp
        · rw [hmk]; exact hs14_sp
        · rw [hmk]; exact hs15_sp
      have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
        intro p hp
        unfold dataBytes at hp
        rw [hflat, hpath_eq] at hp
        dsimp only [expectedAccesses] at hp
        rw [ite_eq_right (by decide)] at hp
        exact hreads_in_base p hp
      have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
        intro p hp
        unfold dataBytes at hp
        rw [hflat, hpath_eq] at hp
        dsimp only [expectedAccesses] at hp
        rw [ite_eq_right (by decide)] at hp
        simp at hp
      refine ⟨f, evs, hdwalk, hflat, ?_, hcalls, (by rw [hstk]; simp), (by rw [hpath_eq]; rfl),
        (fun h => absurd h (by rw [hpath_eq]; decide)), (fun p _ => by rw [hf_mem, hadm.memory p]),
        hreads_in, hwrites_in, ?_⟩
      · rw [hpath_eq]; dsimp only [project, argReg]
        rw [ite_eq_right (by decide), hf_regs 0#5, hs15_x0]; decide
      · refine ⟨hf_pc, by rw [hf_sp0, hs15_sp], fun k hk1 hk2 => ?_, ?_⟩
        · dsimp only [argReg]
          have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 0 at this; omega
          have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 6 at this; omega
          have hne7 : BitVec.ofNat 5 k ≠ 7#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 7 at this; omega
          have hne8 : BitVec.ofNat 5 k ≠ 8#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 8 at this; omega
          have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 9 at this; omega
          have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 4 at this; omega
          have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 5 at this; omega
          rw [hf_regs _, hs15_regs0 _ hne0, hs14_regs0, hs13_regs0 _ hne9, hs12_regs0 _ hne8,
            hs11_regs0, hs10_regs0 _ hne8, hs9_regs0 _ hne7, hs8_regs0 _ hne9, hs7_regs0,
            hs6_regs0 _ hne9, hs5_regs0 _ hne8, hs4_regs0 _ hne7, hs3_regs0 _ hne6,
            hs2_regs0 _ hne5, hs1_regs0 _ hne4]
        · dsimp only [argReg]
          rw [hf_regs _, hs15_regs0 _ (by decide), hs14_regs0, hs13_regs0 _ (by decide),
            hs12_regs0 _ (by decide), hs11_regs0, hs10_regs0 _ (by decide),
            hs9_regs0 _ (by decide), hs8_regs0 _ (by decide), hs7_regs0,
            hs6_regs0 _ (by decide), hs5_regs0 _ (by decide), hs4_regs0 _ (by decide),
            hs3_regs0 _ (by decide), hs2_regs0 _ (by decide), hs1_regs0 _ (by decide)]
  · -- Overflow at mul
    have hpath_eq : pathOf m a = .ovMul := by unfold pathOf; rw [ite_eq_right hmul]
    have hpos : 0 < (slotVal m a * slotDurationMs m a) / 2 ^ 64 := Nat.div_pos (Nat.le_of_not_lt hmul) (by decide)
    have hx8_nz : s10.readReg64 (.gpr 8#5) ≠ 0#64 := fun h => by
      rw [hs10_x8] at h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt] at this
      exact Nat.ne_of_gt hpos this
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
      rw [hs11_pc0, ite_eq_left hx8_nz, hs10_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 18: mov x0, #4
    have hfetch18 : e.prog.fetchMem s11.mem s11.pc = some i18 := by
      rw [← dec18, hs11_pc, hs11_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨18, by rw [words0_size]; decide⟩
    obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Arm64.State, s12 = e.prog.evalInst i18 s11 := ⟨_, rfl⟩
    have hst18 := step_movz e.prog s11 0#5 4#16 (by decide)
    dsimp only [i18] at hs12_eq
    rw [← hs12_eq] at hst18
    obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, _, hs12_x0_0, hs12_regs0⟩ := hst18
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
      rw [hs12_pc0, hs11_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs12_mem : s12.mem = s0.mem := by rw [hs12_mem0, hs11_mem]
    have hs12_run : s12.status = .Running := by rw [hs12_run0, hs11_run]
    have hs12_sp : s12.sp = s0.sp := by rw [hs12_sp0, hs11_sp]
    have hs12_x0 : s12.readReg64 (.gpr 0#5) = 4#64 := by rw [hs12_x0_0]; decide
    have hs12_x30 : s12.readReg64 (.gpr 30#5) = ret e := by
      rw [hs12_regs0 30#5 (by decide), hs11_regs0, hs10_regs0 30#5 (by decide),
        hs9_regs0 30#5 (by decide), hs8_regs0 30#5 (by decide), hs7_regs0,
        hs6_regs0 30#5 (by decide), hs5_regs0 30#5 (by decide), hs4_regs0 30#5 (by decide),
        hs3_regs0 30#5 (by decide), hs2_regs0 30#5 (by decide), hs1_regs0 30#5 (by decide)]; rfl
    -- Step 19: ret
    have hfetch19 : e.prog.fetchMem s12.mem s12.pc = some i19 := by
      rw [← dec19, hs12_pc, hs12_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨19, by rw [words0_size]; decide⟩
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i19 s12 := ⟨_, rfl⟩
    have hst19 := step_ret e.prog i19 rfl s12 (ret e) hs12_x30
    rw [← hf_eq] at hst19
    obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hst19
    have hf_mem : f.mem = s0.mem := by rw [hf_mem0, hs12_mem]
    have hev18 : (e.mkEvent i18 s11).accesses = [] := by rw [hmk]; simp [mkEv, i18, dataAccesses]
    have hev19 : (e.mkEvent i19 s12).accesses = [] := by rw [hmk]; simp [mkEv, i19, dataAccesses]
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
       e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7,
       e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i18 s11, e.mkEvent i19 s12]
    have hdwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
      refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
      refine dwalk_flat_step_eq hs7_run hfetch7 rfl rfl hs8_eq ?_
      refine dwalk_flat_step_eq hs8_run hfetch8 rfl rfl hs9_eq ?_
      refine dwalk_flat_step_eq hs9_run hfetch9 rfl rfl hs10_eq ?_
      refine dwalk_flat_step_eq hs10_run hfetch10 rfl rfl hs11_eq ?_
      refine dwalk_flat_step_eq hs11_run hfetch18 rfl rfl hs12_eq ?_
      rw [hf_eq]; exact DWalk.last hs12_run hfetch19 rfl (by rw [← hf_eq, hf_run0, hs12_run])
    have hflat : evs.flatMap Event.accesses = expectedAccesses a (pathOf m a) := by
      rw [hpath_eq]; unfold expectedAccesses
      simp [evs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev18, hev19]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> simp [mkEv] <;> decide
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · rw [hmk]; rfl
      · rw [hmk]; exact hs1_sp
      · rw [hmk]; exact hs2_sp
      · rw [hmk]; exact hs3_sp
      · rw [hmk]; exact hs4_sp
      · rw [hmk]; exact hs5_sp
      · rw [hmk]; exact hs6_sp
      · rw [hmk]; exact hs7_sp
      · rw [hmk]; exact hs8_sp
      · rw [hmk]; exact hs9_sp
      · rw [hmk]; exact hs10_sp
      · rw [hmk]; exact hs11_sp
      · rw [hmk]; exact hs12_sp
    have hreads_in : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      unfold dataBytes at hp
      rw [hflat, hpath_eq] at hp
      dsimp only [expectedAccesses] at hp
      rw [ite_eq_right (by decide)] at hp
      exact hreads_in_base p hp
    have hwrites_in : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
      intro p hp
      unfold dataBytes at hp
      rw [hflat, hpath_eq] at hp
      dsimp only [expectedAccesses] at hp
      rw [ite_eq_right (by decide)] at hp
      simp at hp
    refine ⟨f, evs, hdwalk, hflat, ?_, hcalls, (by rw [hstk]; simp), (by rw [hpath_eq]; rfl),
      (fun h => absurd h (by rw [hpath_eq]; decide)), (fun p _ => by rw [hf_mem, hadm.memory p]),
      hreads_in, hwrites_in, ?_⟩
    · rw [hpath_eq]; dsimp only [project, argReg]
      rw [ite_eq_right (by decide), hf_regs 0#5, hs12_x0]; decide
    · refine ⟨hf_pc, by rw [hf_sp0, hs12_sp], fun k hk1 hk2 => ?_, ?_⟩
      · dsimp only [argReg]
        have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 0 at this; omega
        have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
          intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 6 at this; omega
        have hne7 : BitVec.ofNat 5 k ≠ 7#5 := by
          intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 7 at this; omega
        have hne8 : BitVec.ofNat 5 k ≠ 8#5 := by
          intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 8 at this; omega
        have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
          intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 9 at this; omega
        have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
          intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 4 at this; omega
        have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 5 at this; omega
        rw [hf_regs _, hs12_regs0 _ hne0, hs11_regs0, hs10_regs0 _ hne8, hs9_regs0 _ hne7,
          hs8_regs0 _ hne9, hs7_regs0, hs6_regs0 _ hne9, hs5_regs0 _ hne8,
          hs4_regs0 _ hne7, hs3_regs0 _ hne6, hs2_regs0 _ hne5, hs1_regs0 _ hne4]
      · dsimp only [argReg]
        rw [hf_regs _, hs12_regs0 _ (by decide), hs11_regs0, hs10_regs0 _ (by decide),
          hs9_regs0 _ (by decide), hs8_regs0 _ (by decide), hs7_regs0,
          hs6_regs0 _ (by decide), hs5_regs0 _ (by decide), hs4_regs0 _ (by decide),
          hs3_regs0 _ (by decide), hs2_regs0 _ (by decide), hs1_regs0 _ (by decide)]

set_option maxHeartbeats 1600000 in
private theorem result_of_status (m : Lantern.Reference.Memory) (a : Args)
    (st : Nat) (aft : Lantern.Reference.Memory)
    (hstat : st = (if pathOf m a = .ok then Status.OK else Status.INVALID_OVERFLOW))
    (hok : pathOf m a = .ok →
      HoldsU64 aft a.out ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) :
    spec.result m a st aft := by
  dsimp only [spec, ComputeTimeAtSlot.spec]
  by_cases hmul : slotVal m a * slotDurationMs m a < 2 ^ 64
  · by_cases hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64
    · have hp : pathOf m a = .ok := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_left hadd]
      rw [result_ok hmul hadd]
      rw [hp, ite_eq_left rfl] at hstat
      exact ⟨hstat, hok hp⟩
    · have hp : pathOf m a = .ovAdd := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_right hadd]
      rw [result_overflow (Or.inr (by omega))]
      rw [hp, ite_eq_right (by decide)] at hstat
      exact hstat
  · have hp : pathOf m a = .ovMul := by unfold pathOf; rw [ite_eq_right hmul]
    rw [result_overflow (Or.inl (by omega))]
    rw [hp, ite_eq_right (by decide)] at hstat
    exact hstat

set_option maxHeartbeats 1600000 in
theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hdwalk, _, hstat, hcalls, hstk, hsteps, hok, hmem, hreads, hwrites, hret⟩ :=
    exec_fn e m a hent hfix hadm
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    { result := result_of_status m a (project e f evs).status (project e f evs).after hstat
        (by dsimp only [project]; exact hok)
      writes := fun p hp => Or.inl (hwrites p hp)
      reads := fun p hp => Or.inl (hreads p hp)
      unchanged := fun p hnw _ _ => hmem p hnw
      rollback := fun _ _ hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
      stack := by dsimp only [project]; exact hstk
      steps := by dsimp only [project]; rw [hsteps]; dsimp only [stepBound]; cases pathOf m a <;> decide
      effects := rfl }
  refine ⟨⟨f, project e f evs, evs, hdwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hdwalk', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdwalk hdwalk'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨hfix₁, hadm₁⟩ ⟨hfix₂, hadm₂⟩
    hsame hpub ⟨evs₁, hdwalk₁, htr₁⟩ ⟨evs₂, hdwalk₂, htr₂⟩
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htext_eq, _, hstack_eq, _, hsp_eq, _⟩ := hsame
  have hfilt_eq : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq, hstack_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htext_eq])
    rw [hstk, himg]
  have hg_fit := hent₁.2.1
  have hs_fit := hent₁.2.2.2.1
  have hcfg_fit := hent₁.2.2.2.2.2.1
  have hg_eq : genesisTimeVal m₁ a = genesisTimeVal m₂ a := by
    apply u64At_eq_of_public a
    · intro j hj; rw [← addr_add_nat _ j (by unfold Fits at hg_fit; omega)]; exact Or.inl (within_of_add hg_fit hj)
    · exact hpub
  have hs_eq : slotVal m₁ a = slotVal m₂ a := by
    apply u64At_eq_of_public a
    · intro j hj; rw [← addr_add_nat _ j (by unfold Fits at hs_fit; omega)]; exact Or.inr (Or.inl (within_of_add hs_fit hj))
    · exact hpub
  have hdur_eq : slotDurationMs m₁ a = slotDurationMs m₂ a := by
    apply u64At_eq_of_public a
    · intro j hj
      dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, addr, Lantern.Reference.addr]
      have hlt : a.config + CONFIG_SLOT_DURATION_MS + j < 2 ^ 64 := by
        unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_SLOT_DURATION_MS; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_SLOT_DURATION_MS CONFIG_SIZE; right; right; omega
    · exact hpub
  have hpath_eq : pathOf m₁ a = pathOf m₂ a := by unfold pathOf; rw [hg_eq, hs_eq, hdur_eq]
  obtain ⟨f₁', evs₁', hdwalk₁', hflat₁, _, hcalls₁, _, hlen₁, _, _, _, _, _⟩ :=
    exec_fn e₁ m₁ a hent₁ hfix₁ hadm₁
  obtain ⟨f₂', evs₂', hdwalk₂', hflat₂, _, hcalls₂, _, hlen₂, _, _, _, _, _⟩ :=
    exec_fn e₂ m₂ a hent₂ hfix₂ hadm₂
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdwalk₁ hdwalk₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdwalk₂ hdwalk₂'
  rw [htr₁, htr₂]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · unfold dataBytes; rw [hflat₁, hflat₂, hpath_eq, hfilt_eq]
  · unfold dataBytes; rw [hflat₁, hflat₂, hpath_eq, hfilt_eq]
  · rw [hcalls₁, hcalls₂]
  · rw [hlen₁, hlen₂, hpath_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x21000, 0x22000, 0x23000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if (0x20000 ≤ p.toNat ∧ p.toNat < 0x20008) ∨
                (0x21000 ≤ p.toNat ∧ p.toNat < 0x21008) ∨
                (0x22000 ≤ p.toNat ∧ p.toNat < 0x22000 + CONFIG_SIZE) then
          some (some Perm.ro, 0#8)
        else if 0x23000 ≤ p.toNat ∧ p.toNat < 0x23008 then
          some (some Perm.rw, 0#8)
        else
          none }
  let regs0 : Arm64.RegFile :=
    ((((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.genesisTime)).write
      1#5 (addr a.slot)).write 2#5 (addr a.config)).write
      3#5 (addr a.out))
  let s : Arm64.State :=
    { pc := base
      sp := 0x10000#64
      regs := regs0
      pstate := default
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 80
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcodeMem := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hlen : prog.code.length = 80 := by
    rw [ofWords_code_length, Array.length_toList, words0_size]
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcodeMem ⊢
    obtain ⟨h1, h2, hcode⟩ := hcodeMem
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi80 : i < 80 := by rw [← hlen]; exact hi
    have hsub : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb0 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hin : base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      change mem.cells (base + BitVec.ofNat 64 i) = codeMem.cells (base + BitVec.ofNat 64 i)
      dsimp only [mem]; rw [ite_eq_left hin]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  · refine ⟨by decide, by unfold Fits a; decide, by decide, by unfold Fits a; decide,
      by decide, by unfold Fits CONFIG_SIZE a; decide, by decide, by unfold Fits a; decide,
      by unfold Apart a; decide, by unfold Apart a; decide,
      by unfold Apart CONFIG_SIZE a; decide⟩
  · refine
      { loaded := hloaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi4 : i < 4 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            simp [e, s, regs0, argReg, argsList, a, addr, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by simp [stack, e, s] at hp; omega
        dataApart := fun p hw hc => by
          change 0x23000 ≤ p.toNat ∧ p.toNat < 0x23008 at hw
          unfold image Within at hc; dsimp only [e, base] at hc
          change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 80 at hc; omega
        stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
        readPerm := fun p hp => by
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]
            rcases hp with hp | hp | hp
            · change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20008 at hp; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1050); omega
            · change 0x21000 ≤ p.toNat ∧ p.toNat < 0x21008 at hp; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1050); omega
            · change 0x22000 ≤ p.toNat ∧ p.toNat < 0x22000 + CONFIG_SIZE at hp
              change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1050); omega
          have hro : (0x20000 ≤ p.toNat ∧ p.toNat < 0x20008) ∨
              (0x21000 ≤ p.toNat ∧ p.toNat < 0x21008) ∨
              (0x22000 ≤ p.toNat ∧ p.toNat < 0x22000 + CONFIG_SIZE) := by
            rcases hp with hp | hp | hp <;> simp [Within, a, CONFIG_SIZE] at hp ⊢ <;> omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; rw [ite_eq_right hnot_code, ite_eq_left hro]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        writePerm := fun p hp => by
          change 0x23000 ≤ p.toNat ∧ p.toNat < 0x23008 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1050); omega
          have hnot_ro : ¬((0x20000 ≤ p.toNat ∧ p.toNat < 0x20008) ∨
              (0x21000 ≤ p.toNat ∧ p.toNat < 0x21008) ∨
              (0x22000 ≤ p.toNat ∧ p.toNat < 0x22000 + CONFIG_SIZE)) := by
            unfold CONFIG_SIZE; omega
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; rw [ite_eq_right hnot_code, ite_eq_right hnot_ro, ite_eq_left hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.ARM64.lantern_compute_time_at_slot
