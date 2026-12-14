import LanternReference.IsWithinSlotRange
import LanternModels.ARM64.lantern_is_within_slot_rangeImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_within_slot_range` on ARM64
(`Armv8.0-A`, AAPCS64) across all 8 forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 supported OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_is_within_slot_range

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_within_slot_range
open Lantern.Reference
open Lantern.Reference.IsWithinSlotRange
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 262144
set_option maxHeartbeats 800000

abbrev spec := Lantern.Reference.IsWithinSlotRange.spec
abbrev argsList := Lantern.Reference.IsWithinSlotRange.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 32

private theorem words0_size : words0.size = 34 := by decide

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, none⟩

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x1a0#64)
private def i1  : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 17#5) (.gpr 1#5) (.gpr 16#5) .xzr
private def i2  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 4#5) (.gpr 1#5) (.gpr 16#5) .xzr
private def i3  : Arm64.Instr := .cbz .W64 true (.gpr 17#5) 16#64
private def i4  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x10#64)
private def i5  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) .LSL 0
private def i6  : Arm64.Instr := .bCond .CC 8#64
private def i7  : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 4#5) 0#16 0
private def i8  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x280#64)
private def i9  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 5#5) (.gpr 3#5) (.gpr 16#5) .LSL 0
private def i10 : Arm64.Instr := .condSelect .W64 .CSINV (.gpr 5#5) (.gpr 5#5) .xzr .CC
private def i11 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 4#5) .LSL 0
private def i12 : Arm64.Instr := .bCond .CC 0x50#64
private def i13 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 6#5) (.gpr 1#5) (.gpr 2#5) .LSL 0
private def i14 : Arm64.Instr := .bCond .CS 0x40#64
private def i15 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 6#5) (.gpr 6#5) 1#12 false
private def i16 : Arm64.Instr := .bCond .CS 0x38#64
private def i17 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x1a0#64)
private def i18 : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 17#5) (.gpr 6#5) (.gpr 16#5) .xzr
private def i19 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 4#5) (.gpr 6#5) (.gpr 16#5) .xzr
private def i20 : Arm64.Instr := .cbz .W64 true (.gpr 17#5) 16#64
private def i21 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x10#64)
private def i22 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) .LSL 0
private def i23 : Arm64.Instr := .bCond .CC 8#64
private def i24 : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 4#5) 0#16 0
private def i25 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x280#64)
private def i26 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) .LSL 0
private def i27 : Arm64.Instr := .condSelect .W64 .CSINV (.gpr 4#5) (.gpr 4#5) .xzr .CC
private def i28 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0
private def i29 : Arm64.Instr := .bCond .CC 12#64
private def i30 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0
private def i31 : Arm64.Instr := .ret (.gpr 30#5)
private def i32 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i33 : Arm64.Instr := .ret (.gpr 30#5)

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
private theorem dec20 : Arm64.decode words0[20] = some i20 := by decide
private theorem dec21 : Arm64.decode words0[21] = some i21 := by decide
private theorem dec22 : Arm64.decode words0[22] = some i22 := by decide
private theorem dec23 : Arm64.decode words0[23] = some i23 := by decide
private theorem dec24 : Arm64.decode words0[24] = some i24 := by decide
private theorem dec25 : Arm64.decode words0[25] = some i25 := by decide
private theorem dec26 : Arm64.decode words0[26] = some i26 := by decide
private theorem dec27 : Arm64.decode words0[27] = some i27 := by decide
private theorem dec28 : Arm64.decode words0[28] = some i28 := by decide
private theorem dec29 : Arm64.decode words0[29] = some i29 := by decide
private theorem dec30 : Arm64.decode words0[30] = some i30 := by decide
private theorem dec31 : Arm64.decode words0[31] = some i31 := by decide
private theorem dec32 : Arm64.decode words0[32] = some i32 := by decide
private theorem dec33 : Arm64.decode words0[33] = some i33 := by decide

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

private theorem step_umulh (prog : Arm64.Program) (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let s' := prog.evalInst (.dataProc3 .W64 .UMULH (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) / 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC, umulh_val]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_mul (prog : Arm64.Program) (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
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
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_cbnz (prog : Arm64.Program) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.cbz .W64 true (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) ≠ 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr rt) = 0#64
  · have hcond : ((s.readReg64 (.gpr rt) == 0#64) != true) = false := by simp [hz]
    have hs' : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.advancePC, hz]
  · have hcond : ((s.readReg64 (.gpr rt) == 0#64) != true) = true := by simp [hz]
    have hs' : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.setPC, hz]

private theorem step_adds (prog : Arm64.Program) (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = x + y ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)) false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr rd) = _
    rw [writeReg64_readReg64_same _ _ hrd, addWithCarry64_false_res]
  · exact addWithCarry64_false_c _ _
  · intro k hk
    change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_adds_imm1 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 6#5)
    let s' := prog.evalInst i15 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 6#5) = x + 1#64 ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + 1) ∧
    (∀ k : BitVec 5, k ≠ 6#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i15 s =
      ((s.writeReg64 (.gpr 6#5) (AddWithCarry64 (s.readReg64 (.gpr 6#5)) ((1#12 : BitVec 12).zeroExtend 64) false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 6#5)) ((1#12 : BitVec 12).zeroExtend 64) false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i15 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  have h1 : ((1#12 : BitVec 12).zeroExtend 64) = 1#64 := rfl
  rw [heval, h1]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 6#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
  · simpa [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64,
      show (1#64 : BitVec 64).toNat = 1 from rfl] using addWithCarry64_false_c (s.readReg64 (.gpr 6#5)) 1#64
  · intro k hk
    change (s.writeReg64 (.gpr 6#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_bCond_cc (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bCond .CC off) s
    s'.pc = (if !s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.bCond .CC off) s =
      if ConditionHolds .CC s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl
  have hcond : ConditionHolds .CC s.pstate = !s.pstate.c := rfl
  rw [heval, hcond]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bCond_cs (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.bCond .CS off) s =
      if ConditionHolds .CS s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl
  have hcond : ConditionHolds .CS s.pstate = s.pstate.c := rfl
  rw [heval, hcond]
  split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_movn_x4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (.moveWide .W64 .MOVN (.gpr 4#5) 0#16 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hval : ~~~((0#16 : BitVec 16).zeroExtend 64 <<< 0) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    hval, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_csinv_cc (prog : Arm64.Program) (rd : BitVec 5) (hrd : rd ≠ 31#5)
    (s : Arm64.State) :
    let s' := prog.evalInst (.condSelect .W64 .CSINV (.gpr rd) (.gpr rd) .xzr .CC) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) =
      (if !s.pstate.c then s.readReg64 (.gpr rd) else BitVec.ofNat 64 (2 ^ 64 - 1)) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : ~~~(s.readReg .W64 .xzr) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
    simp [Arm64.State.readReg, Arm64.State.readReg64]
  have hcond : ConditionHolds .CC s.pstate = !s.pstate.c := rfl
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect, hcond,
    Arm64.State.readReg, Arm64.State.writeReg]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [advancePC_readReg64, writeReg64_readReg64_diff _ _ _ _ hk]⟩
  rw [advancePC_readReg64, writeReg64_readReg64_same _ _ hrd]
  by_cases hc : (!s.pstate.c) = true
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hxzr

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

private theorem step_cmp (prog : Arm64.Program) (rn rm : BitVec 5) (s : Arm64.State) :
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, sub_carry64_c _ _, ?_⟩
  intro k
  simp [Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64]

private theorem step_movz_x0 (prog : Arm64.Program) (imm : BitVec 16) (s : Arm64.State) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    BitVec.shiftLeft_zero, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (.ret (.gpr 30#5)) s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-! ## Access, Arithmetic & Saturation Helpers -/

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

private def satSlotTime (m : Lantern.Reference.Memory) (a : Args) (sVal : Nat) : Nat :=
  min (sVal * slotDurationMs m a + genesisTimeMs m a) (2 ^ 64 - 1)

private def satWithDisp (x disp : Nat) : Nat :=
  min (x + disp) (2 ^ 64 - 1)

private theorem satSlotTime_lt (m : Lantern.Reference.Memory) (a : Args) (sVal : Nat) :
    satSlotTime m a sVal < 2 ^ 64 := by
  unfold satSlotTime; omega

private theorem satWithDisp_lt (x disp : Nat) : satWithDisp x disp < 2 ^ 64 := by
  unfold satWithDisp; omega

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
    Nat.mod_eq_of_lt (IsWithinSlotRange.u64At_lt m k)]

/-! ## Modular Execution (`slotTime_exec`, `withDisp1_exec`, `withDisp2_exec`, `ret1_exec`, `ret0_exec`) -/

private theorem slotTime_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (wOff : Nat) (hwoff : wOff = 0 ∨ wOff = 17)
    (sReg : BitVec 5) (hsReg : sReg = (if wOff = 0 then 1#5 else 6#5))
    (sVal : Nat) (hsVal : sVal < 2 ^ 64)
    (s0 : Arm64.State)
    (hstore_fit : Fits a.store STORE_FIXED) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hrun0 : s0.status = .Running) (hmem0 : s0.mem = e.state.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * wOff))
    (hsp0 : s0.sp = e.state.sp)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr a.store)
    (hsr : s0.readReg64 (.gpr sReg) = BitVec.ofNat 64 sVal)
    (hx1 : s0.readReg64 (.gpr 1#5) = addr a.slot)
    (hx2 : s0.readReg64 (.gpr 2#5) = addr a.slot_range)
    (hx3 : s0.readReg64 (.gpr 3#5) = addr a.current_time_ms)
    (hcs : (∀ k, 19 ≤ k → k ≤ 29 → s0.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s0.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s0.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ sOut evs,
      DSeg e.prog e.mkEvent s0 sOut evs ∧
      sOut.status = .Running ∧
      sOut.mem = e.state.mem ∧
      sOut.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 8)) ∧
      sOut.sp = e.state.sp ∧
      sOut.readReg64 (.gpr 0#5) = addr a.store ∧
      sOut.readReg64 (.gpr 1#5) = addr a.slot ∧
      sOut.readReg64 (.gpr 2#5) = addr a.slot_range ∧
      sOut.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
      sOut.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a sVal) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → sOut.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sOut.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      sOut.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      evs.flatMap Event.accesses =
        (if 2 ^ 64 ≤ sVal * slotDurationMs m a then
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩]
         else
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ∧
      evs.length =
        (if 2 ^ 64 ≤ sVal * slotDurationMs m a then 5
         else if 2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a then 8
         else 7) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  rcases hfix with ⟨hprog, htb, hmk, heoff⟩
  have hload := hadm.loaded
  have hdur_fit := fits_dur hstore_fit
  have hgen_fit := fits_gen hstore_fit
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using
      addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hadd_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
    simpa [STORE_GENESIS_TIME_MS] using
      addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hcanR_dur : e.state.mem.canRead (addr (a.store + STORE_SLOT_DURATION_MS)) 8 = true :=
    canRead_store_field hadm hdur_fit (by unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega)
  have hcanR_gen : e.state.mem.canRead (addr (a.store + STORE_GENESIS_TIME_MS)) 8 = true :=
    canRead_store_field hadm hgen_fit (by unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega)
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin words0.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode words0[k.val] := by
    intro st k hm hpc
    rw [hprog, hpc, hm]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) k
  have hsReg_ne_0 : sReg ≠ 0#5 := by rcases hwoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_4 : sReg ≠ 4#5 := by rcases hwoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_16 : sReg ≠ 16#5 := by rcases hwoff with rfl | rfl <;> rw [hsReg] <;> decide
  have hsReg_ne_17 : sReg ≠ 17#5 := by rcases hwoff with rfl | rfl <;> rw [hsReg] <;> decide
  let ins0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x1a0#64)
  let ins1 : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 17#5) (.gpr sReg) (.gpr 16#5) .xzr
  let ins2 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 4#5) (.gpr sReg) (.gpr 16#5) .xzr
  let ins3 : Arm64.Instr := .cbz .W64 true (.gpr 17#5) 16#64
  let ins4 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x10#64)
  let ins5 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) .LSL 0
  let ins6 : Arm64.Instr := .bCond .CC 8#64
  let ins7 : Arm64.Instr := .moveWide .W64 .MOVN (.gpr 4#5) 0#16 0
  have hwoff_lt : ∀ j ≤ 7, wOff + j < words0.size := by
    intro j hj; rcases hwoff with rfl | rfl <;> rw [words0_size] <;> omega
  have hdec0 : Arm64.decode (words0[wOff]'(hwoff_lt 0 (by omega))) = some ins0 := by
    rcases hwoff with rfl | rfl; exact dec0; exact dec17
  have hdec1 : Arm64.decode (words0[wOff + 1]'(hwoff_lt 1 (by omega))) = some ins1 := by
    rcases hwoff with rfl | rfl
    · dsimp only [ins1]; rw [hsReg]; exact dec1
    · dsimp only [ins1]; rw [hsReg]; exact dec18
  have hdec2 : Arm64.decode (words0[wOff + 2]'(hwoff_lt 2 (by omega))) = some ins2 := by
    rcases hwoff with rfl | rfl
    · dsimp only [ins2]; rw [hsReg]; exact dec2
    · dsimp only [ins2]; rw [hsReg]; exact dec19
  have hdec3 : Arm64.decode (words0[wOff + 3]'(hwoff_lt 3 (by omega))) = some ins3 := by
    rcases hwoff with rfl | rfl; exact dec3; exact dec20
  have hdec4 : Arm64.decode (words0[wOff + 4]'(hwoff_lt 4 (by omega))) = some ins4 := by
    rcases hwoff with rfl | rfl; exact dec4; exact dec21
  have hdec5 : Arm64.decode (words0[wOff + 5]'(hwoff_lt 5 (by omega))) = some ins5 := by
    rcases hwoff with rfl | rfl; exact dec5; exact dec22
  have hdec6 : Arm64.decode (words0[wOff + 6]'(hwoff_lt 6 (by omega))) = some ins6 := by
    rcases hwoff with rfl | rfl; exact dec6; exact dec23
  have hdec7 : Arm64.decode (words0[wOff + 7]'(hwoff_lt 7 (by omega))) = some ins7 := by
    rcases hwoff with rfl | rfl; exact dec7; exact dec24
  -- Step 0: ldr x16, [x0, #0x1a0]
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some ins0 := by
    rw [← hdec0]; exact hfetch_k s0 ⟨wOff, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hmem0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst ins0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog ins0 s0 16#5 0#5 0x1a0#64 (addr (a.store + STORE_SLOT_DURATION_MS)) rfl (by decide)
    (by rw [hx0, hadd_dur]) (by rw [hmem0]; exact hcanR_dur)
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x16_0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 1)) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_sr : s1.readReg64 (.gpr sReg) = BitVec.ofNat 64 sVal := by rw [hs1_regs sReg hsReg_ne_16, hsr]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs1_regs 3#5 (by decide), hx3]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs1_x16_0, hmem0]; exact read64_eq_ofNat_u64At e.state.mem m hadm.memory _
  have hs1_cs : (∀ k, 19 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s1.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs1_regs 18#5 (by decide)).trans hcs.2.1,
      (hs1_regs 30#5 (by decide)).trans hcs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 16#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs1_regs _ hne).trans (hcs.1 k hk1 hk2)
  have hev0_acc : (e.mkEvent ins0 s0).accesses = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] := by
    rw [hmk]; simp [mkEv, ins0, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hx0, hadd_dur]
  -- Step 1: umulh x17, sReg, x16
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some ins1 := by
    rw [← hdec1]; exact hfetch_k s1 ⟨wOff + 1, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst ins1 s1 := ⟨_, rfl⟩
  have hst1 := step_umulh e.prog 17#5 sReg 16#5 (by decide) s1; rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x17_0, hs2_regs⟩ := hst1
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 2)) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs 0#5 (by decide), hs1_x0]
  have hs2_sr : s2.readReg64 (.gpr sReg) = BitVec.ofNat 64 sVal := by rw [hs2_regs sReg hsReg_ne_17, hs1_sr]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs2_regs 3#5 (by decide), hs1_x3]
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs2_regs 16#5 (by decide), hs1_x16]
  have hsVal_nat : (BitVec.ofNat 64 sVal).toNat = sVal := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal]
  have hdur_nat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
  have hs2_x17 : s2.readReg64 (.gpr 17#5) = BitVec.ofNat 64 ((sVal * slotDurationMs m a) / 2 ^ 64) := by
    rw [hs2_x17_0, hs1_sr, hs1_x16, hsVal_nat, hdur_nat]
  have hs2_cs : (∀ k, 19 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s2.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs2_regs 18#5 (by decide)).trans hs1_cs.2.1,
      (hs2_regs 30#5 (by decide)).trans hs1_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 17#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs2_regs _ hne).trans (hs1_cs.1 k hk1 hk2)
  have hev1_acc : (e.mkEvent ins1 s1).accesses = [] := by rw [hmk]; rfl
  -- Step 2: mul x4, sReg, x16
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some ins2 := by
    rw [← hdec2]; exact hfetch_k s2 ⟨wOff + 2, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst ins2 s2 := ⟨_, rfl⟩
  have hst2 := step_mul e.prog 4#5 sReg 16#5 (by decide) s2; rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x4_0, hs3_regs⟩ := hst2
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 3)) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs 0#5 (by decide), hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs3_regs 1#5 (by decide), hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs3_regs 2#5 (by decide), hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs3_regs 3#5 (by decide), hs2_x3]
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ((sVal * slotDurationMs m a) % 2 ^ 64) := by
    rw [hs3_x4_0, hs2_sr, hs2_x16, hsVal_nat, hdur_nat]
  have hs3_x17 : s3.readReg64 (.gpr 17#5) = BitVec.ofNat 64 ((sVal * slotDurationMs m a) / 2 ^ 64) := by
    rw [hs3_regs 17#5 (by decide), hs2_x17]
  have hs3_cs : (∀ k, 19 ≤ k → k ≤ 29 → s3.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s3.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs3_regs 18#5 (by decide)).trans hs2_cs.2.1,
      (hs3_regs 30#5 (by decide)).trans hs2_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 4#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs3_regs _ hne).trans (hs2_cs.1 k hk1 hk2)
  have hev2_acc : (e.mkEvent ins2 s2).accesses = [] := by rw [hmk]; rfl
  -- Step 3: cbnz x17, +0x10
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some ins3 := by
    rw [← hdec3]; exact hfetch_k s3 ⟨wOff + 3, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hs3_mem hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst ins3 s3 := ⟨_, rfl⟩
  have hst3 := step_cbnz e.prog 17#5 16#64 s3; rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst3
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs, hs3_x0]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs4_regs, hs3_x1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs4_regs, hs3_x2]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs4_regs, hs3_x3]
  have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ((sVal * slotDurationMs m a) % 2 ^ 64) := by
    rw [hs4_regs, hs3_x4]
  have hs4_cs : (∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s4.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
    ⟨fun k hk1 hk2 => (hs4_regs _).trans (hs3_cs.1 k hk1 hk2),
     (hs4_regs 18#5).trans hs3_cs.2.1, (hs4_regs 30#5).trans hs3_cs.2.2⟩
  have hev3_acc : (e.mkEvent ins3 s3).accesses = [] := by rw [hmk]; rfl
  by_cases hov1 : 2 ^ 64 ≤ sVal * slotDurationMs m a
  · have hnz : s3.readReg64 (.gpr 17#5) ≠ 0#64 := by
      rw [hs3_x17, ne_eq, high_zero_iff _ _ hsVal (slotDurationMs_lt m a)]; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 7)) := by
      rw [hs4_pc0, ite_eq_left hnz, hs3_pc, BitVec.add_assoc]
      rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    -- Step 7: mov x4, #-1
    have hf7 : e.prog.fetchMem s4.mem s4.pc = some ins7 := by
      rw [← hdec7]; exact hfetch_k s4 ⟨wOff + 7, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst ins7 s4 := ⟨_, rfl⟩
    have hst7 := step_movn_x4 e.prog s4; rw [← hs5_eq] at hst7
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x4_0, hs5_regs⟩ := hst7
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 8)) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hstart : satSlotTime m a sVal = 2 ^ 64 - 1 := by unfold satSlotTime; omega
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a sVal) := by
      rw [hs5_x4_0, hstart]
    have hseg : DSeg e.prog e.mkEvent s0 s5 [e.mkEvent ins0 s0, e.mkEvent ins1 s1, e.mkEvent ins2 s2,
        e.mkEvent ins3 s3, e.mkEvent ins7 s4] :=
      .step hrun0 hf0 rfl rfl hs1_eq
        (.step hs1_run hf1 rfl rfl hs2_eq
          (.step hs2_run hf2 rfl rfl hs3_eq
            (.step hs3_run hf3 rfl rfl hs4_eq
              (.step hs4_run hf7 rfl rfl hs5_eq (.nil s5)))))
    refine ⟨s5, _, hseg, by rw [hs5_run0, hs4_run], by rw [hs5_mem0, hs4_mem], hs5_pc,
      by rw [hs5_sp0, hs4_sp], by rw [hs5_regs 0#5 (by decide), hs4_x0],
      by rw [hs5_regs 1#5 (by decide), hs4_x1], by rw [hs5_regs 2#5 (by decide), hs4_x2],
      by rw [hs5_regs 3#5 (by decide), hs4_x3], hs5_x4,
      fun k hk1 hk2 => by
        have hne : BitVec.ofNat 5 k ≠ 4#5 := fun heq => by
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        exact (hs5_regs _ hne).trans (hs4_cs.1 k hk1 hk2),
      (hs5_regs 18#5 (by decide)).trans hs4_cs.2.1,
      (hs5_regs 30#5 (by decide)).trans hs4_cs.2.2, ?_, ?_, ?_⟩
    · have hev7_acc : (e.mkEvent ins7 s4).accesses = [] := by rw [hmk]; rfl
      simp [hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev7_acc, hov1]
    · simp [hov1]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
      · exact ⟨hsp0, rfl⟩
      · exact ⟨hs1_sp, rfl⟩
      · exact ⟨hs2_sp, rfl⟩
      · exact ⟨hs3_sp, rfl⟩
      · exact ⟨hs4_sp, rfl⟩
  · have hprod_lt : sVal * slotDurationMs m a < 2 ^ 64 := by omega
    have hz : s3.readReg64 (.gpr 17#5) = 0#64 := by
      rw [hs3_x17, high_zero_iff _ _ hsVal (slotDurationMs_lt m a)]; exact hprod_lt
    have hnotz : ¬(s3.readReg64 (.gpr 17#5) ≠ 0#64) := by simp [hz]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 4)) := by
      rw [hs4_pc0, ite_eq_right hnotz, hs3_pc, BitVec.add_assoc]
      rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hs4_x4' : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (sVal * slotDurationMs m a) := by
      rw [hs4_x4, Nat.mod_eq_of_lt hprod_lt]
    -- Step 4: ldr x16, [x0, #0x10]
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some ins4 := by
      rw [← hdec4]; exact hfetch_k s4 ⟨wOff + 4, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst ins4 s4 := ⟨_, rfl⟩
    have hst4 := step_ldr e.prog ins4 s4 16#5 0#5 0x10#64 (addr (a.store + STORE_GENESIS_TIME_MS)) rfl (by decide)
      (by rw [hs4_x0, hadd_gen]) (by rw [hs4_mem]; exact hcanR_gen)
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x16_0, hs5_regs⟩ := hst4
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 5)) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by rw [hs5_regs 0#5 (by decide), hs4_x0]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs5_regs 1#5 (by decide), hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_x3 : s5.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs5_regs 3#5 (by decide), hs4_x3]
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (sVal * slotDurationMs m a) := by
      rw [hs5_regs 4#5 (by decide), hs4_x4']
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_x16_0, hs4_mem]; exact read64_eq_ofNat_u64At e.state.mem m hadm.memory _
    have hs5_cs : (∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s5.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      refine ⟨fun k hk1 hk2 => ?_, (hs5_regs 18#5 (by decide)).trans hs4_cs.2.1,
        (hs5_regs 30#5 (by decide)).trans hs4_cs.2.2⟩
      have hne : BitVec.ofNat 5 k ≠ 16#5 := fun heq => by
        have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      exact (hs5_regs _ hne).trans (hs4_cs.1 k hk1 hk2)
    have hev4_acc : (e.mkEvent ins4 s4).accesses = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
      rw [hmk]; simp [mkEv, ins4, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hs4_x0, hadd_gen]
    -- Step 5: adds x4, x4, x16
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some ins5 := by
      rw [← hdec5]; exact hfetch_k s5 ⟨wOff + 5, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hs5_mem hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst ins5 s5 := ⟨_, rfl⟩
    have hst5 := step_adds e.prog 4#5 4#5 16#5 (by decide) s5; rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x4_0, hs6_c0, hs6_regs⟩ := hst5
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 6)) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.store := by rw [hs6_regs 0#5 (by decide), hs5_x0]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs6_regs 1#5 (by decide), hs5_x1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs6_regs 2#5 (by decide), hs5_x2]
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs6_regs 3#5 (by decide), hs5_x3]
    have hprod_nat : (BitVec.ofNat 64 (sVal * slotDurationMs m a)).toNat = sVal * slotDurationMs m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod_lt]
    have hgen_nat : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
    have hs6_c : s6.pstate.c = decide (2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs6_c0, hs5_x4, hs5_x16, hprod_nat, hgen_nat]
    have hs6_x4 : s6.readReg64 (.gpr 4#5) =
        BitVec.ofNat 64 (sVal * slotDurationMs m a) + BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs6_x4_0, hs5_x4, hs5_x16]
    have hs6_cs : (∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s6.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      refine ⟨fun k hk1 hk2 => ?_, (hs6_regs 18#5 (by decide)).trans hs5_cs.2.1,
        (hs6_regs 30#5 (by decide)).trans hs5_cs.2.2⟩
      have hne : BitVec.ofNat 5 k ≠ 4#5 := fun heq => by
        have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      exact (hs6_regs _ hne).trans (hs5_cs.1 k hk1 hk2)
    have hev5_acc : (e.mkEvent ins5 s5).accesses = [] := by rw [hmk]; rfl
    -- Step 6: b.lo +0x8
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some ins6 := by
      rw [← hdec6]; exact hfetch_k s6 ⟨wOff + 6, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hs6_mem hs6_pc
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst ins6 s6 := ⟨_, rfl⟩
    have hst6 := step_bCond_cc e.prog 8#64 s6; rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_regs⟩ := hst6
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.store := by rw [hs7_regs, hs6_x0]
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs7_regs, hs6_x1]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs7_regs, hs6_x2]
    have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs7_regs, hs6_x3]
    have hs7_cs : (∀ k, 19 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s7.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
      ⟨fun k hk1 hk2 => (hs7_regs _).trans (hs6_cs.1 k hk1 hk2),
       (hs7_regs 18#5).trans hs6_cs.2.1, (hs7_regs 30#5).trans hs6_cs.2.2⟩
    have hev6_acc : (e.mkEvent ins6 s6).accesses = [] := by rw [hmk]; rfl
    by_cases hov2 : 2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a
    · have hc_t : s6.pstate.c = true := by rw [hs6_c]; exact decide_eq_true hov2
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 7)) := by
        rw [hs7_pc0, hc_t, show (!true) = false from rfl, ite_eq_right (by decide), hs6_pc, BitVec.add_assoc]
        rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      -- Step 7: mov x4, #-1
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some ins7 := by
        rw [← hdec7]; exact hfetch_k s7 ⟨wOff + 7, by rcases hwoff with rfl | rfl <;> rw [words0_size] <;> decide⟩ hs7_mem hs7_pc
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst ins7 s7 := ⟨_, rfl⟩
      have hst7 := step_movn_x4 e.prog s7; rw [← hs8_eq] at hst7
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x4_0, hs8_regs⟩ := hst7
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 8)) := by
        rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      have hstart : satSlotTime m a sVal = 2 ^ 64 - 1 := by unfold satSlotTime; omega
      have hs8_x4 : s8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a sVal) := by
        rw [hs8_x4_0, hstart]
      have hseg : DSeg e.prog e.mkEvent s0 s8 [e.mkEvent ins0 s0, e.mkEvent ins1 s1, e.mkEvent ins2 s2,
          e.mkEvent ins3 s3, e.mkEvent ins4 s4, e.mkEvent ins5 s5, e.mkEvent ins6 s6, e.mkEvent ins7 s7] :=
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
        by rw [hs8_regs 1#5 (by decide), hs7_x1], by rw [hs8_regs 2#5 (by decide), hs7_x2],
        by rw [hs8_regs 3#5 (by decide), hs7_x3], hs8_x4,
        fun k hk1 hk2 => by
          have hne : BitVec.ofNat 5 k ≠ 4#5 := fun heq => by
            have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
          exact (hs8_regs _ hne).trans (hs7_cs.1 k hk1 hk2),
        (hs8_regs 18#5 (by decide)).trans hs7_cs.2.1,
        (hs8_regs 30#5 (by decide)).trans hs7_cs.2.2, ?_, ?_, ?_⟩
      · have hev7_acc : (e.mkEvent ins7 s7).accesses = [] := by rw [hmk]; rfl
        simp [hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hev7_acc, hov1]
      · simp [hov1, hov2]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
        · exact ⟨hsp0, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
        · exact ⟨hs6_sp, rfl⟩
        · exact ⟨hs7_sp, rfl⟩
    · have hadd_lt : sVal * slotDurationMs m a + genesisTimeMs m a < 2 ^ 64 := by omega
      have hc_f : s6.pstate.c = false := by rw [hs6_c]; exact decide_eq_false hov2
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (wOff + 8)) := by
        rw [hs7_pc0, hc_f, show (!false) = true from rfl, ite_eq_left rfl, hs6_pc, BitVec.add_assoc]
        rcases hwoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      have hstart : satSlotTime m a sVal = sVal * slotDurationMs m a + genesisTimeMs m a := by
        unfold satSlotTime; omega
      have hs7_x4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a sVal) := by
        rw [hs7_regs, hs6_x4, hstart, ← BitVec.ofNat_add]
      have hseg : DSeg e.prog e.mkEvent s0 s7 [e.mkEvent ins0 s0, e.mkEvent ins1 s1, e.mkEvent ins2 s2,
          e.mkEvent ins3 s3, e.mkEvent ins4 s4, e.mkEvent ins5 s5, e.mkEvent ins6 s6] :=
        .step hrun0 hf0 rfl rfl hs1_eq
          (.step hs1_run hf1 rfl rfl hs2_eq
            (.step hs2_run hf2 rfl rfl hs3_eq
              (.step hs3_run hf3 rfl rfl hs4_eq
                (.step hs4_run hf4 rfl rfl hs5_eq
                  (.step hs5_run hf5 rfl rfl hs6_eq
                    (.step hs6_run hf6 rfl rfl hs7_eq (.nil s7)))))))
      refine ⟨s7, _, hseg, hs7_run, hs7_mem, hs7_pc, hs7_sp, hs7_x0, hs7_x1, hs7_x2, hs7_x3, hs7_x4,
        hs7_cs.1, hs7_cs.2.1, hs7_cs.2.2, ?_, ?_, ?_⟩
      · simp [hev0_acc, hev1_acc, hev2_acc, hev3_acc, hev4_acc, hev5_acc, hev6_acc, hov1]
      · simp [hov1, hov2]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
        · exact ⟨hsp0, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
        · exact ⟨hs2_sp, rfl⟩
        · exact ⟨hs3_sp, rfl⟩
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
        · exact ⟨hs6_sp, rfl⟩

private theorem withDisp1_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s0 : Arm64.State)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hrun0 : s0.status = .Running) (hmem0 : s0.mem = e.state.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * 8)) (hsp0 : s0.sp = e.state.sp)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr a.store)
    (hx1 : s0.readReg64 (.gpr 1#5) = addr a.slot)
    (hx2 : s0.readReg64 (.gpr 2#5) = addr a.slot_range)
    (hx3 : s0.readReg64 (.gpr 3#5) = addr a.current_time_ms)
    (hx4 : s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a a.slot))
    (hcs : (∀ k, 19 ≤ k → k ≤ 29 → s0.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s0.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s0.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ sOut evs,
      DSeg e.prog e.mkEvent s0 sOut evs ∧
      sOut.status = .Running ∧ sOut.mem = e.state.mem ∧
      sOut.pc = e.base + BitVec.ofNat 64 (4 * 11) ∧ sOut.sp = e.state.sp ∧
      sOut.readReg64 (.gpr 0#5) = addr a.store ∧
      sOut.readReg64 (.gpr 1#5) = addr a.slot ∧
      sOut.readReg64 (.gpr 2#5) = addr a.slot_range ∧
      sOut.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
      sOut.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a a.slot) ∧
      sOut.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (a.current_time_ms + disparity m a) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → sOut.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sOut.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      sOut.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      evs.flatMap Event.accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  rcases hent with ⟨_, hstore_fit, _, _, hcur_lt, _, hclk_lt⟩
  rcases hfix with ⟨hprog, htb, hmk, heoff⟩
  have hload := hadm.loaded
  have hdisp_fit := fits_disp hstore_fit
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    simpa [STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using
      addr_add_nat a.store 640 (by
        unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit; omega)
  have hcanR_disp : e.state.mem.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) 8 = true :=
    canRead_store_field hadm hdisp_fit (by
      unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED CONFIG_SIZE; omega)
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin words0.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode words0[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]; exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) k
  -- Step 8: ldr x16, [x0, #0x280]
  have hf8 : e.prog.fetchMem s0.mem s0.pc = some i8 := by
    rw [← dec8]; exact hfetch_k s0 ⟨8, by rw [words0_size]; decide⟩ hmem0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i8 s0 := ⟨_, rfl⟩
  have hst8 := step_ldr e.prog i8 s0 16#5 0#5 0x280#64 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))
    rfl (by decide) (by rw [hx0, hadd_disp]) (by rw [hmem0]; exact hcanR_disp)
  rw [← hs1_eq] at hst8
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x16_0, hs1_regs⟩ := hst8
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs1_regs 3#5 (by decide), hx3]
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a a.slot) := by rw [hs1_regs 4#5 (by decide), hx4]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (disparity m a) := by
    rw [hs1_x16_0, hmem0]; exact read64_eq_ofNat_u64At e.state.mem m hadm.memory _
  have hs1_cs : (∀ k, 19 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s1.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs1_regs 18#5 (by decide)).trans hcs.2.1,
      (hs1_regs 30#5 (by decide)).trans hcs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 16#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs1_regs _ hne).trans (hcs.1 k hk1 hk2)
  have hev8_acc : (e.mkEvent i8 s0).accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    rw [hmk]; simp [mkEv, i8, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hx0, hadd_disp]
  -- Step 9: adds x5, x3, x16
  have hf9 : e.prog.fetchMem s1.mem s1.pc = some i9 := by
    rw [← dec9]; exact hfetch_k s1 ⟨9, by rw [words0_size]; decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i9 s1 := ⟨_, rfl⟩
  dsimp only [i9] at hs2_eq
  have hst9 := step_adds e.prog 5#5 3#5 16#5 (by decide) s1; rw [← hs2_eq] at hst9
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x5_0, hs2_c0, hs2_regs⟩ := hst9
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hcur_nat : (addr a.current_time_ms).toNat = a.current_time_ms := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]
  have hdisp_nat : (BitVec.ofNat 64 (disparity m a)).toNat = disparity m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (disparity_lt m a)]
  have hs2_c : s2.pstate.c = false := by
    rw [hs2_c0, hs1_x3, hs1_x16, hcur_nat, hdisp_nat]
    exact decide_eq_false (by omega)
  have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (a.current_time_ms + disparity m a) := by
    rw [hs2_x5_0, hs1_x3, hs1_x16, ← BitVec.ofNat_add]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs2_regs 3#5 (by decide), hs1_x3]
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satSlotTime m a a.slot) := by rw [hs2_regs 4#5 (by decide), hs1_x4]
  have hs2_cs : (∀ k, 19 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s2.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs2_regs 18#5 (by decide)).trans hs1_cs.2.1,
      (hs2_regs 30#5 (by decide)).trans hs1_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 5#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs2_regs _ hne).trans (hs1_cs.1 k hk1 hk2)
  have hev9_acc : (e.mkEvent i9 s1).accesses = [] := by rw [hmk]; rfl
  -- Step 10: csinv x5, x5, xzr, lo
  have hf10 : e.prog.fetchMem s2.mem s2.pc = some i10 := by
    rw [← dec10]; exact hfetch_k s2 ⟨10, by rw [words0_size]; decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i10 s2 := ⟨_, rfl⟩
  dsimp only [i10] at hs3_eq
  have hst10 := step_csinv_cc e.prog 5#5 (by decide) s2; rw [← hs3_eq] at hst10
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x5_0, hs3_regs⟩ := hst10
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (a.current_time_ms + disparity m a) := by
    rw [hs3_x5_0, hs2_c, show (!false) = true from rfl, ite_eq_left rfl, hs2_x5]
  have hs3_cs : (∀ k, 19 ≤ k → k ≤ 29 → s3.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s3.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs3_regs 18#5 (by decide)).trans hs2_cs.2.1,
      (hs3_regs 30#5 (by decide)).trans hs2_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 5#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs3_regs _ hne).trans (hs2_cs.1 k hk1 hk2)
  have hev10_acc : (e.mkEvent i10 s2).accesses = [] := by rw [hmk]; rfl
  have hseg : DSeg e.prog e.mkEvent s0 s3 [e.mkEvent i8 s0, e.mkEvent i9 s1, e.mkEvent i10 s2] :=
    .step hrun0 hf8 rfl rfl hs1_eq
      (.step hs1_run hf9 rfl rfl hs2_eq
        (.step hs2_run hf10 rfl rfl hs3_eq (.nil s3)))
  refine ⟨s3, _, hseg, by rw [hs3_run0, hs2_run], by rw [hs3_mem0, hs2_mem], hs3_pc,
    by rw [hs3_sp0, hs2_sp], by rw [hs3_regs 0#5 (by decide), hs2_x0],
    by rw [hs3_regs 1#5 (by decide), hs2_x1], by rw [hs3_regs 2#5 (by decide), hs2_x2],
    by rw [hs3_regs 3#5 (by decide), hs2_x3], by rw [hs3_regs 4#5 (by decide), hs2_x4],
    hs3_x5, hs3_cs.1, hs3_cs.2.1, hs3_cs.2.2,
    by simp [hev8_acc, hev9_acc, hev10_acc], rfl, ?_⟩
  intro ev hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
  · exact ⟨hsp0, rfl⟩
  · exact ⟨hs1_sp, rfl⟩
  · exact ⟨hs2_sp, rfl⟩

private theorem withDisp2_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (endSat : Nat) (hendSat : endSat < 2 ^ 64) (s0 : Arm64.State)
    (hstore_fit : Fits a.store STORE_FIXED) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hrun0 : s0.status = .Running) (hmem0 : s0.mem = e.state.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * 25)) (hsp0 : s0.sp = e.state.sp)
    (hx0 : s0.readReg64 (.gpr 0#5) = addr a.store)
    (hx3 : s0.readReg64 (.gpr 3#5) = addr a.current_time_ms)
    (hx4 : s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 endSat)
    (hcs : (∀ k, 19 ≤ k → k ≤ 29 → s0.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s0.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s0.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ sOut evs,
      DSeg e.prog e.mkEvent s0 sOut evs ∧
      sOut.status = .Running ∧ sOut.mem = e.state.mem ∧
      sOut.pc = e.base + BitVec.ofNat 64 (4 * 28) ∧ sOut.sp = e.state.sp ∧
      sOut.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
      sOut.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satWithDisp endSat (disparity m a)) ∧
      (∀ k, 19 ≤ k → k ≤ 29 → sOut.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      sOut.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      sOut.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) ∧
      evs.flatMap Event.accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ∧
      evs.length = 3 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  rcases hfix with ⟨hprog, htb, hmk, heoff⟩
  have hload := hadm.loaded
  have hdisp_fit := fits_disp hstore_fit
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) := by
    simpa [STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY] using
      addr_add_nat a.store 640 (by
        unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit; omega)
  have hcanR_disp : e.state.mem.canRead (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) 8 = true :=
    canRead_store_field hadm hdisp_fit (by
      unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED CONFIG_SIZE; omega)
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin words0.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode words0[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]; exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) k
  -- Step 25: ldr x16, [x0, #0x280]
  have hf25 : e.prog.fetchMem s0.mem s0.pc = some i25 := by
    rw [← dec25]; exact hfetch_k s0 ⟨25, by rw [words0_size]; decide⟩ hmem0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i25 s0 := ⟨_, rfl⟩
  have hst25 := step_ldr e.prog i25 s0 16#5 0#5 0x280#64 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY))
    rfl (by decide) (by rw [hx0, hadd_disp]) (by rw [hmem0]; exact hcanR_disp)
  rw [← hs1_eq] at hst25
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x16_0, hs1_regs⟩ := hst25
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 26) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs1_regs 3#5 (by decide), hx3]
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 endSat := by rw [hs1_regs 4#5 (by decide), hx4]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (disparity m a) := by
    rw [hs1_x16_0, hmem0]; exact read64_eq_ofNat_u64At e.state.mem m hadm.memory _
  have hs1_cs : (∀ k, 19 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s1.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs1_regs 18#5 (by decide)).trans hcs.2.1,
      (hs1_regs 30#5 (by decide)).trans hcs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 16#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs1_regs _ hne).trans (hcs.1 k hk1 hk2)
  have hev25_acc : (e.mkEvent i25 s0).accesses = [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    rw [hmk]; simp [mkEv, i25, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hx0, hadd_disp]
  -- Step 26: adds x4, x4, x16
  have hf26 : e.prog.fetchMem s1.mem s1.pc = some i26 := by
    rw [← dec26]; exact hfetch_k s1 ⟨26, by rw [words0_size]; decide⟩ hs1_mem hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i26 s1 := ⟨_, rfl⟩
  dsimp only [i26] at hs2_eq
  have hst26 := step_adds e.prog 4#5 4#5 16#5 (by decide) s1; rw [← hs2_eq] at hst26
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x4_0, hs2_c0, hs2_regs⟩ := hst26
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 27) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hend_nat : (BitVec.ofNat 64 endSat).toNat = endSat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hendSat]
  have hdisp_nat : (BitVec.ofNat 64 (disparity m a)).toNat = disparity m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (disparity_lt m a)]
  have hs2_c : s2.pstate.c = decide (2 ^ 64 ≤ endSat + disparity m a) := by
    rw [hs2_c0, hs1_x4, hs1_x16, hend_nat, hdisp_nat]
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 endSat + BitVec.ofNat 64 (disparity m a) := by
    rw [hs2_x4_0, hs1_x4, hs1_x16]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs2_regs 3#5 (by decide), hs1_x3]
  have hs2_cs : (∀ k, 19 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s2.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs2_regs 18#5 (by decide)).trans hs1_cs.2.1,
      (hs2_regs 30#5 (by decide)).trans hs1_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 4#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs2_regs _ hne).trans (hs1_cs.1 k hk1 hk2)
  have hev26_acc : (e.mkEvent i26 s1).accesses = [] := by rw [hmk]; rfl
  -- Step 27: csinv x4, x4, xzr, lo
  have hf27 : e.prog.fetchMem s2.mem s2.pc = some i27 := by
    rw [← dec27]; exact hfetch_k s2 ⟨27, by rw [words0_size]; decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i27 s2 := ⟨_, rfl⟩
  dsimp only [i27] at hs3_eq
  have hst27 := step_csinv_cc e.prog 4#5 (by decide) s2; rw [← hs3_eq] at hst27
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x4_0, hs3_regs⟩ := hst27
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 28) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (satWithDisp endSat (disparity m a)) := by
    rw [hs3_x4_0]
    by_cases hov : 2 ^ 64 ≤ endSat + disparity m a
    · have hc_t : s2.pstate.c = true := by rw [hs2_c]; exact decide_eq_true hov
      have hsat : satWithDisp endSat (disparity m a) = 2 ^ 64 - 1 := by unfold satWithDisp; omega
      rw [hc_t, show (!true) = false from rfl, ite_eq_right (by decide), hsat]
    · have hlt : endSat + disparity m a < 2 ^ 64 := by omega
      have hc_f : s2.pstate.c = false := by rw [hs2_c]; exact decide_eq_false hov
      have hsat : satWithDisp endSat (disparity m a) = endSat + disparity m a := by unfold satWithDisp; omega
      rw [hc_f, show (!false) = true from rfl, ite_eq_left rfl, hs2_x4, hsat, ← BitVec.ofNat_add]
  have hs3_cs : (∀ k, 19 ≤ k → k ≤ 29 → s3.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s3.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs3_regs 18#5 (by decide)).trans hs2_cs.2.1,
      (hs3_regs 30#5 (by decide)).trans hs2_cs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 4#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs3_regs _ hne).trans (hs2_cs.1 k hk1 hk2)
  have hev27_acc : (e.mkEvent i27 s2).accesses = [] := by rw [hmk]; rfl
  have hseg : DSeg e.prog e.mkEvent s0 s3 [e.mkEvent i25 s0, e.mkEvent i26 s1, e.mkEvent i27 s2] :=
    .step hrun0 hf25 rfl rfl hs1_eq
      (.step hs1_run hf26 rfl rfl hs2_eq
        (.step hs2_run hf27 rfl rfl hs3_eq (.nil s3)))
  refine ⟨s3, _, hseg, by rw [hs3_run0, hs2_run], by rw [hs3_mem0, hs2_mem], hs3_pc,
    by rw [hs3_sp0, hs2_sp], by rw [hs3_regs 3#5 (by decide), hs2_x3], hs3_x4,
    hs3_cs.1, hs3_cs.2.1, hs3_cs.2.2,
    by simp [hev25_acc, hev26_acc, hev27_acc], rfl, ?_⟩
  intro ev hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
  · exact ⟨hsp0, rfl⟩
  · exact ⟨hs1_sp, rfl⟩
  · exact ⟨hs2_sp, rfl⟩

private theorem ret_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (retVal : BitVec 16) (wMov wRet : Nat)
    (hw : (retVal = 1#16 ∧ wMov = 30 ∧ wRet = 31) ∨ (retVal = 0#16 ∧ wMov = 32 ∧ wRet = 33))
    (s0 : Arm64.State) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hrun0 : s0.status = .Running) (hmem0 : s0.mem = e.state.mem)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * wMov)) (hsp0 : s0.sp = e.state.sp)
    (hcs : (∀ k, 19 ≤ k → k ≤ 29 → s0.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s0.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s0.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s0 f evs ∧
      f.mem = e.state.mem ∧
      (f.readReg64 (.gpr 0#5)).toNat = retVal.toNat ∧
      Returned e f ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) := by
  rcases hfix with ⟨hprog, htb, hmk, heoff⟩
  have hload := hadm.loaded
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin words0.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode words0[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]; exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) k
  let insM : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) retVal 0
  let insR : Arm64.Instr := .ret (.gpr 30#5)
  have hw_lt : wMov < words0.size ∧ wRet < words0.size := by
    rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rw [words0_size] <;> decide
  have hdecM : Arm64.decode (words0[wMov]'hw_lt.1) = some insM := by
    rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact dec30; exact dec32
  have hdecR : Arm64.decode (words0[wRet]'hw_lt.2) = some insR := by
    rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact dec31; exact dec33
  have hfM : e.prog.fetchMem s0.mem s0.pc = some insM := by
    rw [← hdecM]; exact hfetch_k s0 ⟨wMov, by rcases hw with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rw [words0_size] <;> decide⟩ hmem0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst insM s0 := ⟨_, rfl⟩
  have hstM := step_movz_x0 e.prog retVal s0; rw [← hs1_eq] at hstM
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x0, hs1_regs⟩ := hstM
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem0]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * wRet) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]
    rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact congrArg (e.base + ·) (by decide)
  have hs1_cs : (∀ k, 19 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s1.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    refine ⟨fun k hk1 hk2 => ?_, (hs1_regs 18#5 (by decide)).trans hcs.2.1,
      (hs1_regs 30#5 (by decide)).trans hcs.2.2⟩
    have hne : BitVec.ofNat 5 k ≠ 0#5 := fun heq => by
      have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact (hs1_regs _ hne).trans (hcs.1 k hk1 hk2)
  have hfR : e.prog.fetchMem s1.mem s1.pc = some insR := by
    rw [← hdecR]; exact hfetch_k s1 ⟨wRet, by rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rw [words0_size] <;> decide⟩ hs1_mem hs1_pc
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst insR s1 := ⟨_, rfl⟩
  have hstR := step_ret e.prog s1; rw [← hf_eq] at hstR
  obtain ⟨hf_pc, hf_mem, hf_run0, hf_sp, hf_regs⟩ := hstR
  have hf_run : (e.prog.evalInst insR s1).status = .Running := by
    rw [← hf_eq, hf_run0, hs1_run]
  have hdw : DWalk e.prog e.mkEvent 0 s0 f [e.mkEvent insM s0, e.mkEvent insR s1] := by
    apply dwalk_flat_step_eq hrun0 hfM rfl rfl hs1_eq
    have hbase : DWalk e.prog e.mkEvent 0 s1 (e.prog.evalInst insR s1) [e.mkEvent insR s1] :=
      .last hs1_run hfR rfl hf_run
    rwa [← hf_eq] at hbase
  refine ⟨f, [e.mkEvent insM s0, e.mkEvent insR s1], hdw, by rw [hf_mem, hs1_mem], ?_, ?_, ?_, rfl, ?_⟩
  · rw [hf_regs 0#5, hs1_x0]
    rcases hw with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
  · refine ⟨by rw [hf_pc, hs1_cs.2.2]; rfl, by rw [hf_sp, hs1_sp], ?_, ?_⟩
    · intro k hk1 hk2
      have hk' : f.readReg64 (argReg k) = s1.readReg64 (argReg k) := hf_regs _
      exact hk'.trans (hs1_cs.1 k hk1 hk2)
    · exact (hf_regs 18#5).trans hs1_cs.2.1
  · have h1 : (e.mkEvent insM s0).accesses = [] := by rw [hmk]; rfl
    have h2 : (e.mkEvent insR s1).accesses = [] := by rw [hmk]; rfl
    simp [h1, h2]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rw [hmk] <;> dsimp only [mkEv]
    · exact ⟨hsp0, rfl⟩
    · exact ⟨hs1_sp, rfl⟩

/-! ## Main Evaluation & Contract Proofs -/

private theorem dseg_append {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {x y z : Arm64.State} {l1 l2 : List Event}
    (a1 : DSeg prog mkEv x y l1) (a2 : DSeg prog mkEv y z l2) :
    DSeg prog mkEv x z (l1 ++ l2) := by
  induction a1 with
  | nil _ => exact a2
  | step r f' nr nc hs _ ih => exact .step r f' nr nc hs (ih a2)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        acc.write = false ∧ (∃ p ∈ acc.addresses, True → spec.readable m a p) ∧
        (∀ p ∈ acc.addresses, spec.readable m a p)) ∧
      f.mem = e.state.mem ∧
      (f.readReg64 (.gpr 0#5)).toNat = expectedFlag m a ∧
      Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.target = none) ∧
      evs.length ≤ stepBound m a ∧
      evs.flatMap Event.accesses =
        ([⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
         (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
          else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
         [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
         (if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
             2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then []
          else [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
               (if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a then []
                else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
               [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩])) ∧
      evs.length =
        ((if 2 ^ 64 ≤ a.slot * slotDurationMs m a then 5
          else if 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a then 8
          else 7) + 5 +
         (if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a then 2
          else if 2 ^ 64 ≤ a.slot + a.slot_range then 4
          else if 2 ^ 64 ≤ a.slot + a.slot_range + 1 then 6
          else 6 +
            (if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a then 5
             else if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a then 8
             else 7) + 5)) := by
  have hent0 := id hent
  have hfix0 := id hfix
  obtain ⟨_, hstore_fit, hslot_lt, hrange_lt, hcur_lt, hdur_pos, hclk_lt⟩ := hent
  obtain ⟨hprog, htb, hmk, heoff⟩ := hfix
  have hload := hadm.loaded
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by simpa [heoff] using hadm.pc
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argsList, IsWithinSlotRange.argsList, argReg] using hadm.argRegs 0 (by simp [argsList, IsWithinSlotRange.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.slot := by
    simpa [argsList, IsWithinSlotRange.argsList, argReg] using hadm.argRegs 1 (by simp [argsList, IsWithinSlotRange.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.slot_range := by
    simpa [argsList, IsWithinSlotRange.argsList, argReg] using hadm.argRegs 2 (by simp [argsList, IsWithinSlotRange.argsList])
  have hx3 : e.state.readReg64 (.gpr 3#5) = addr a.current_time_ms := by
    simpa [argsList, IsWithinSlotRange.argsList, argReg] using hadm.argRegs 3 (by simp [argsList, IsWithinSlotRange.argsList])
  have hfetch_k : ∀ (st : Arm64.State) (k : Fin words0.size),
      st.mem = e.state.mem → st.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem st.mem st.pc = Arm64.decode words0[k.val] := by
    intro st k hm hpc; rw [hprog, hpc, hm]; exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) k
  have hdur_fit := fits_dur hstore_fit
  have hgen_fit := fits_gen hstore_fit
  have hdisp_fit := fits_disp hstore_fit
  have hacc_read : ∀ acc : DataAccess, acc ∈
      (([⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] : List DataAccess) ++
       (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
        else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
       [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
       (if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
           2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then []
        else [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
             (if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a then []
              else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
             [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩])) →
      acc.write = false ∧ (∃ p ∈ acc.addresses, True → spec.readable m a p) ∧
        ∀ p ∈ acc.addresses, spec.readable m a p := by
    intro acc hacc
    have hmem_dur : acc = ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩ →
        acc.write = false ∧ (∃ p ∈ acc.addresses, True → spec.readable m a p) ∧
          ∀ p ∈ acc.addresses, spec.readable m a p := by
      rintro rfl
      have hall : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_SLOT_DURATION_MS), bytes := 8 } : DataAccess).addresses,
          spec.readable m a p := by
        intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hnat := addr_add_nat (a.store + STORE_SLOT_DURATION_MS) j (by
          unfold Fits at hdur_fit; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at *; omega)
        change Within a.store STORE_FIXED (addr (a.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j)
        unfold Within; rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          unfold Fits at hdur_fit; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at *; omega)]
        unfold Fits at hstore_fit; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE at *; omega
      have h0 : addr (a.store + STORE_SLOT_DURATION_MS) ∈
          ({ write := false, address := addr (a.store + STORE_SLOT_DURATION_MS), bytes := 8 } : DataAccess).addresses := by
        simp [DataAccess.addresses, List.range_succ_eq_map]
      exact ⟨rfl, ⟨_, h0, fun _ => hall _ h0⟩, hall⟩
    have hmem_gen : acc = ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩ →
        acc.write = false ∧ (∃ p ∈ acc.addresses, True → spec.readable m a p) ∧
          ∀ p ∈ acc.addresses, spec.readable m a p := by
      rintro rfl
      have hall : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_GENESIS_TIME_MS), bytes := 8 } : DataAccess).addresses,
          spec.readable m a p := by
        intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hnat := addr_add_nat (a.store + STORE_GENESIS_TIME_MS) j (by
          unfold Fits at hgen_fit; unfold STORE_GENESIS_TIME_MS at *; omega)
        change Within a.store STORE_FIXED (addr (a.store + STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j)
        unfold Within; rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          unfold Fits at hgen_fit; unfold STORE_GENESIS_TIME_MS at *; omega)]
        unfold Fits at hstore_fit; unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE at *; omega
      have h0 : addr (a.store + STORE_GENESIS_TIME_MS) ∈
          ({ write := false, address := addr (a.store + STORE_GENESIS_TIME_MS), bytes := 8 } : DataAccess).addresses := by
        simp [DataAccess.addresses, List.range_succ_eq_map]
      exact ⟨rfl, ⟨_, h0, fun _ => hall _ h0⟩, hall⟩
    have hmem_disp : acc = ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩ →
        acc.write = false ∧ (∃ p ∈ acc.addresses, True → spec.readable m a p) ∧
          ∀ p ∈ acc.addresses, spec.readable m a p := by
      rintro rfl
      have hall : ∀ p ∈ ({ write := false, address := addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), bytes := 8 } : DataAccess).addresses,
          spec.readable m a p := by
        intro p hp
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hnat := addr_add_nat (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) j (by
          unfold Fits at hdisp_fit; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega)
        change Within a.store STORE_FIXED (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j)
        unfold Within; rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          unfold Fits at hdisp_fit; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at *; omega)]
        unfold Fits at hstore_fit; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED CONFIG_SIZE at *; omega
      have h0 : addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) ∈
          ({ write := false, address := addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), bytes := 8 } : DataAccess).addresses := by
        simp [DataAccess.addresses, List.range_succ_eq_map]
      exact ⟨rfl, ⟨_, h0, fun _ => hall _ h0⟩, hall⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with ((h | h) | h) | h
    · exact hmem_dur h
    · split at h
      · cases h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact hmem_gen h
    · exact hmem_disp h
    · split at h
      · cases h
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (h | h) | h
        · exact hmem_dur h
        · split at h
          · cases h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact hmem_gen h
        · exact hmem_disp h
  -- SlotTime 1
  obtain ⟨s1, evs1, hseg1, hs1_run, hs1_mem, hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_x2, hs1_x3, hs1_x4,
    hs1_cs1, hs1_cs2, hs1_cs3, hevs1_acc, hevs1_len, hevs1_ev⟩ :=
    slotTime_exec e m a 0 (Or.inl rfl) 1#5 rfl a.slot hslot_lt e.state hstore_fit hfix0 hadm
      hadm.running rfl hpc0 rfl hx0 hx1 hx1 hx2 hx3 ⟨fun _ _ _ => rfl, rfl, rfl⟩
  -- WithDisp 1
  obtain ⟨s2, evs2, hseg2, hs2_run, hs2_mem, hs2_pc, hs2_sp, hs2_x0, hs2_x1, hs2_x2, hs2_x3, hs2_x4, hs2_x5,
    hs2_cs1, hs2_cs2, hs2_cs3, hevs2_acc, hevs2_len, hevs2_ev⟩ :=
    withDisp1_exec e m a s1 hent0 hfix0 hadm hs1_run hs1_mem hs1_pc hs1_sp hs1_x0 hs1_x1 hs1_x2 hs1_x3 hs1_x4
      ⟨hs1_cs1, hs1_cs2, hs1_cs3⟩
  -- Step 11: cmp x5, x4
  have hf11 : e.prog.fetchMem s2.mem s2.pc = some i11 := by
    rw [← dec11]; exact hfetch_k s2 ⟨11, by rw [words0_size]; decide⟩ hs2_mem hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i11 s2 := ⟨_, rfl⟩
  dsimp only [i11] at hs3_eq
  have hst11 := step_cmp e.prog 5#5 4#5 s2; rw [← hs3_eq] at hst11
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_c0, hs3_regs⟩ := hst11
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs, hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs3_regs, hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs3_regs, hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs3_regs, hs2_x3]
  have hs3_cs : (∀ k, 19 ≤ k → k ≤ 29 → s3.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s3.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
    ⟨fun k hk1 hk2 => (hs3_regs _).trans (hs2_cs1 k hk1 hk2),
     (hs3_regs 18#5).trans hs2_cs2, (hs3_regs 30#5).trans hs2_cs3⟩
  have hs3_c : s3.pstate.c =
      decide (satSlotTime m a a.slot ≤ a.current_time_ms + disparity m a) := by
    rw [hs3_c0, hs2_x5, hs2_x4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (satSlotTime_lt m a a.slot),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hev11_acc : (e.mkEvent i11 s2).accesses = [] := by rw [hmk]; rfl
  -- Step 12: b.lo +0x50
  have hf12 : e.prog.fetchMem s3.mem s3.pc = some i12 := by
    rw [← dec12]; exact hfetch_k s3 ⟨12, by rw [words0_size]; decide⟩ hs3_mem hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i12 s3 := ⟨_, rfl⟩
  dsimp only [i12] at hs4_eq
  have hst12 := step_bCond_cc e.prog 0x50#64 s3; rw [← hs4_eq] at hst12
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst12
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs, hs3_x0]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs4_regs, hs3_x1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs4_regs, hs3_x2]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs4_regs, hs3_x3]
  have hs4_cs : (∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s4.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
    ⟨fun k hk1 hk2 => (hs4_regs _).trans (hs3_cs.1 k hk1 hk2),
     (hs4_regs 18#5).trans hs3_cs.2.1, (hs4_regs 30#5).trans hs3_cs.2.2⟩
  have hev12_acc : (e.mkEvent i12 s3).accesses = [] := by rw [hmk]; rfl
  have hseg_start : DSeg e.prog e.mkEvent e.state s4 (evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3]) := by
    have hs34 : DSeg e.prog e.mkEvent s2 s4 [e.mkEvent i11 s2, e.mkEvent i12 s3] :=
      .step hs2_run hf11 rfl rfl hs3_eq (.step hs3_run hf12 rfl rfl hs4_eq (.nil s4))
    exact dseg_append (dseg_append hseg1 hseg2) hs34
  have hstart_ev : ∀ ev ∈ (evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3]), ev.low = e.state.sp ∧ ev.target = none := by
    intro ev hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (h | h) | (rfl | rfl)
    · exact hevs1_ev ev h
    · exact hevs2_ev ev h
    · rw [hmk]; exact ⟨hs2_sp, rfl⟩
    · rw [hmk]; exact ⟨hs3_sp, rfl⟩
  by_cases hfut : a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a
  · have hc_f : s3.pstate.c = false := by
      rw [hs3_c]; unfold satSlotTime; rw [decide_eq_false_iff_not]; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 32) := by
      rw [hs4_pc0, hc_f, show (!false) = true from rfl, ite_eq_left rfl, hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    obtain ⟨f, evs_ret, hdw_ret, hf_mem, hf_x0, hret, hret_acc, hret_len, hret_ev⟩ :=
      ret_exec e m a 0#16 32 33 (Or.inr ⟨rfl, rfl, rfl⟩) s4 hfix0 hadm hs4_run hs4_mem hs4_pc hs4_sp hs4_cs
    have hnat_f : isWithinSlotRangeNat m a = false := by
      unfold isWithinSlotRangeNat; rw [decide_eq_false_iff_not]; omega
    have hexp_eq : expectedFlag m a = 0 := by
      rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_f]; rfl
    have hacc_all : (evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3] ++ evs_ret).flatMap Event.accesses =
        ([⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
         (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
          else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
         [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
         (if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
             2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then []
          else [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
               (if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a then []
                else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
               [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩])) := by
      simp [List.flatMap_append, hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hret_acc, hfut]
      by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;> simp [h1]
    refine ⟨f, _, hseg_start.toDWalk hdw_ret, fun ev hev acc hacc => ?_, hf_mem, by rw [hf_x0, hexp_eq]; rfl, hret, ?_, ?_, hacc_all, ?_⟩
    · have hmem' := List.mem_flatMap.mpr ⟨ev, hev, hacc⟩
      rw [hacc_all] at hmem'
      exact hacc_read acc hmem'
    · intro ev hev
      rw [List.mem_append] at hev
      rcases hev with h | h
      · exact hstart_ev ev h
      · exact hret_ev ev h
    · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len]
      have hevs1_le : evs1.length ≤ 8 := by rw [hevs1_len]; by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;> by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a <;> simp [h1, h2]
      unfold stepBound; omega
    · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len, hfut, ↓reduceIte]
      try omega
  · have hc_t : s3.pstate.c = true := by
      rw [hs3_c]; unfold satSlotTime; rw [decide_eq_true_iff]; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      rw [hs4_pc0, hc_t, show (!true) = false from rfl, ite_eq_right (by decide), hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 13: adds x6, x1, x2
    have hf13 : e.prog.fetchMem s4.mem s4.pc = some i13 := by
      rw [← dec13]; exact hfetch_k s4 ⟨13, by rw [words0_size]; decide⟩ hs4_mem hs4_pc
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i13 s4 := ⟨_, rfl⟩
    dsimp only [i13] at hs5_eq
    have hst13 := step_adds e.prog 6#5 1#5 2#5 (by decide) s4; rw [← hs5_eq] at hst13
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x6_0, hs5_c0, hs5_regs⟩ := hst13
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by rw [hs5_regs 0#5 (by decide), hs4_x0]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs5_regs 1#5 (by decide), hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_x3 : s5.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs5_regs 3#5 (by decide), hs4_x3]
    have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ a.slot + a.slot_range) := by
      rw [hs5_c0, hs4_x1, hs4_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrange_lt]
    have hs5_x6 : s5.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (a.slot + a.slot_range) := by
      rw [hs5_x6_0, hs4_x1, hs4_x2, ← BitVec.ofNat_add]
    have hs5_cs : (∀ k, 19 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s5.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      refine ⟨fun k hk1 hk2 => ?_, (hs5_regs 18#5 (by decide)).trans hs4_cs.2.1,
        (hs5_regs 30#5 (by decide)).trans hs4_cs.2.2⟩
      have hne : BitVec.ofNat 5 k ≠ 6#5 := fun heq => by
        have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      exact (hs5_regs _ hne).trans (hs4_cs.1 k hk1 hk2)
    have hev13_acc : (e.mkEvent i13 s4).accesses = [] := by rw [hmk]; rfl
    -- Step 14: b.hs +0x40
    have hf14 : e.prog.fetchMem s5.mem s5.pc = some i14 := by
      rw [← dec14]; exact hfetch_k s5 ⟨14, by rw [words0_size]; decide⟩ hs5_mem hs5_pc
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i14 s5 := ⟨_, rfl⟩
    dsimp only [i14] at hs6_eq
    have hst14 := step_bCond_cs e.prog 0x40#64 s5; rw [← hs6_eq] at hst14
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst14
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.store := by rw [hs6_regs, hs5_x0]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs6_regs, hs5_x1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs6_regs, hs5_x2]
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs6_regs, hs5_x3]
    have hs6_x6 : s6.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (a.slot + a.slot_range) := by rw [hs6_regs, hs5_x6]
    have hs6_cs : (∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        s6.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
      ⟨fun k hk1 hk2 => (hs6_regs _).trans (hs5_cs.1 k hk1 hk2),
       (hs6_regs 18#5).trans hs5_cs.2.1, (hs6_regs 30#5).trans hs5_cs.2.2⟩
    have hev14_acc : (e.mkEvent i14 s5).accesses = [] := by rw [hmk]; rfl
    have hseg_sr : DSeg e.prog e.mkEvent s4 s6 [e.mkEvent i13 s4, e.mkEvent i14 s5] :=
      .step hs4_run hf13 rfl rfl hs5_eq (.step hs5_run hf14 rfl rfl hs6_eq (.nil s6))

    have hseg_s6 := dseg_append hseg_start hseg_sr
    have hs6_ev : ∀ ev ∈ (evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3] ++ [e.mkEvent i13 s4, e.mkEvent i14 s5]),
        ev.low = e.state.sp ∧ ev.target = none := by
      intro ev hev
      rw [List.mem_append] at hev
      rcases hev with h | h
      · exact hstart_ev ev h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rw [hmk]
        · exact ⟨hs4_sp, rfl⟩
        · exact ⟨hs5_sp, rfl⟩
    by_cases hov_sr : 2 ^ 64 ≤ a.slot + a.slot_range
    · have hc_t2 : s5.pstate.c = true := by rw [hs5_c]; exact decide_eq_true hov_sr
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 30) := by
        rw [hs6_pc0, hc_t2, ite_eq_left rfl, hs5_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      obtain ⟨f, evs_ret, hdw_ret, hf_mem, hf_x0, hret, hret_acc, hret_len, hret_ev⟩ :=
        ret_exec e m a 1#16 30 31 (Or.inl ⟨rfl, rfl, rfl⟩) s6 hfix0 hadm hs6_run hs6_mem hs6_pc hs6_sp hs6_cs
      have hge_end : a.current_time_ms ≤
          (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a := by
        have h1 : 2 ^ 64 ≤ a.slot + a.slot_range + 1 := by omega
        have h2 : (a.slot + a.slot_range + 1) * 1 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a :=
          Nat.mul_le_mul_left _ hdur_pos
        omega
      have hnat_t : isWithinSlotRangeNat m a = true := by
        unfold isWithinSlotRangeNat; rw [decide_eq_true_iff]; omega
      have hexp_eq : expectedFlag m a = 1 := by
        rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_t]; rfl
      have hacc_all : (evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3] ++
          [e.mkEvent i13 s4, e.mkEvent i14 s5] ++ evs_ret).flatMap Event.accesses =
          ([⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
           (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
            else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
           [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
           (if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
               2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then []
            else [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
                 (if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a then []
                  else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
                 [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩])) := by
        simp [List.flatMap_append, hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hev13_acc, hev14_acc, hret_acc, hov_sr]
        by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;> simp [h1]
      refine ⟨f, _, hseg_s6.toDWalk hdw_ret, fun ev hev acc hacc => ?_, hf_mem, by rw [hf_x0, hexp_eq]; rfl, hret, ?_, ?_, hacc_all, ?_⟩
      · have hmem' := List.mem_flatMap.mpr ⟨ev, hev, hacc⟩
        rw [hacc_all] at hmem'
        exact hacc_read acc hmem'
      · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs6_ev ev h; exact hret_ev ev h
      · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len]
        have hevs1_le : evs1.length ≤ 8 := by rw [hevs1_len]; by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;> by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a <;> simp [h1, h2]
        unfold stepBound; omega
      · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len, hfut, hov_sr, ↓reduceIte]
        try omega
    · have hsr_lt : a.slot + a.slot_range < 2 ^ 64 := by omega
      have hc_f2 : s5.pstate.c = false := by rw [hs5_c]; exact decide_eq_false hov_sr
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
        rw [hs6_pc0, hc_f2, ite_eq_right (by decide), hs5_pc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- Step 15: adds x6, x6, #1
      have hf15 : e.prog.fetchMem s6.mem s6.pc = some i15 := by
        rw [← dec15]; exact hfetch_k s6 ⟨15, by rw [words0_size]; decide⟩ hs6_mem hs6_pc
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i15 s6 := ⟨_, rfl⟩
      have hst15 := step_adds_imm1 e.prog s6; rw [← hs7_eq] at hst15
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x6_0, hs7_c0, hs7_regs⟩ := hst15
      have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
        rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.store := by rw [hs7_regs 0#5 (by decide), hs6_x0]
      have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs7_regs 1#5 (by decide), hs6_x1]
      have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs7_regs 2#5 (by decide), hs6_x2]
      have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs7_regs 3#5 (by decide), hs6_x3]
      have hs7_c : s7.pstate.c = decide (2 ^ 64 ≤ a.slot + a.slot_range + 1) := by
        rw [hs7_c0, hs6_x6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsr_lt]
      have hs7_x6 : s7.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by
        rw [hs7_x6_0, hs6_x6, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hs7_cs : (∀ k, 19 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
          s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          s7.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        refine ⟨fun k hk1 hk2 => ?_, (hs7_regs 18#5 (by decide)).trans hs6_cs.2.1,
          (hs7_regs 30#5 (by decide)).trans hs6_cs.2.2⟩
        have hne : BitVec.ofNat 5 k ≠ 6#5 := fun heq => by
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        exact (hs7_regs _ hne).trans (hs6_cs.1 k hk1 hk2)
      have hev15_acc : (e.mkEvent i15 s6).accesses = [] := by rw [hmk]; rfl
      -- Step 16: b.hs +0x38
      have hf16 : e.prog.fetchMem s7.mem s7.pc = some i16 := by
        rw [← dec16]; exact hfetch_k s7 ⟨16, by rw [words0_size]; decide⟩ hs7_mem hs7_pc
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i16 s7 := ⟨_, rfl⟩
      dsimp only [i16] at hs8_eq
      have hst16 := step_bCond_cs e.prog 0x38#64 s7; rw [← hs8_eq] at hst16
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_regs⟩ := hst16
      have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
      have hs8_mem : s8.mem = e.state.mem := by rw [hs8_mem0, hs7_mem]
      have hs8_sp : s8.sp = e.state.sp := by rw [hs8_sp0, hs7_sp]
      have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.store := by rw [hs8_regs, hs7_x0]
      have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.slot := by rw [hs8_regs, hs7_x1]
      have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.slot_range := by rw [hs8_regs, hs7_x2]
      have hs8_x3 : s8.readReg64 (.gpr 3#5) = addr a.current_time_ms := by rw [hs8_regs, hs7_x3]
      have hs8_x6 : s8.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by rw [hs8_regs, hs7_x6]
      have hs8_cs : (∀ k, 19 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
          s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
          s8.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
        ⟨fun k hk1 hk2 => (hs8_regs _).trans (hs7_cs.1 k hk1 hk2),
         (hs8_regs 18#5).trans hs7_cs.2.1, (hs8_regs 30#5).trans hs7_cs.2.2⟩
      have hev16_acc : (e.mkEvent i16 s7).accesses = [] := by rw [hmk]; rfl
      have hseg_add1 : DSeg e.prog e.mkEvent s6 s8 [e.mkEvent i15 s6, e.mkEvent i16 s7] :=
        .step hs6_run hf15 rfl rfl hs7_eq (.step hs7_run hf16 rfl rfl hs8_eq (.nil s8))
      have hseg_s8 := dseg_append hseg_s6 hseg_add1
      have hs8_ev : ∀ ev ∈ (evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3] ++
          [e.mkEvent i13 s4, e.mkEvent i14 s5] ++ [e.mkEvent i15 s6, e.mkEvent i16 s7]),
          ev.low = e.state.sp ∧ ev.target = none := by
        intro ev hev
        rw [List.mem_append] at hev
        rcases hev with h | h
        · exact hs6_ev ev h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> rw [hmk]
          · exact ⟨hs6_sp, rfl⟩
          · exact ⟨hs7_sp, rfl⟩
      by_cases hov_after : 2 ^ 64 ≤ a.slot + a.slot_range + 1
      · have hc_t3 : s7.pstate.c = true := by rw [hs7_c]; exact decide_eq_true hov_after
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 30) := by
          rw [hs8_pc0, hc_t3, ite_eq_left rfl, hs7_pc, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        obtain ⟨f, evs_ret, hdw_ret, hf_mem, hf_x0, hret, hret_acc, hret_len, hret_ev⟩ :=
          ret_exec e m a 1#16 30 31 (Or.inl ⟨rfl, rfl, rfl⟩) s8 hfix0 hadm hs8_run hs8_mem hs8_pc hs8_sp hs8_cs
        have hge_end : a.current_time_ms ≤
            (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a := by
          have h2 : (a.slot + a.slot_range + 1) * 1 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a :=
            Nat.mul_le_mul_left _ hdur_pos
          omega
        have hnat_t : isWithinSlotRangeNat m a = true := by
          unfold isWithinSlotRangeNat; rw [decide_eq_true_iff]; omega
        have hexp_eq : expectedFlag m a = 1 := by
          rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_t]; rfl
        have hacc_all : (evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3] ++
            [e.mkEvent i13 s4, e.mkEvent i14 s5] ++ [e.mkEvent i15 s6, e.mkEvent i16 s7] ++ evs_ret).flatMap Event.accesses =
            ([⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
             (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
              else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
             [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
             (if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
                 2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then []
              else [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
                   (if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a then []
                    else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
                   [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩])) := by
          simp [List.flatMap_append, hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hev13_acc, hev14_acc, hev15_acc, hev16_acc, hret_acc, hov_after]
          by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;> simp [h1]
        refine ⟨f, _, hseg_s8.toDWalk hdw_ret, fun ev hev acc hacc => ?_, hf_mem, by rw [hf_x0, hexp_eq]; rfl, hret, ?_, ?_, hacc_all, ?_⟩
        · have hmem' := List.mem_flatMap.mpr ⟨ev, hev, hacc⟩
          rw [hacc_all] at hmem'
          exact hacc_read acc hmem'
        · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs8_ev ev h; exact hret_ev ev h
        · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len]
          have hevs1_le : evs1.length ≤ 8 := by rw [hevs1_len]; by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;> by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a <;> simp [h1, h2]
          unfold stepBound; omega
        · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hret_len, hfut, hov_sr, hov_after, ↓reduceIte]
          try omega
      · have hafter_lt : a.slot + a.slot_range + 1 < 2 ^ 64 := by omega
        have hc_f3 : s7.pstate.c = false := by rw [hs7_c]; exact decide_eq_false hov_after
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
          rw [hs8_pc0, hc_f3, ite_eq_right (by decide), hs7_pc, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        -- SlotTime 2
        obtain ⟨s9, evs3, hseg3, hs9_run, hs9_mem, hs9_pc, hs9_sp, hs9_x0, _, _, hs9_x3, hs9_x4,
          hs9_cs1, hs9_cs2, hs9_cs3, hevs3_acc, hevs3_len, hevs3_ev⟩ :=
          slotTime_exec e m a 17 (Or.inr rfl) 6#5 rfl (a.slot + a.slot_range + 1) hafter_lt s8
            hstore_fit hfix0 hadm hs8_run hs8_mem hs8_pc hs8_sp hs8_x0 hs8_x6 hs8_x1 hs8_x2 hs8_x3 hs8_cs
        -- WithDisp 2
        obtain ⟨s10, evs4, hseg4, hs10_run, hs10_mem, hs10_pc, hs10_sp, hs10_x3, hs10_x4,
          hs10_cs1, hs10_cs2, hs10_cs3, hevs4_acc, hevs4_len, hevs4_ev⟩ :=
          withDisp2_exec e m a (satSlotTime m a (a.slot + a.slot_range + 1)) (satSlotTime_lt m a _)
            s9 hstore_fit hfix0 hadm hs9_run hs9_mem hs9_pc hs9_sp hs9_x0 hs9_x3 hs9_x4 ⟨hs9_cs1, hs9_cs2, hs9_cs3⟩
        -- Step 28: cmp x4, x3
        have hf28 : e.prog.fetchMem s10.mem s10.pc = some i28 := by
          rw [← dec28]; exact hfetch_k s10 ⟨28, by rw [words0_size]; decide⟩ hs10_mem hs10_pc
        obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = e.prog.evalInst i28 s10 := ⟨_, rfl⟩
        dsimp only [i28] at hs11_eq
        have hst28 := step_cmp e.prog 4#5 3#5 s10; rw [← hs11_eq] at hst28
        obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_c0, hs11_regs⟩ := hst28
        have hs11_run : s11.status = .Running := by rw [hs11_run0, hs10_run]
        have hs11_mem : s11.mem = e.state.mem := by rw [hs11_mem0, hs10_mem]
        have hs11_sp : s11.sp = e.state.sp := by rw [hs11_sp0, hs10_sp]
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 29) := by
          rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs11_cs : (∀ k, 19 ≤ k → k ≤ 29 → s11.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
            s11.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
            s11.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
          ⟨fun k hk1 hk2 => (hs11_regs _).trans (hs10_cs1 k hk1 hk2),
           (hs11_regs 18#5).trans hs10_cs2, (hs11_regs 30#5).trans hs10_cs3⟩
        have hs11_c : s11.pstate.c =
            decide (a.current_time_ms ≤ satWithDisp (satSlotTime m a (a.slot + a.slot_range + 1)) (disparity m a)) := by
          rw [hs11_c0, hs10_x4, hs10_x3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (satWithDisp_lt _ _)]
        have hev28_acc : (e.mkEvent i28 s10).accesses = [] := by rw [hmk]; rfl
        -- Step 29: b.lo +0xc
        have hf29 : e.prog.fetchMem s11.mem s11.pc = some i29 := by
          rw [← dec29]; exact hfetch_k s11 ⟨29, by rw [words0_size]; decide⟩ hs11_mem hs11_pc
        obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = e.prog.evalInst i29 s11 := ⟨_, rfl⟩
        dsimp only [i29] at hs12_eq
        have hst29 := step_bCond_cc e.prog 12#64 s11; rw [← hs12_eq] at hst29
        obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, hs12_regs⟩ := hst29
        have hs12_run : s12.status = .Running := by rw [hs12_run0, hs11_run]
        have hs12_mem : s12.mem = e.state.mem := by rw [hs12_mem0, hs11_mem]
        have hs12_sp : s12.sp = e.state.sp := by rw [hs12_sp0, hs11_sp]
        have hs12_cs : (∀ k, 19 ≤ k → k ≤ 29 → s12.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
            s12.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
            s12.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) :=
          ⟨fun k hk1 hk2 => (hs12_regs _).trans (hs11_cs.1 k hk1 hk2),
           (hs12_regs 18#5).trans hs11_cs.2.1, (hs12_regs 30#5).trans hs11_cs.2.2⟩
        have hev29_acc : (e.mkEvent i29 s11).accesses = [] := by rw [hmk]; rfl
        have hseg_tail : DSeg e.prog e.mkEvent s10 s12 [e.mkEvent i28 s10, e.mkEvent i29 s11] :=
          .step hs10_run hf28 rfl rfl hs11_eq (.step hs11_run hf29 rfl rfl hs12_eq (.nil s12))
        have hseg_s12 := dseg_append hseg_s8 (dseg_append (dseg_append hseg3 hseg4) hseg_tail)
        have hs12_ev : ∀ ev ∈ (evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3] ++
            [e.mkEvent i13 s4, e.mkEvent i14 s5] ++ [e.mkEvent i15 s6, e.mkEvent i16 s7] ++
            (evs3 ++ evs4 ++ [e.mkEvent i28 s10, e.mkEvent i29 s11])),
            ev.low = e.state.sp ∧ ev.target = none := by
          intro ev hev
          rw [List.mem_append] at hev
          rcases hev with h | h
          · exact hs8_ev ev h
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with (h | h) | (rfl | rfl)
            · exact hevs3_ev ev h
            · exact hevs4_ev ev h
            · rw [hmk]; exact ⟨hs10_sp, rfl⟩
            · rw [hmk]; exact ⟨hs11_sp, rfl⟩
        by_cases hpast : satWithDisp (satSlotTime m a (a.slot + a.slot_range + 1)) (disparity m a) < a.current_time_ms
        · have hc_f4 : s11.pstate.c = false := by
            rw [hs11_c]; rw [decide_eq_false_iff_not]; omega
          have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 32) := by
            rw [hs12_pc0, hc_f4, show (!false) = true from rfl, ite_eq_left rfl, hs11_pc, BitVec.add_assoc]
            exact congrArg (e.base + ·) (by decide)
          obtain ⟨f, evs_ret, hdw_ret, hf_mem, hf_x0, hret, hret_acc, hret_len, hret_ev⟩ :=
            ret_exec e m a 0#16 32 33 (Or.inr ⟨rfl, rfl, rfl⟩) s12 hfix0 hadm hs12_run hs12_mem hs12_pc hs12_sp hs12_cs
          have hlt_end : (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a < a.current_time_ms := by
            unfold satWithDisp satSlotTime at hpast; omega
          have hnat_f : isWithinSlotRangeNat m a = false := by
            unfold isWithinSlotRangeNat; rw [decide_eq_false_iff_not]; omega
          have hexp_eq : expectedFlag m a = 0 := by
            rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_f]; rfl
          have hacc_all : ((evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3] ++
              [e.mkEvent i13 s4, e.mkEvent i14 s5] ++ [e.mkEvent i15 s6, e.mkEvent i16 s7] ++
              (evs3 ++ evs4 ++ [e.mkEvent i28 s10, e.mkEvent i29 s11])) ++ evs_ret).flatMap Event.accesses =
              ([⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
               (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
                else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
               [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
               (if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
                   2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then []
                else [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
                     (if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a then []
                      else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
                     [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩])) := by
            simp [List.flatMap_append, hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hev13_acc, hev14_acc,
              hev15_acc, hev16_acc, hevs3_acc, hevs4_acc, hev28_acc, hev29_acc, hret_acc, hfut, hov_sr, hov_after]
            by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;>
              by_cases h2 : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a <;>
              simp [h1, h2]
          refine ⟨f, _, hseg_s12.toDWalk hdw_ret, fun ev hev acc hacc => ?_, hf_mem, by rw [hf_x0, hexp_eq]; rfl, hret, ?_, ?_, hacc_all, ?_⟩
          · have hmem' := List.mem_flatMap.mpr ⟨ev, hev, hacc⟩
            rw [hacc_all] at hmem'
            exact hacc_read acc hmem'
          · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs12_ev ev h; exact hret_ev ev h
          · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hevs3_len, hevs4_len, hret_len]
            have hevs1_le : evs1.length ≤ 8 := by rw [hevs1_len]; by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;> by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a <;> simp [h1, h2]
            have hevs3_le : evs3.length ≤ 8 := by rw [hevs3_len]; by_cases h1 : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a <;> by_cases h2 : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a <;> simp [h1, h2]
            unfold stepBound; omega
          · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hevs3_len, hevs4_len, hret_len, hfut, hov_sr, hov_after, ↓reduceIte]
            try omega
        · have hc_t4 : s11.pstate.c = true := by
            rw [hs11_c]; rw [decide_eq_true_iff]; omega
          have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 30) := by
            rw [hs12_pc0, hc_t4, show (!true) = false from rfl, ite_eq_right (by decide), hs11_pc, BitVec.add_assoc]
            exact congrArg (e.base + ·) (by decide)
          obtain ⟨f, evs_ret, hdw_ret, hf_mem, hf_x0, hret, hret_acc, hret_len, hret_ev⟩ :=
            ret_exec e m a 1#16 30 31 (Or.inl ⟨rfl, rfl, rfl⟩) s12 hfix0 hadm hs12_run hs12_mem hs12_pc hs12_sp hs12_cs
          have hge_end : a.current_time_ms ≤
              (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a := by
            unfold satWithDisp satSlotTime at hpast; omega
          have hnat_t : isWithinSlotRangeNat m a = true := by
            unfold isWithinSlotRangeNat; rw [decide_eq_true_iff]; omega
          have hexp_eq : expectedFlag m a = 1 := by
            rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_t]; rfl
          have hacc_all : ((evs1 ++ evs2 ++ [e.mkEvent i11 s2, e.mkEvent i12 s3] ++
              [e.mkEvent i13 s4, e.mkEvent i14 s5] ++ [e.mkEvent i15 s6, e.mkEvent i16 s7] ++
              (evs3 ++ evs4 ++ [e.mkEvent i28 s10, e.mkEvent i29 s11])) ++ evs_ret).flatMap Event.accesses =
              ([⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
               (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
                else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
               [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] ++
               (if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a ∨
                   2 ^ 64 ≤ a.slot + a.slot_range ∨ 2 ^ 64 ≤ a.slot + a.slot_range + 1 then []
                else [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] ++
                     (if 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a then []
                      else [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩]) ++
                     [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩])) := by
            simp [List.flatMap_append, hevs1_acc, hevs2_acc, hev11_acc, hev12_acc, hev13_acc, hev14_acc,
              hev15_acc, hev16_acc, hevs3_acc, hevs4_acc, hev28_acc, hev29_acc, hret_acc, hfut, hov_sr, hov_after]
            by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;>
              by_cases h2 : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a <;>
              simp [h1, h2]
          refine ⟨f, _, hseg_s12.toDWalk hdw_ret, fun ev hev acc hacc => ?_, hf_mem, by rw [hf_x0, hexp_eq]; rfl, hret, ?_, ?_, hacc_all, ?_⟩
          · have hmem' := List.mem_flatMap.mpr ⟨ev, hev, hacc⟩
            rw [hacc_all] at hmem'
            exact hacc_read acc hmem'
          · intro ev hev; rw [List.mem_append] at hev; rcases hev with h | h; exact hs12_ev ev h; exact hret_ev ev h
          · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hevs3_len, hevs4_len, hret_len]
            have hevs1_le : evs1.length ≤ 8 := by rw [hevs1_len]; by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;> by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a <;> simp [h1, h2]
            have hevs3_le : evs3.length ≤ 8 := by rw [hevs3_len]; by_cases h1 : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a <;> by_cases h2 : 2 ^ 64 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a <;> simp [h1, h2]
            unfold stepBound; omega
          · simp only [List.length_append, List.length_cons, List.length_nil, hevs1_len, hevs2_len, hevs3_len, hevs4_len, hret_len, hfut, hov_sr, hov_after, ↓reduceIte]
            try omega

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  change Env at e
  obtain ⟨f, evs, hdw, hacc, hfmem, hx0, hret, hsp, hsteps, _, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hdw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hdw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw hdw'
  rw [hproj]
  refine ⟨?_, hret⟩
  refine
    { result := ⟨fun p => by change f.mem.read8 p = m p; rw [hfmem]; exact hadm.memory p, hx0⟩
      writes := fun p hp => by
        dsimp only [project, dataBytes] at hp
        rw [List.mem_filter] at hp
        obtain ⟨acc, hacc', _⟩ := List.mem_flatMap.mp hp.1
        rw [List.mem_filter] at hacc'
        obtain ⟨ev, hev, hmem⟩ := List.mem_flatMap.mp hacc'.1
        have hwf := (hacc ev hev acc hmem).1
        have hwt := hacc'.2
        simp [hwf] at hwt
      reads := fun p hp => by
        change p ∈ dataBytes e false evs at hp
        dsimp only [dataBytes] at hp
        rw [List.mem_filter] at hp
        obtain ⟨acc, hacc', hp'⟩ := List.mem_flatMap.mp hp.1
        rw [List.mem_filter] at hacc'
        obtain ⟨ev, hev, hmem⟩ := List.mem_flatMap.mp hacc'.1
        exact Or.inl ((hacc ev hev acc hmem).2.2 p hp')
      unchanged := fun p _ _ _ => by change f.mem.read8 p = m p; rw [hfmem]; exact hadm.memory p
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        dsimp only [project] at hc
        rw [calls_eq_nil_of_all e evs (fun ev hev => (hsp ev hev).2)] at hc
        cases hc
      stack := by
        change stackUse e evs ≤ spec.stackBound .arm64 m a
        rw [stackUse_eq_zero_of_sp e evs (fun ev hev => (hsp ev hev).1)]
        exact Nat.zero_le _
      steps := hsteps
      effects := rfl }

private theorem u64At_eq_of_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 → readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hp : spec.readable m₁ a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        unfold Within addr
        unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hfit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hoff; omega)]
        unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hoff ⊢; omega
      have hb : m₁ (addr (a.store + off + k)) = m₂ (addr (a.store + off + k)) := hagree _ hp
      have htail := ih (k + 1) (by omega)
      rw [show a.store + off + (k + 1) = a.store + off + k + 1 by omega] at htail
      rw [hb, htail]
  exact hstep 8 0 (by omega)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  change Env at e₁ e₂
  rcases hpub with ⟨hbase_eq, htb_eq, heoff_eq, hsb_eq, _, hsp_eq, _⟩
  have hfilt_eq :
      (fun p : BitVec 64 => !(decide (stack e₁ p)) && !(decide (image e₁ p))) =
      (fun p : BitVec 64 => !(decide (stack e₂ p)) && !(decide (image e₂ p))) := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, hsp_eq, hsb_eq])
    have himg : decide (image e₁ p) = decide (image e₂ p) :=
      decide_eq_decide.mpr (by simp [image, hbase_eq, htb_eq])
    rw [hstk, himg]
  obtain ⟨evs₁, hdw₁, hr₁⟩ := hex1
  obtain ⟨evs₂, hdw₂, hr₂⟩ := hex2
  obtain ⟨f1', evs1', hdw1', _, _, _, _, hsp1, _, hacc1, hlen1⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', evs2', hdw2', _, _, _, _, hsp2, _, hacc2, hlen2⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw2'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p :=
    fun p hp => hnonsec p hp (by simp [spec, IsWithinSlotRange.spec])
  have hdur_eq : slotDurationMs m₁ a = slotDurationMs m₂ a :=
    u64At_eq_of_readable_eq hagree
      (by unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega) hent1.2.1
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_eq_of_readable_eq hagree
      (by unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hent1.2.1
  have hdisp_eq : disparity m₁ a = disparity m₂ a :=
    u64At_eq_of_readable_eq hagree
      (by unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED CONFIG_SIZE; omega) hent1.2.1
  rw [hr₁, hr₂]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [dataBytes]
    rw [hacc1, hacc2, hdur_eq, hgen_eq, hdisp_eq, hfilt_eq]
  · dsimp only [dataBytes]
    rw [hacc1, hacc2, hdur_eq, hgen_eq, hdisp_eq, hfilt_eq]
  · have hc1 : calls e₁ evs₁ = [] := calls_eq_nil_of_all e₁ evs₁ (fun ev hev => (hsp1 ev hev).2)
    have hc2 : calls e₂ evs₂ = [] := calls_eq_nil_of_all e₂ evs₂ (fun ev hev => (hsp2 ev hev).2)
    rw [hc1, hc2]
  · rw [hlen1, hlen2, hdur_eq, hgen_eq, hdisp_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 10, 2, 200000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if p = addr (a.store + STORE_SLOT_DURATION_MS) then
          some (some Perm.ro, 1#8)
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED then
          some (some Perm.ro, 0#8)
        else
          none }
  let regs0 := (((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.store)).write 1#5
    (addr a.slot)).write 2#5 (addr a.slot_range)).write 3#5 (addr a.current_time_ms)
  let regs1 := regs0.write 30#5 0x4000#64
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
  have hlen : prog.code.length = 4 * words0.size := by
    change (Arm64.Program.ofWords base words0.toList).code.length = 4 * words0.size
    rw [ofWords_code_length]
    simp [words0_size]
  have hcm := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hsz : words0.size = 34 := words0_size
    have hi136 : i < 136 := by omega
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb0 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi136 _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hnot_code_store : ∀ p : BitVec 64, 0x20000 ≤ p.toNat → p.toNat < 0x20000 + STORE_FIXED →
      ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
    intro p hp1 hp2 ⟨_, hlt⟩
    rw [hlen, words0_size] at hlt
    have hb0 : base.toNat = 0x1000 := rfl
    omega
  have hdur_nz : 0 < slotDurationMs (fun p => mem.read8 p) a := by
    have hcell : mem.cells (addr (a.store + STORE_SLOT_DURATION_MS)) = some (some Perm.ro, 1#8) := by
      have h1 : 0x20000 ≤ (addr (a.store + STORE_SLOT_DURATION_MS)).toNat := by
        rw [BitVec.toNat_ofNat]; simp only [a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS]; omega
      have h2 : (addr (a.store + STORE_SLOT_DURATION_MS)).toNat < 0x20000 + STORE_FIXED := by
        rw [BitVec.toNat_ofNat]; simp only [a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS, STORE_FIXED, CONFIG_SIZE]; omega
      have hnc := hnot_code_store _ h1 h2
      dsimp only [mem]; rw [ite_eq_right hnc, ite_eq_left rfl]
    have h0 : mem.read8 (addr (a.store + STORE_SLOT_DURATION_MS)) = 1#8 := by
      simp [Arm64.Memory.read8, hcell]
    have hbyte0 : (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      change (mem.read8 (addr (a.store + STORE_SLOT_DURATION_MS))).toNat = 1
      rw [h0]; rfl
    change 0 < readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS) 8
    have hle : (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS)).toNat +
        256 * readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS + 1) 7 =
        readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS) 8 := rfl
    rw [← hle, hbyte0]
    omega
  have hdisp_zero : disparity (fun p => mem.read8 p) a = 0 := by
    unfold disparity u64At
    have hbyte : ∀ k < 8,
        (byteAt (fun p => mem.read8 p) (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat = 0 := by
      intro k hk
      change (mem.read8 (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k))).toNat = 0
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
        dsimp only [mem]; rw [ite_eq_right hnc, ite_eq_right hne, ite_eq_left ⟨h1, h2⟩]
      simp [Arm64.Memory.read8, hcell]
    have hstep : ∀ w k, k + w ≤ 8 →
        readLE (fun p => mem.read8 p) (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w = 0 := by
      intro w
      induction w with
      | zero => intro k _; rfl
      | succ w ih =>
        intro k hk
        unfold readLE
        rw [hbyte k (by omega)]
        have htail := ih (k + 1) (by omega)
        rw [← Nat.add_assoc] at htail
        rw [htail]
    exact hstep 8 0 (by omega)
  have hclk_lt : a.current_time_ms + disparity (fun p => mem.read8 p) a < 2 ^ 64 - 1 := by
    rw [hdisp_zero]; simp only [a]; omega
  refine ⟨e, fun p => mem.read8 p, a, ⟨by decide,
    by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide,
    by decide, by decide, by decide, hdur_nz, hclk_lt⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  refine
    { loaded := hloaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi4 : i < 4 := hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          simp [e, s, regs1, regs0, argReg, argsList, IsWithinSlotRange.argsList, a, addr,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, IsWithinSlotRange.argsList, a] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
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

end Lantern.ARM64.lantern_is_within_slot_range
