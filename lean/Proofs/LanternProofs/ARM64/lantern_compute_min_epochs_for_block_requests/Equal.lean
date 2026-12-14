import LanternReference.ComputeMinEpochsForBlockRequests
import LanternModels.ARM64.lantern_compute_min_epochs_for_block_requestsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compute_min_epochs_for_block_requests` on ARM64
(`Armv8.0-A`, AAPCS64 2026Q3) across `phase0..fulu` (`words0`) and `gloas` (`words1`)
and both presets (`mainnet`, `minimal`), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_compute_min_epochs_for_block_requests

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_min_epochs_for_block_requests
open Lantern.Reference
open Lantern.Reference.ComputeMinEpochsForBlockRequests
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeMinEpochsForBlockRequests.spec

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.fork == .gloas then 21 else 7

def variantWords (v : Variant) : Array (BitVec 32) :=
  if v.imageIdx = 0 then words0 else words1

def forkWords : Fork → Array (BitVec 32)
  | .gloas => words1
  | _ => words0

private theorem variantWords_eq_forkWords {v : Variant} (hv : v ∈ variants) :
    ∀ fk, v.fork = some fk → variantWords v = forkWords fk := by
  intro fk hfk
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hfk <;> rfl

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses i s
    target := if isCall i then some s.pc else none }

def HasImage (e : Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = (variantWords v).size * 4 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEv

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def ForkMatch (e : Env) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ ForkMatch e a.fork }

/-! ## Instruction Definitions & Exact Decodes -/

private abbrev p0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0x80#64)
private abbrev p1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0xa0#64)
private abbrev p2 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSR 1
private abbrev p3 : Arm64.Instr := .bCond .CS 0x10#64
private abbrev p4 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private abbrev p5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private abbrev p6 : Arm64.Instr := .ret (.gpr 30#5)
private abbrev p7 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private abbrev p8 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_w0_0 : Arm64.decode words0[0] = some p0 := by decide
private theorem dec_w0_1 : Arm64.decode words0[1] = some p1 := by decide
private theorem dec_w0_2 : Arm64.decode words0[2] = some p2 := by decide
private theorem dec_w0_3 : Arm64.decode words0[3] = some p3 := by decide
private theorem dec_w0_4 : Arm64.decode words0[4] = some p4 := by decide
private theorem dec_w0_5 : Arm64.decode words0[5] = some p5 := by decide
private theorem dec_w0_6 : Arm64.decode words0[6] = some p6 := by decide
private theorem dec_w0_7 : Arm64.decode words0[7] = some p7 := by decide
private theorem dec_w0_8 : Arm64.decode words0[8] = some p8 := by decide

private abbrev g0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x558#64)
private abbrev g1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x560#64)
private abbrev g2  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 5#5) 3#16 0
private abbrev g3  : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 6#5) (.gpr 3#5) (.gpr 5#5) .xzr
private abbrev g4  : Arm64.Instr := .cbz .W64 true (.gpr 6#5) 0x44#64
private abbrev g5  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .xzr
private abbrev g6  : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 6#5) (.gpr 3#5) (.gpr 4#5) .xzr
private abbrev g7  : Arm64.Instr := .cbz .W64 true (.gpr 6#5) 0x38#64
private abbrev g8  : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 6#5) (.gpr 3#5) (.gpr 4#5) .xzr
private abbrev g9  : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 7#5) (.gpr 4#5) (.gpr 4#5) .LSL 0
private abbrev g10 : Arm64.Instr := .bCond .CS 0x2c#64
private abbrev g11 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 7#5) (.gpr 7#5) (.gpr 3#5) .LSL 0
private abbrev g12 : Arm64.Instr := .bCond .CS 0x24#64
private abbrev g13 : Arm64.Instr := .cbz .W64 false (.gpr 7#5) 0x20#64
private abbrev g14 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 6#5) (.gpr 6#5) (.gpr 7#5)
private abbrev g15 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0x80#64)
private abbrev g16 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 2#5) (.gpr 2#5) (.gpr 6#5) .LSR 1
private abbrev g17 : Arm64.Instr := .bCond .CS 0x10#64
private abbrev g18 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private abbrev g19 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private abbrev g20 : Arm64.Instr := .ret (.gpr 30#5)
private abbrev g21 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private abbrev g22 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_w1_0  : Arm64.decode words1[0]  = some g0  := by decide
private theorem dec_w1_1  : Arm64.decode words1[1]  = some g1  := by decide
private theorem dec_w1_2  : Arm64.decode words1[2]  = some g2  := by decide
private theorem dec_w1_3  : Arm64.decode words1[3]  = some g3  := by decide
private theorem dec_w1_4  : Arm64.decode words1[4]  = some g4  := by decide
private theorem dec_w1_5  : Arm64.decode words1[5]  = some g5  := by decide
private theorem dec_w1_6  : Arm64.decode words1[6]  = some g6  := by decide
private theorem dec_w1_7  : Arm64.decode words1[7]  = some g7  := by decide
private theorem dec_w1_8  : Arm64.decode words1[8]  = some g8  := by decide
private theorem dec_w1_9  : Arm64.decode words1[9]  = some g9  := by decide
private theorem dec_w1_10 : Arm64.decode words1[10] = some g10 := by decide
private theorem dec_w1_11 : Arm64.decode words1[11] = some g11 := by decide
private theorem dec_w1_12 : Arm64.decode words1[12] = some g12 := by decide
private theorem dec_w1_13 : Arm64.decode words1[13] = some g13 := by decide
private theorem dec_w1_14 : Arm64.decode words1[14] = some g14 := by decide
private theorem dec_w1_15 : Arm64.decode words1[15] = some g15 := by decide
private theorem dec_w1_16 : Arm64.decode words1[16] = some g16 := by decide
private theorem dec_w1_17 : Arm64.decode words1[17] = some g17 := by decide
private theorem dec_w1_18 : Arm64.decode words1[18] = some g18 := by decide
private theorem dec_w1_19 : Arm64.decode words1[19] = some g19 := by decide
private theorem dec_w1_20 : Arm64.decode words1[20] = some g20 := by decide
private theorem dec_w1_21 : Arm64.decode words1[21] = some g21 := by decide
private theorem dec_w1_22 : Arm64.decode words1[22] = some g22 := by decide

/-! ## Generic Step & Arithmetic Lemmas -/

private theorem umulh_val (x y : BitVec 64) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by omega
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod]
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h128, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]

private theorem mul_overflow_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hle : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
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

private theorem shift64_lsr1_toNat (v : BitVec 64) : (v >>> 1).toNat = v.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem step_ldr (prog : Arm64.Program) (rt rn : BitVec 5) (off ea : BitVec 64)
    (s : Arm64.State) (hrt : rt ≠ 31#5)
    (hea : s.readReg64 (.gpr rn) + off = ea) (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_movz (prog : Arm64.Program) (rd : BitVec 5) (imm : BitVec 16)
    (s : Arm64.State) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, BitVec.shiftLeft_zero]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s rd hrd (imm.zeroExtend 64)

private theorem step_umulh (prog : Arm64.Program) (rd rn rm : BitVec 5)
    (s : Arm64.State) (hrd : rd ≠ 31#5) :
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

private theorem step_madd (prog : Arm64.Program) (rd rn rm : BitVec 5)
    (s : Arm64.State) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) % 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  have hmul : s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr rn)).toNat * (s.readReg64 (.gpr rm)).toNat) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3, hxzr,
    BitVec.zero_add, hmul, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_adds_lsr1 (prog : Arm64.Program) (rd rn rm : BitVec 5)
    (s : Arm64.State) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSR 1) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr rn)).toNat + (s.readReg64 (.gpr rm)).toNat / 2) ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) >>> 1) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsh : shiftVal .W64 (s.readReg64 (.gpr rm)) .LSR 1 = s.readReg64 (.gpr rm) >>> 1 := rfl
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, hsh, evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.setPState, Arm64.State.advancePC, addWithCarry64_false_res, addWithCarry64_false_c,
    shift64_lsr1_toNat]
  refine ⟨rfl, rfl, rfl, rfl, trivial, ?_, fun k hk => ?_⟩
  · change (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) >>> 1))).readReg64 (.gpr rd) = _
    exact writeReg64_readReg64_same _ _ hrd _
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_adds_lsl0 (prog : Arm64.Program) (rd rn rm : BitVec 5)
    (s : Arm64.State) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr rn)).toNat + (s.readReg64 (.gpr rm)).toNat) ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsh : shiftVal .W64 (s.readReg64 (.gpr rm)) .LSL 0 = s.readReg64 (.gpr rm) := by
    simp [shiftVal, shift64]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, hsh, evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.setPState, Arm64.State.advancePC, addWithCarry64_false_res, addWithCarry64_false_c]
  refine ⟨rfl, rfl, rfl, rfl, trivial, ?_, fun k hk => ?_⟩
  · change (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).readReg64 (.gpr rd) = _
    exact writeReg64_readReg64_same _ _ hrd _
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_bcs (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have hcond : ConditionHolds .CS s.pstate = true := hc
    have hs' : prog.evalInst (.bCond .CS off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hcond]
    rw [hs']; refine ⟨?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩; simp [Arm64.State.setPC, hc]
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have hcond : ConditionHolds .CS s.pstate = false := hcf
    have hs' : prog.evalInst (.bCond .CS off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hcond]
    rw [hs']; refine ⟨?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩; simp [Arm64.State.advancePC, hcf]

private theorem step_cbnz (prog : Arm64.Program) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.cbz .W64 true (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) ≠ 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr rt) = 0#64
  · have hcond : ((s.readReg64 (.gpr rt) == 0#64) != true) = false := by simp [hz]
    have hs' : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']; refine ⟨?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩; simp [Arm64.State.advancePC, hz]
  · have hcond : ((s.readReg64 (.gpr rt) == 0#64) != true) = true := by simp [hz]
    have hs' : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond, ↓reduceIte]
    rw [hs']; refine ⟨?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩; simp [Arm64.State.setPC, hz]

private theorem step_cbz (prog : Arm64.Program) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) = 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr rt) = 0#64
  · have hcond : (s.readReg64 (.gpr rt) == 0#64) = true := by simp [hz]
    have hs' : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']; refine ⟨?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩; simp [Arm64.State.setPC, hz]
  · have hcond : (s.readReg64 (.gpr rt) == 0#64) = false := by simp [hz]
    have hs' : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']; refine ⟨?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩; simp [Arm64.State.advancePC, hz]

private theorem step_udiv (prog : Arm64.Program) (rd rn rm : BitVec 5)
    (s : Arm64.State) (hrd : rd ≠ 31#5) (hne : s.readReg64 (.gpr rm) ≠ 0#64) :
    let s' := prog.evalInst (.dataProc2 .W64 .UDIV (.gpr rd) (.gpr rn) (.gpr rm)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hb : (s.readReg64 (.gpr rm) == 0#64) = false := by simp [hne]
  have hdiv : s.readReg64 (.gpr rn) / s.readReg64 (.gpr rm) =
      BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hlt := (s.readReg64 (.gpr rn)).isLt
    have hle : (s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat :=
      Nat.div_le_self _ _
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, hb, Bool.false_eq_true, ↓reduceIte, hdiv,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_str (prog : Arm64.Program) (rt rn : BitVec 5) (s : Arm64.State)
    (dst v : BitVec 64) (hrn : s.readReg64 (.gpr rn) = dst) (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) 0#64)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, hrn, hrt, BitVec.add_zero,
    Arm64.MemWidth.bytes, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst (.ret (.gpr 30#5)) s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s) (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) :=
  dwalk_flat_step hrun hfetch hret hcall (hs1 ▸ hrest)

private theorem pc_step4 (base : BitVec 64) (i j : Nat) (hj : j = i + 1) (hb : 4 * j < 2 ^ 64) :
    base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (4 * j) := by
  rw [BitVec.add_assoc]; refine congrArg (base + ·) ?_
  apply BitVec.eq_of_toNat_eq
  have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h4, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pc_jump (base : BitVec 64) (i j : Nat) (off : BitVec 64)
    (hoff : off.toNat = 4 * (j - i)) (hij : i ≤ j) (hb : 4 * j < 2 ^ 64) :
    base + BitVec.ofNat 64 (4 * i) + off = base + BitVec.ofNat 64 (4 * j) := by
  rw [BitVec.add_assoc]; refine congrArg (base + ·) ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hoff, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsum : 4 * i + 4 * (j - i) = 4 * j := by omega
  rw [hsum, Nat.mod_eq_of_lt (by omega)]


private theorem reg_ne_of_cs (k m : Nat) (hk1 : 19 ≤ k) (hk2 : k ≤ 29) (hm : m < 8) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem addr_readable (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hcfg_fit : Fits a.config CONFIG_SIZE) (off : Nat) (hoff : off + 8 ≤ CONFIG_SIZE) :
    e.state.mem.canRead (addr (a.config + off)) 8 = true := by
  apply canRead8_of_canRead1; intro j hj; apply hadm.readPerm
  have hfit : Fits (a.config + off) 8 := by unfold Fits CONFIG_SIZE at *; omega
  rw [addr_add_nat _ j (by unfold Fits at hfit; omega)]
  change Within a.config CONFIG_SIZE (addr (a.config + off + j))
  unfold Within Lantern.Reference.addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem mem_within_readable (a : Args) (m : Lantern.Reference.Memory)
    (hcfg_fit : Fits a.config CONFIG_SIZE) (off : Nat) (hoff : off + 8 ≤ CONFIG_SIZE) :
    ∀ p ∈ DataAccess.addresses ⟨false, addr (a.config + off), 8⟩, spec.readable m a p := by
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hfit : Fits (a.config + off) 8 := by unfold Fits CONFIG_SIZE at *; omega
  rw [addr_add_nat _ j (by unfold Fits at hfit; omega)]
  change Within a.config CONFIG_SIZE (addr (a.config + off + j))
  unfold Within Lantern.Reference.addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem mem_within_writable (a : Args) (m : Lantern.Reference.Memory)
    (hout_fit : Fits a.out 8) :
    ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
  change Within a.out 8 (addr (a.out + j))
  unfold Within Lantern.Reference.addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
  omega

private theorem holdsU64_write64 (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (out v : Nat) (_hmem : ∀ p, mem.read8 p = m p) (hout : Fits out 8) (hv : v < 2 ^ 64) :
    HoldsU64 (fun p => (mem.write64 (addr out) (BitVec.ofNat 64 v)).read8 p) out v := by
  refine ⟨hv, ?_⟩
  change u64At (fun p => (mem.write64 (addr out) (BitVec.ofNat 64 v)).read8 p) out = v
  rw [readLE_write64 mem out (BitVec.ofNat 64 v) hout, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

private theorem unchanged_write64 (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (out : Nat) (v : BitVec 64) (hmem : ∀ p, mem.read8 p = m p) (hout : Fits out 8) :
    ∀ p, ¬Within out 8 p → (mem.write64 (addr out) v).read8 p = m p := by
  intro p hnw
  rw [read8_write64_outside mem out hout v p hnw]; exact hmem p

private theorem codeLoaded_write64 (e : Env) (ws : Array (BitVec 32)) (out : Nat) (v : BitVec 64)
    (hprog : e.prog = Arm64.Program.ofWords e.base ws.toList)
    (htb : e.textBytes = ws.size * 4)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hout : Fits out 8)
    (hapart : ∀ p, Within out 8 p → ¬image e p) :
    e.prog.CodeLoaded (e.state.mem.write64 (addr out) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  rcases hload with ⟨h1, h2, hcode⟩
  refine ⟨h1, h2, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hcode i hi
  have hlen : e.prog.code.length = ws.size * 4 := by
    rw [hprog, ofWords_code_length, Array.length_toList]; omega
  have hi_lt : i < ws.size * 4 := by rw [← hlen]; exact hi
  have hcode_in : image e (e.prog.base + BitVec.ofNat 64 i) := by
    unfold image Within
    have hbase_eq : e.prog.base = e.base := by rw [hprog]; rfl
    have hsub : (e.prog.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [hbase_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [hbase_eq] at h2; rw [hlen] at h2; omega)]
    rw [hsub, htb]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi_lt _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [read8_write64_outside e.state.mem out hout v _ (fun hw => hapart _ hw hcode_in)]
    exact hr
  · rw [perm_write64]; exact hp
  · exact isLazyFree_write64_false e.state.mem (addr out) _ v hl

/-! ## Shared Return Tail (`mov x0, #imm; ret`) -/

private theorem eval_ret_tail (e : Env) (s : Arm64.State) (ws : Array (BitVec 32))
    (imm : BitVec 16) (idxMov idxRet : Nat)
    (hiM : idxMov < ws.size) (hiR : idxRet < ws.size) (hnext : idxRet = idxMov + 1) (hb : 4 * idxRet < 2 ^ 64)
    (hdecM : Arm64.decode ws[idxMov] = some (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0))
    (hdecR : Arm64.decode ws[idxRet] = some (.ret (.gpr 30#5)))
    (hprog : e.prog = Arm64.Program.ofWords e.base ws.toList)
    (hmk : e.mkEvent = mkEv)
    (hload : e.prog.CodeLoaded s.mem)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * idxMov))
    (hsp : s.sp = e.state.sp)
    (hret : s.readReg64 (.gpr 30#5) = ret e) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.flatMap Event.accesses = [] ∧
      evs.length = 2 ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      f.mem = s.mem ∧
      f.readReg64 (.gpr 0#5) = imm.zeroExtend 64 ∧
      (∀ k : BitVec 5, k ≠ 0#5 → f.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      (∀ ev ∈ evs, ev.target = none) := by
  let iM : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) imm 0
  let iR : Arm64.Instr := .ret (.gpr 30#5)
  have hfM : e.prog.fetchMem s.mem s.pc = some iM := by
    rw [← hdecM, hpc, hprog]
    exact fetch_word_at e.base ws s.mem (by rw [← hprog]; exact hload) ⟨idxMov, hiM⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst iM s := ⟨_, rfl⟩
  have hstM := step_movz e.prog 0#5 imm s (by decide)
  rw [← hs1_eq] at hstM
  obtain ⟨h1_pc0, h1_mem0, h1_run0, h1_sp0, _, h1_x0, h1_regs⟩ := hstM
  have h1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * idxRet) := by
    rw [h1_pc0, hpc]; exact pc_step4 e.base idxMov idxRet hnext hb
  have h1_run : s1.status = .Running := h1_run0.trans hrun
  have h1_sp : s1.sp = e.state.sp := h1_sp0.trans hsp
  have h1_x30 : s1.readReg64 (.gpr 30#5) = ret e := by rw [h1_regs 30#5 (by decide), hret]
  have hfR : e.prog.fetchMem s1.mem s1.pc = some iR := by
    rw [← hdecR, h1_pc, h1_mem0, hprog]
    exact fetch_word_at e.base ws s.mem (by rw [← hprog]; exact hload) ⟨idxRet, hiR⟩
  obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst iR s1 := ⟨_, rfl⟩
  have hstR := step_ret e.prog s1 (ret e) h1_x30
  rw [← hf_eq] at hstR
  obtain ⟨hf_pc, hf_mem0, hf_run0, hf_sp0, hf_regs⟩ := hstR
  let evs := [e.mkEvent iM s, e.mkEvent iR s1]
  have hdwalk : DWalk e.prog e.mkEvent 0 s f evs := by
    refine dwalk_flat_step_eq hrun hfM rfl rfl hs1_eq ?_
    rw [hf_eq]; exact DWalk.last h1_run hfR rfl (by rw [← hf_eq, hf_run0, h1_run])
  refine ⟨f, evs, hdwalk, ?_, rfl, hf_run0.trans h1_run, hf_pc, hf_sp0.trans h1_sp,
    hf_mem0.trans h1_mem0, ?_, ?_, ?_, ?_⟩
  · simp [evs, hmk, mkEv, dataAccesses, iM, iR]
  · rw [hf_regs 0#5, h1_x0]
  · intro k hk; rw [hf_regs k, h1_regs k hk]
  · intro ev hev; simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact hsp
    · exact h1_sp
  · intro ev hev; simp only [evs, hmk, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> rfl

/-! ## Expected Trace Helpers for Confidentiality & Specification -/

def expectedAccesses (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  if a.fork == .gloas then
    let E := churnGloasAt m a
    let C := consolidationChurnAt m a
    let base := [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩,
      ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩]
    if 3 * E < 2 ^ 64 ∧ (3 * E) * C < 2 ^ 64 ∧ 2 * C < 2 ^ 64 ∧
       2 * C + 3 * E < 2 ^ 64 ∧ 2 * C + 3 * E ≠ 0 then
      let q := ((3 * E) * C) / (2 * C + 3 * E)
      let acc := base ++ [⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩]
      if delayAt m a + q / 2 < 2 ^ 64 then acc ++ [⟨true, addr a.out, 8⟩] else acc
    else base
  else
    let base := [⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩,
      ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩]
    if delayAt m a + churnAt m a / 2 < 2 ^ 64 then base ++ [⟨true, addr a.out, 8⟩] else base

def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.fork == .gloas then
    let E := churnGloasAt m a
    let C := consolidationChurnAt m a
    if 3 * E < 2 ^ 64 then
      if (3 * E) * C < 2 ^ 64 then
        if 2 * C < 2 ^ 64 then
          if 2 * C + 3 * E < 2 ^ 64 then
            if 2 * C + 3 * E = 0 then 16
            else
              let q := ((3 * E) * C) / (2 * C + 3 * E)
              if delayAt m a + q / 2 < 2 ^ 64 then 21 else 20
          else 15
        else 13
      else 10
    else 7
  else
    if delayAt m a + churnAt m a / 2 < 2 ^ 64 then 7 else 6

/-! ## Pre-Gloas Execution Proof (`words0`) -/

private theorem eval_preGloas (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a) (hfk : a.fork ≠ .gloas)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  obtain ⟨_, hcfg_fit, _, hout_fit, _⟩ := hentry
  obtain ⟨v, hv_mem, hv_fk, hprog, htb, heoff, hmk⟩ := hfmatch
  have hwords_eq : variantWords v = words0 := by
    rw [variantWords_eq_forkWords hv_mem a.fork hv_fk]
    cases hfk' : a.fork <;> simp [hfk'] at hfk <;> rfl
  rw [hwords_eq] at hprog htb
  let s0 := e.state
  have hload := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [heoff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.config := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := hadm.argRegs 1 (by simp [argsList])
  have hadd_D : addr a.config + 0x80#64 = addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    exact addr_add_nat a.config 128 (by unfold CONFIG_SIZE at *; omega)
  have hadd_Q : addr a.config + 0xa0#64 = addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT) := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_CHURN_LIMIT_QUOTIENT
    exact addr_add_nat a.config 160 (by unfold CONFIG_SIZE at *; omega)
  have hcanR_D := addr_readable e m a hadm hcfg_fit CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)
  have hcanR_Q := addr_readable e m a hadm hcfg_fit CONFIG_CHURN_LIMIT_QUOTIENT (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)
  have hcanW_o : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj; refine (hadm.writePerm _ ?_).2
    rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
    change Within a.out 8 (addr (a.out + j)); unfold Within Lantern.Reference.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
  have hD_nat : (s0.mem.read64 (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY))).toNat = delayAt m a :=
    read64_toNat_eq_u64At s0.mem m hadm.memory (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
  have hQ_nat : (s0.mem.read64 (addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT))).toNat = churnAt m a :=
    read64_toNat_eq_u64At s0.mem m hadm.memory (a.config + CONFIG_CHURN_LIMIT_QUOTIENT)
  -- Step 0: p0
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some p0 := by
    rw [← dec_w0_0, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨0, by decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst p0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog 2#5 0#5 0x80#64 (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY)) s0 (by decide) (by rw [hx0, hadd_D]) hcanR_D
  rw [← hs1_eq] at hst0
  obtain ⟨h1_pc0, h1_mem, h1_run0, h1_sp, _, h1_x2_0, h1_regs⟩ := hst0
  have h1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [h1_pc0, hpc0]
  have h1_run : s1.status = .Running := h1_run0.trans hrun0
  have h1_x0 : s1.readReg64 (.gpr 0#5) = addr a.config := by rw [h1_regs 0#5 (by decide), hx0]
  have h1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by rw [h1_regs 1#5 (by decide), hx1]
  have h1_x2_nat : (s1.readReg64 (.gpr 2#5)).toNat = delayAt m a := by rw [h1_x2_0, hD_nat]
  -- Step 1: p1
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some p1 := by
    rw [← dec_w0_1, h1_pc, h1_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨1, by decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst p1 s1 := ⟨_, rfl⟩
  have hst1 := step_ldr e.prog 3#5 0#5 0xa0#64 (addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT)) s1 (by decide) (by rw [h1_x0, hadd_Q]) (by rw [h1_mem]; exact hcanR_Q)
  rw [← hs2_eq] at hst1
  obtain ⟨h2_pc0, h2_mem0, h2_run0, h2_sp0, _, h2_x3_0, h2_regs⟩ := hst1
  have h2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [h2_pc0, h1_pc]; exact pc_step4 e.base 1 2 rfl (by decide)
  have h2_mem : s2.mem = s0.mem := h2_mem0.trans h1_mem
  have h2_run : s2.status = .Running := h2_run0.trans h1_run
  have h2_sp : s2.sp = s0.sp := h2_sp0.trans h1_sp
  have h2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by rw [h2_regs 1#5 (by decide), h1_x1]
  have h2_x2_nat : (s2.readReg64 (.gpr 2#5)).toNat = delayAt m a := by rw [h2_regs 2#5 (by decide), h1_x2_nat]
  have h2_x3_nat : (s2.readReg64 (.gpr 3#5)).toNat = churnAt m a := by rw [h2_x3_0, h1_mem, hQ_nat]
  -- Step 2: p2
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some p2 := by
    rw [← dec_w0_2, h2_pc, h2_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨2, by decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst p2 s2 := ⟨_, rfl⟩
  have hst2 := step_adds_lsr1 e.prog 2#5 2#5 3#5 s2 (by decide)
  rw [← hs3_eq] at hst2
  obtain ⟨h3_pc0, h3_mem0, h3_run0, h3_sp0, h3_c0, h3_x2_0, h3_regs⟩ := hst2
  have h3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [h3_pc0, h2_pc]; exact pc_step4 e.base 2 3 rfl (by decide)
  have h3_mem : s3.mem = s0.mem := h3_mem0.trans h2_mem
  have h3_run : s3.status = .Running := h3_run0.trans h2_run
  have h3_sp : s3.sp = s0.sp := h3_sp0.trans h2_sp
  have h3_c : s3.pstate.c = decide (2 ^ 64 ≤ delayAt m a + churnAt m a / 2) := by
    rw [h3_c0, h2_x2_nat, h2_x3_nat]
  have h3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 ((delayAt m a + churnAt m a / 2) % 2 ^ 64) := by
    rw [h3_x2_0]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, shift64_lsr1_toNat, h2_x2_nat, h2_x3_nat, BitVec.toNat_ofNat]; simp
  have h3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by rw [h3_regs 1#5 (by decide), h2_x1]
  have h3_keep : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 2#5 → k ≠ 3#5 → s3.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k _ hk2 hk3; rw [h3_regs k hk2, h2_regs k hk3, h1_regs k hk2]
  -- Step 3: p3 (b.hs +0x10)
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some p3 := by
    rw [← dec_w0_3, h3_pc, h3_mem, hprog]
    exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨3, by decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst p3 s3 := ⟨_, rfl⟩
  have hst3 := step_bcs e.prog 0x10#64 s3
  rw [← hs4_eq] at hst3
  obtain ⟨h4_pc0, h4_mem0, h4_run0, h4_sp0, _, h4_regs⟩ := hst3
  have h4_mem : s4.mem = s0.mem := h4_mem0.trans h3_mem
  have h4_run : s4.status = .Running := h4_run0.trans h3_run
  have h4_sp : s4.sp = s0.sp := h4_sp0.trans h3_sp
  have hfk_b : (a.fork == .gloas) = false := beq_false_of_ne hfk
  have hev0 : (e.mkEvent p0 s0).accesses = [⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩] := by
    rw [hmk]; simp [mkEv, p0, dataAccesses, evalAddrMode, hx0, hadd_D]
  have hev1 : (e.mkEvent p1 s1).accesses = [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩] := by
    rw [hmk]; simp [mkEv, p1, dataAccesses, evalAddrMode, h1_x0, hadd_Q]
  have hev2 : (e.mkEvent p2 s2).accesses = [] := by rw [hmk]; simp [mkEv, p2, dataAccesses]
  have hev3 : (e.mkEvent p3 s3).accesses = [] := by rw [hmk]; simp [mkEv, p3, dataAccesses]
  have hin_D := mem_within_readable a m hcfg_fit CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)
  have hin_Q := mem_within_readable a m hcfg_fit CONFIG_CHURN_LIMIT_QUOTIENT (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)
  have hin_o := mem_within_writable a m hout_fit
  have hret4 : s4.readReg64 (.gpr 30#5) = ret e := by rw [h4_regs, h3_keep 30#5 (by decide) (by decide) (by decide)]; rfl
  by_cases hsum : delayAt m a + churnAt m a / 2 < 2 ^ 64
  · have hcf_f : s3.pstate.c = false := by rw [h3_c]; exact decide_eq_false (by omega)
    have h4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [h4_pc0, ite_eq_right (by simp [hcf_f]), h3_pc]; exact pc_step4 e.base 3 4 rfl (by decide)
    have h4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (delayAt m a + churnAt m a / 2) := by
      rw [h4_regs, h3_x2, Nat.mod_eq_of_lt hsum]
    have h4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by rw [h4_regs, h3_x1]
    -- Step 4: p4 (str)
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some p4 := by
      rw [← dec_w0_4, h4_pc, h4_mem, hprog]
      exact fetch_word_at e.base words0 s0.mem (by rw [← hprog]; exact hload) ⟨4, by decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst p4 s4 := ⟨_, rfl⟩
    have hst4 := step_str e.prog 2#5 1#5 s4 (addr a.out) (BitVec.ofNat 64 (delayAt m a + churnAt m a / 2)) h4_x1 h4_x2 (by rw [h4_mem]; exact hcanW_o)
    rw [← hs5_eq] at hst4
    obtain ⟨h5_pc0, h5_mem0, h5_run0, h5_sp0, _, h5_regs⟩ := hst4
    have h5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [h5_pc0, h4_pc]; exact pc_step4 e.base 4 5 rfl (by decide)
    have h5_mem : s5.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (delayAt m a + churnAt m a / 2)) := by rw [h5_mem0, h4_mem]
    have h5_run : s5.status = .Running := h5_run0.trans h4_run
    have h5_sp : s5.sp = s0.sp := h5_sp0.trans h4_sp
    have hload5 : e.prog.CodeLoaded s5.mem := by
      rw [h5_mem]; exact codeLoaded_write64 e words0 a.out _ hprog htb hload hout_fit hadm.dataApart
    have hret5 : s5.readReg64 (.gpr 30#5) = ret e := by rw [h5_regs, hret4]
    obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
      eval_ret_tail e s5 words0 0#16 5 6 (by decide) (by decide) rfl (by decide) dec_w0_5 dec_w0_6 hprog hmk hload5 h5_run h5_pc h5_sp hret5
    let evs := [e.mkEvent p0 s0, e.mkEvent p1 s1, e.mkEvent p2 s2, e.mkEvent p3 s3, e.mkEvent p4 s4] ++ evs_t
    have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq ?_
      exact dwalk_flat_step_eq h4_run hf4 rfl rfl hs5_eq hdw_t
    have hev4 : (e.mkEvent p4 s4).accesses = [⟨true, addr a.out, 8⟩] := by
      rw [hmk]; simp [mkEv, p4, dataAccesses, evalAddrMode, h4_x1]
    have hflat_lit : evs.flatMap Event.accesses =
        [⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩,
         ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩,
         ⟨true, addr a.out, 8⟩] := by
      simp [evs, hfl_t, hev0, hev1, hev2, hev3, hev4]
    have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
      rw [hflat_lit]; simp [expectedAccesses, hfk, hsum]
    have hlen : evs.length = expectedSteps m a := by
      dsimp only [evs, expectedSteps]; rw [hfk_b]; simp [hlen_t, hsum]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | h
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · exact hcall_t ev h
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | h
      · rw [hmk]; rfl
      · rw [hmk]; exact h1_sp
      · rw [hmk]; exact h2_sp
      · rw [hmk]; exact h3_sp
      · rw [hmk]; exact h4_sp
      · exact hsp_t ev h
    have hspec_ok : specVal m a = some (delayAt m a + churnAt m a / 2) := by
      simp [specVal, hfk, preGloasSpec, hsum]
    refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
        rw [result_iff_specVal, hspec_ok]; dsimp only [project]
        refine ⟨?_, ?_⟩
        · dsimp only [argReg]; rw [hf_x0]; rfl
        · rw [hf_mem, h5_mem]; exact holdsU64_write64 s0.mem m a.out _ hadm.memory hout_fit hsum
      · intro p hp; dsimp only [project] at hp
        simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
          show (false == true) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
          List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
        exact Or.inl (hin_o p hp.1)
      · intro p hp; dsimp only [project] at hp
        simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
          show (true == false) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hp
        rcases hp.1 with h1 | h2
        · exact Or.inl (hin_D p h1)
        · exact Or.inl (hin_Q p h2)
      · intro p hnw _ _; dsimp only [project]; rw [hf_mem, h5_mem]
        exact unchanged_write64 s0.mem m a.out _ hadm.memory hout_fit p hnw
      · intro hne; exfalso; apply hne; dsimp only [project, argReg]; rw [hf_x0]; rfl
      · intro _; rfl
      · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
      · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
      · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hsum]
      · rfl
    · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
      · intro k hk1 hk2
        have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
        have hk2' : BitVec.ofNat 5 k ≠ 2#5 := reg_ne_of_cs k 2 hk1 hk2 (by omega)
        have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
        dsimp only [argReg]; rw [hf_keep _ hk0', h5_regs, h4_regs, h3_keep _ hk0' hk2' hk3']
      · dsimp only [argReg]; rw [hf_keep _ (by decide), h5_regs, h4_regs, h3_keep _ (by decide) (by decide) (by decide)]
  · -- Overflow path: p3 taken to word 7 (p7, p8)
    have hcf_t : s3.pstate.c = true := by rw [h3_c]; exact decide_eq_true (by omega)
    have h4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [h4_pc0, ite_eq_left (by simp [hcf_t]), h3_pc]; exact pc_jump e.base 3 7 0x10#64 rfl (by decide) (by decide)
    have hload4 : e.prog.CodeLoaded s4.mem := by rw [h4_mem]; exact hload
    obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
      eval_ret_tail e s4 words0 4#16 7 8 (by decide) (by decide) rfl (by decide) dec_w0_7 dec_w0_8 hprog hmk hload4 h4_run h4_pc h4_sp hret4
    let evs := [e.mkEvent p0 s0, e.mkEvent p1 s1, e.mkEvent p2 s2, e.mkEvent p3 s3] ++ evs_t
    have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
      exact dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq hdw_t
    have hflat_lit : evs.flatMap Event.accesses =
        [⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩,
         ⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT), 8⟩] := by
      simp [evs, hfl_t, hev0, hev1, hev2, hev3]
    have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
      rw [hflat_lit]; simp [expectedAccesses, hfk, hsum]
    have hlen : evs.length = expectedSteps m a := by
      dsimp only [evs, expectedSteps]; rw [hfk_b]; simp [hlen_t, hsum]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | h
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · exact hcall_t ev h
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | h
      · rw [hmk]; rfl
      · rw [hmk]; exact h1_sp
      · rw [hmk]; exact h2_sp
      · rw [hmk]; exact h3_sp
      · exact hsp_t ev h
    have hspec_ov : specVal m a = none := by simp [specVal, hfk, preGloasSpec, hsum]
    refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
        rw [result_iff_specVal, hspec_ov]; dsimp only [project, argReg]; rw [hf_x0]; decide
      · intro p hp; dsimp only [project] at hp
        simp [dataBytes, hflat_lit] at hp
      · intro p hp; dsimp only [project] at hp
        simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
          beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hp
        rcases hp.1 with h1 | h2
        · exact Or.inl (hin_D p h1)
        · exact Or.inl (hin_Q p h2)
      · intro p _ _ _; dsimp only [project]; rw [hf_mem, h4_mem]; exact hadm.memory p
      · intro _ p _; dsimp only [project]; rw [hf_mem, h4_mem]; exact hadm.memory p
      · intro _; rfl
      · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
      · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
      · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hsum]
      · rfl
    · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
      · intro k hk1 hk2
        have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
        have hk2' : BitVec.ofNat 5 k ≠ 2#5 := reg_ne_of_cs k 2 hk1 hk2 (by omega)
        have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
        dsimp only [argReg]; rw [hf_keep _ hk0', h4_regs, h3_keep _ hk0' hk2' hk3']
      · dsimp only [argReg]; rw [hf_keep _ (by decide), h4_regs, h3_keep _ (by decide) (by decide) (by decide)]

/-! ## Gloas Execution Proof (`words1`) -/

private theorem eval_gloas (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hentry : spec.entry m a) (hfk : a.fork = .gloas)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  obtain ⟨_, hcfg_fit, _, hout_fit, _⟩ := hentry
  obtain ⟨v, hv_mem, hv_fk, hprog, htb, heoff, hmk⟩ := hfmatch
  have hwords_eq : variantWords v = words1 := by
    rw [variantWords_eq_forkWords hv_mem a.fork hv_fk, hfk]; rfl
  rw [hwords_eq] at hprog htb
  let s0 := e.state
  have hload := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [heoff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.config := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := hadm.argRegs 1 (by simp [argsList])
  have hadd_E : addr a.config + 0x558#64 = addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS) := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS
    exact addr_add_nat a.config 1368 (by unfold CONFIG_SIZE at *; omega)
  have hadd_C : addr a.config + 0x560#64 = addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT) := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT
    exact addr_add_nat a.config 1376 (by unfold CONFIG_SIZE at *; omega)
  have hadd_D : addr a.config + 0x80#64 = addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY) := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    exact addr_add_nat a.config 128 (by unfold CONFIG_SIZE at *; omega)
  have hcanR_E := addr_readable e m a hadm hcfg_fit CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS (by unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega)
  have hcanR_C := addr_readable e m a hadm hcfg_fit CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT (by unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)
  have hcanR_D := addr_readable e m a hadm hcfg_fit CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)
  have hcanW_o : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj; refine (hadm.writePerm _ ?_).2
    rw [addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
    change Within a.out 8 (addr (a.out + j)); unfold Within Lantern.Reference.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]; omega
  have hE_nat : (s0.mem.read64 (addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS))).toNat = churnGloasAt m a :=
    read64_toNat_eq_u64At s0.mem m hadm.memory (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS)
  have hC_nat : (s0.mem.read64 (addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT))).toNat = consolidationChurnAt m a :=
    read64_toNat_eq_u64At s0.mem m hadm.memory (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT)
  have hD_nat : (s0.mem.read64 (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY))).toNat = delayAt m a :=
    read64_toNat_eq_u64At s0.mem m hadm.memory (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
  have hin_E := mem_within_readable a m hcfg_fit CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS (by unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega)
  have hin_C := mem_within_readable a m hcfg_fit CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT (by unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)
  have hin_D := mem_within_readable a m hcfg_fit CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)
  have hin_o := mem_within_writable a m hout_fit
  -- Step 0: g0 (ldr x3, [x0, #0x558])
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some g0 := by
    rw [← dec_w1_0, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨0, by decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst g0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr e.prog 3#5 0#5 0x558#64 (addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS)) s0 (by decide) (by rw [hx0, hadd_E]) hcanR_E
  rw [← hs1_eq] at hst0
  obtain ⟨h1_pc0, h1_mem, h1_run0, h1_sp, _, h1_x3_0, h1_regs⟩ := hst0
  have h1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [h1_pc0, hpc0]
  have h1_run : s1.status = .Running := h1_run0.trans hrun0
  have h1_x0 : s1.readReg64 (.gpr 0#5) = addr a.config := by rw [h1_regs 0#5 (by decide), hx0]
  have h1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by rw [h1_regs 1#5 (by decide), hx1]
  have h1_x3_nat : (s1.readReg64 (.gpr 3#5)).toNat = churnGloasAt m a := by rw [h1_x3_0, hE_nat]
  -- Step 1: g1 (ldr x4, [x0, #0x560])
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some g1 := by
    rw [← dec_w1_1, h1_pc, h1_mem, hprog]
    exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨1, by decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst g1 s1 := ⟨_, rfl⟩
  have hst1 := step_ldr e.prog 4#5 0#5 0x560#64 (addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT)) s1 (by decide) (by rw [h1_x0, hadd_C]) (by rw [h1_mem]; exact hcanR_C)
  rw [← hs2_eq] at hst1
  obtain ⟨h2_pc0, h2_mem0, h2_run0, h2_sp0, _, h2_x4_0, h2_regs⟩ := hst1
  have h2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [h2_pc0, h1_pc]; exact pc_step4 e.base 1 2 rfl (by decide)
  have h2_mem : s2.mem = s0.mem := h2_mem0.trans h1_mem
  have h2_run : s2.status = .Running := h2_run0.trans h1_run
  have h2_sp : s2.sp = s0.sp := h2_sp0.trans h1_sp
  have h2_x0 : s2.readReg64 (.gpr 0#5) = addr a.config := by rw [h2_regs 0#5 (by decide), h1_x0]
  have h2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by rw [h2_regs 1#5 (by decide), h1_x1]
  have h2_x3_nat : (s2.readReg64 (.gpr 3#5)).toNat = churnGloasAt m a := by rw [h2_regs 3#5 (by decide), h1_x3_nat]
  have h2_x4_nat : (s2.readReg64 (.gpr 4#5)).toNat = consolidationChurnAt m a := by rw [h2_x4_0, h1_mem, hC_nat]
  -- Step 2: g2 (mov x5, #3)
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some g2 := by
    rw [← dec_w1_2, h2_pc, h2_mem, hprog]
    exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨2, by decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst g2 s2 := ⟨_, rfl⟩
  have hst2 := step_movz e.prog 5#5 3#16 s2 (by decide)
  rw [← hs3_eq] at hst2
  obtain ⟨h3_pc0, h3_mem0, h3_run0, h3_sp0, _, h3_x5_0, h3_regs⟩ := hst2
  have h3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [h3_pc0, h2_pc]; exact pc_step4 e.base 2 3 rfl (by decide)
  have h3_mem : s3.mem = s0.mem := h3_mem0.trans h2_mem
  have h3_run : s3.status = .Running := h3_run0.trans h2_run
  have h3_sp : s3.sp = s0.sp := h3_sp0.trans h2_sp
  have h3_x0 : s3.readReg64 (.gpr 0#5) = addr a.config := by rw [h3_regs 0#5 (by decide), h2_x0]
  have h3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by rw [h3_regs 1#5 (by decide), h2_x1]
  have h3_x3_nat : (s3.readReg64 (.gpr 3#5)).toNat = churnGloasAt m a := by rw [h3_regs 3#5 (by decide), h2_x3_nat]
  have h3_x4_nat : (s3.readReg64 (.gpr 4#5)).toNat = consolidationChurnAt m a := by rw [h3_regs 4#5 (by decide), h2_x4_nat]
  have h3_x5_nat : (s3.readReg64 (.gpr 5#5)).toNat = 3 := by rw [h3_x5_0]; rfl
  -- Step 3: g3 (umulh x6, x3, x5)
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some g3 := by
    rw [← dec_w1_3, h3_pc, h3_mem, hprog]
    exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨3, by decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst g3 s3 := ⟨_, rfl⟩
  have hst3 := step_umulh e.prog 6#5 3#5 5#5 s3 (by decide)
  rw [← hs4_eq] at hst3
  obtain ⟨h4_pc0, h4_mem0, h4_run0, h4_sp0, _, h4_x6_0, h4_regs⟩ := hst3
  have h4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [h4_pc0, h3_pc]; exact pc_step4 e.base 3 4 rfl (by decide)
  have h4_mem : s4.mem = s0.mem := h4_mem0.trans h3_mem
  have h4_run : s4.status = .Running := h4_run0.trans h3_run
  have h4_sp : s4.sp = s0.sp := h4_sp0.trans h3_sp
  have h4_x0 : s4.readReg64 (.gpr 0#5) = addr a.config := by rw [h4_regs 0#5 (by decide), h3_x0]
  have h4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by rw [h4_regs 1#5 (by decide), h3_x1]
  have h4_x3_nat : (s4.readReg64 (.gpr 3#5)).toNat = churnGloasAt m a := by rw [h4_regs 3#5 (by decide), h3_x3_nat]
  have h4_x4_nat : (s4.readReg64 (.gpr 4#5)).toNat = consolidationChurnAt m a := by rw [h4_regs 4#5 (by decide), h3_x4_nat]
  have h4_x5_nat : (s4.readReg64 (.gpr 5#5)).toNat = 3 := by rw [h4_regs 5#5 (by decide), h3_x5_nat]
  have h4_x6 : s4.readReg64 (.gpr 6#5) = BitVec.ofNat 64 ((churnGloasAt m a * 3) / 2 ^ 64) := by
    rw [h4_x6_0, h3_x3_nat, h3_x5_nat]
  have h4_keep : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 3#5 → k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 →
      s4.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k hk0 hk3 hk4 hk5 hk6; rw [h4_regs k hk6, h3_regs k hk5, h2_regs k hk4, h1_regs k hk3]
  -- Step 4: g4 (cbnz x6, +0x44 -> word 21)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some g4 := by
    rw [← dec_w1_4, h4_pc, h4_mem, hprog]
    exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨4, by decide⟩
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst g4 s4 := ⟨_, rfl⟩
  have hst4 := step_cbnz e.prog 6#5 0x44#64 s4
  rw [← hs5_eq] at hst4
  obtain ⟨h5_pc0, h5_mem0, h5_run0, h5_sp0, _, h5_regs⟩ := hst4
  have h5_mem : s5.mem = s0.mem := h5_mem0.trans h4_mem
  have h5_run : s5.status = .Running := h5_run0.trans h4_run
  have h5_sp : s5.sp = s0.sp := h5_sp0.trans h4_sp
  have hE_lt := ComputeMinEpochsForBlockRequests.u64At_lt m (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS)
  have hC_lt := ComputeMinEpochsForBlockRequests.u64At_lt m (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT)
  have hmul1_iff := mul_overflow_iff (x := churnGloasAt m a) (y := 3) (by exact hE_lt) (by decide)
  have hev0 : (e.mkEvent g0 s0).accesses = [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩] := by
    rw [hmk]; simp [mkEv, g0, dataAccesses, evalAddrMode, hx0, hadd_E]
  have hev1 : (e.mkEvent g1 s1).accesses = [⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩] := by
    rw [hmk]; simp [mkEv, g1, dataAccesses, evalAddrMode, h1_x0, hadd_C]
  have hev2 : (e.mkEvent g2 s2).accesses = [] := by rw [hmk]; simp [mkEv, g2, dataAccesses]
  have hev3 : (e.mkEvent g3 s3).accesses = [] := by rw [hmk]; simp [mkEv, g3, dataAccesses]
  have hev4 : (e.mkEvent g4 s4).accesses = [] := by rw [hmk]; simp [mkEv, g4, dataAccesses]
  by_cases hc1 : 3 * churnGloasAt m a < 2 ^ 64
  · have hc1_m : churnGloasAt m a * 3 < 2 ^ 64 := by omega
    have hz4 : s4.readReg64 (.gpr 6#5) = 0#64 := by rw [h4_x6]; exact hmul1_iff.mpr hc1_m
    have h5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [h5_pc0, ite_eq_right (by simp [hz4]), h4_pc]; exact pc_step4 e.base 4 5 rfl (by decide)
    -- Step 5: g5 (mul x3, x3, x5)
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some g5 := by
      rw [← dec_w1_5, h5_pc, h5_mem, hprog]
      exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨5, by decide⟩
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst g5 s5 := ⟨_, rfl⟩
    have hst5 := step_madd e.prog 3#5 3#5 5#5 s5 (by decide)
    rw [← hs6_eq] at hst5
    obtain ⟨h6_pc0, h6_mem0, h6_run0, h6_sp0, _, h6_x3_0, h6_regs⟩ := hst5
    have h6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [h6_pc0, h5_pc]; exact pc_step4 e.base 5 6 rfl (by decide)
    have h6_mem : s6.mem = s0.mem := h6_mem0.trans h5_mem
    have h6_run : s6.status = .Running := h6_run0.trans h5_run
    have h6_sp : s6.sp = s0.sp := h6_sp0.trans h5_sp
    have h6_x0 : s6.readReg64 (.gpr 0#5) = addr a.config := by rw [h6_regs 0#5 (by decide), h5_regs, h4_x0]
    have h6_x1 : s6.readReg64 (.gpr 1#5) = addr a.out := by rw [h6_regs 1#5 (by decide), h5_regs, h4_x1]
    have h6_x3_nat : (s6.readReg64 (.gpr 3#5)).toNat = 3 * churnGloasAt m a := by
      rw [h6_x3_0, h5_regs, h5_regs, h4_x3_nat, h4_x5_nat, BitVec.toNat_ofNat,
        show churnGloasAt m a * 3 = 3 * churnGloasAt m a from Nat.mul_comm _ _,
        Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc1]
    have h6_x4_nat : (s6.readReg64 (.gpr 4#5)).toNat = consolidationChurnAt m a := by rw [h6_regs 4#5 (by decide), h5_regs, h4_x4_nat]
    -- Step 6: g6 (umulh x6, x3, x4)
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some g6 := by
      rw [← dec_w1_6, h6_pc, h6_mem, hprog]
      exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨6, by decide⟩
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst g6 s6 := ⟨_, rfl⟩
    have hst6 := step_umulh e.prog 6#5 3#5 4#5 s6 (by decide)
    rw [← hs7_eq] at hst6
    obtain ⟨h7_pc0, h7_mem0, h7_run0, h7_sp0, _, h7_x6_0, h7_regs⟩ := hst6
    have h7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [h7_pc0, h6_pc]; exact pc_step4 e.base 6 7 rfl (by decide)
    have h7_mem : s7.mem = s0.mem := h7_mem0.trans h6_mem
    have h7_run : s7.status = .Running := h7_run0.trans h6_run
    have h7_sp : s7.sp = s0.sp := h7_sp0.trans h6_sp
    have h7_x0 : s7.readReg64 (.gpr 0#5) = addr a.config := by rw [h7_regs 0#5 (by decide), h6_x0]
    have h7_x1 : s7.readReg64 (.gpr 1#5) = addr a.out := by rw [h7_regs 1#5 (by decide), h6_x1]
    have h7_x3_nat : (s7.readReg64 (.gpr 3#5)).toNat = 3 * churnGloasAt m a := by rw [h7_regs 3#5 (by decide), h6_x3_nat]
    have h7_x4_nat : (s7.readReg64 (.gpr 4#5)).toNat = consolidationChurnAt m a := by rw [h7_regs 4#5 (by decide), h6_x4_nat]
    have h7_x6 : s7.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (((3 * churnGloasAt m a) * consolidationChurnAt m a) / 2 ^ 64) := by
      rw [h7_x6_0, h6_x3_nat, h6_x4_nat]
    have h7_keep : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 3#5 → k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 →
        s7.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k hk0 hk3 hk4 hk5 hk6; rw [h7_regs k hk6, h6_regs k hk3, h5_regs, h4_keep k hk0 hk3 hk4 hk5 hk6]
    -- Step 7: g7 (cbnz x6, +0x38 -> word 21)
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some g7 := by
      rw [← dec_w1_7, h7_pc, h7_mem, hprog]
      exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨7, by decide⟩
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Arm64.State, s8 = e.prog.evalInst g7 s7 := ⟨_, rfl⟩
    have hst7 := step_cbnz e.prog 6#5 0x38#64 s7
    rw [← hs8_eq] at hst7
    obtain ⟨h8_pc0, h8_mem0, h8_run0, h8_sp0, _, h8_regs⟩ := hst7
    have h8_mem : s8.mem = s0.mem := h8_mem0.trans h7_mem
    have h8_run : s8.status = .Running := h8_run0.trans h7_run
    have h8_sp : s8.sp = s0.sp := h8_sp0.trans h7_sp
    have hmul2_iff := mul_overflow_iff (x := 3 * churnGloasAt m a) (y := consolidationChurnAt m a) hc1 hC_lt
    have hev5 : (e.mkEvent g5 s5).accesses = [] := by rw [hmk]; simp [mkEv, g5, dataAccesses]
    have hev6 : (e.mkEvent g6 s6).accesses = [] := by rw [hmk]; simp [mkEv, g6, dataAccesses]
    have hev7 : (e.mkEvent g7 s7).accesses = [] := by rw [hmk]; simp [mkEv, g7, dataAccesses]
    by_cases hc2 : (3 * churnGloasAt m a) * consolidationChurnAt m a < 2 ^ 64
    · have hz7 : s7.readReg64 (.gpr 6#5) = 0#64 := by rw [h7_x6]; exact hmul2_iff.mpr hc2
      have h8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [h8_pc0, ite_eq_right (by simp [hz7]), h7_pc]; exact pc_step4 e.base 7 8 rfl (by decide)
      -- Step 8: g8 (mul x6, x3, x4)
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some g8 := by
        rw [← dec_w1_8, h8_pc, h8_mem, hprog]
        exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨8, by decide⟩
      obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Arm64.State, s9 = e.prog.evalInst g8 s8 := ⟨_, rfl⟩
      have hst8 := step_madd e.prog 6#5 3#5 4#5 s8 (by decide)
      rw [← hs9_eq] at hst8
      obtain ⟨h9_pc0, h9_mem0, h9_run0, h9_sp0, _, h9_x6_0, h9_regs⟩ := hst8
      have h9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [h9_pc0, h8_pc]; exact pc_step4 e.base 8 9 rfl (by decide)
      have h9_mem : s9.mem = s0.mem := h9_mem0.trans h8_mem
      have h9_run : s9.status = .Running := h9_run0.trans h8_run
      have h9_sp : s9.sp = s0.sp := h9_sp0.trans h8_sp
      have h9_x0 : s9.readReg64 (.gpr 0#5) = addr a.config := by rw [h9_regs 0#5 (by decide), h8_regs, h7_x0]
      have h9_x1 : s9.readReg64 (.gpr 1#5) = addr a.out := by rw [h9_regs 1#5 (by decide), h8_regs, h7_x1]
      have h9_x3_nat : (s9.readReg64 (.gpr 3#5)).toNat = 3 * churnGloasAt m a := by rw [h9_regs 3#5 (by decide), h8_regs, h7_x3_nat]
      have h9_x4_nat : (s9.readReg64 (.gpr 4#5)).toNat = consolidationChurnAt m a := by rw [h9_regs 4#5 (by decide), h8_regs, h7_x4_nat]
      have h9_x6_nat : (s9.readReg64 (.gpr 6#5)).toNat = (3 * churnGloasAt m a) * consolidationChurnAt m a := by
        rw [h9_x6_0, h8_regs, h8_regs, h7_x3_nat, h7_x4_nat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt hc2]
      -- Step 9: g9 (adds x7, x4, x4)
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some g9 := by
        rw [← dec_w1_9, h9_pc, h9_mem, hprog]
        exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨9, by decide⟩
      obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Arm64.State, s10 = e.prog.evalInst g9 s9 := ⟨_, rfl⟩
      have hst9 := step_adds_lsl0 e.prog 7#5 4#5 4#5 s9 (by decide)
      rw [← hs10_eq] at hst9
      obtain ⟨h10_pc0, h10_mem0, h10_run0, h10_sp0, h10_c0, h10_x7_0, h10_regs⟩ := hst9
      have h10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by rw [h10_pc0, h9_pc]; exact pc_step4 e.base 9 10 rfl (by decide)
      have h10_mem : s10.mem = s0.mem := h10_mem0.trans h9_mem
      have h10_run : s10.status = .Running := h10_run0.trans h9_run
      have h10_sp : s10.sp = s0.sp := h10_sp0.trans h9_sp
      have h10_c : s10.pstate.c = decide (2 ^ 64 ≤ 2 * consolidationChurnAt m a) := by
        rw [h10_c0, h9_x4_nat, show consolidationChurnAt m a + consolidationChurnAt m a = 2 * consolidationChurnAt m a by omega]
      have h10_x7 : s10.readReg64 (.gpr 7#5) = BitVec.ofNat 64 ((2 * consolidationChurnAt m a) % 2 ^ 64) := by
        rw [h10_x7_0]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, h9_x4_nat, BitVec.toNat_ofNat]; omega
      have h10_x0 : s10.readReg64 (.gpr 0#5) = addr a.config := by rw [h10_regs 0#5 (by decide), h9_x0]
      have h10_x1 : s10.readReg64 (.gpr 1#5) = addr a.out := by rw [h10_regs 1#5 (by decide), h9_x1]
      have h10_x3_nat : (s10.readReg64 (.gpr 3#5)).toNat = 3 * churnGloasAt m a := by rw [h10_regs 3#5 (by decide), h9_x3_nat]
      have h10_x6_nat : (s10.readReg64 (.gpr 6#5)).toNat = (3 * churnGloasAt m a) * consolidationChurnAt m a := by
        rw [h10_regs 6#5 (by decide), h9_x6_nat]
      have h10_keep : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 3#5 → k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 → k ≠ 7#5 →
          s10.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
        intro k hk0 hk3 hk4 hk5 hk6 hk7; rw [h10_regs k hk7, h9_regs k hk6, h8_regs, h7_keep k hk0 hk3 hk4 hk5 hk6]
      -- Step 10: g10 (b.hs +0x2c -> word 21)
      have hf10 : e.prog.fetchMem s10.mem s10.pc = some g10 := by
        rw [← dec_w1_10, h10_pc, h10_mem, hprog]
        exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨10, by decide⟩
      obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Arm64.State, s11 = e.prog.evalInst g10 s10 := ⟨_, rfl⟩
      have hst10 := step_bcs e.prog 0x2c#64 s10
      rw [← hs11_eq] at hst10
      obtain ⟨h11_pc0, h11_mem0, h11_run0, h11_sp0, _, h11_regs⟩ := hst10
      have h11_mem : s11.mem = s0.mem := h11_mem0.trans h10_mem
      have h11_run : s11.status = .Running := h11_run0.trans h10_run
      have h11_sp : s11.sp = s0.sp := h11_sp0.trans h10_sp
      have hev8 : (e.mkEvent g8 s8).accesses = [] := by rw [hmk]; simp [mkEv, g8, dataAccesses]
      have hev9 : (e.mkEvent g9 s9).accesses = [] := by rw [hmk]; simp [mkEv, g9, dataAccesses]
      have hev10 : (e.mkEvent g10 s10).accesses = [] := by rw [hmk]; simp [mkEv, g10, dataAccesses]
      by_cases hc3 : 2 * consolidationChurnAt m a < 2 ^ 64
      · have hcf10_f : s10.pstate.c = false := by rw [h10_c]; exact decide_eq_false (by omega)
        have h11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
          rw [h11_pc0, ite_eq_right (by simp [hcf10_f]), h10_pc]; exact pc_step4 e.base 10 11 rfl (by decide)
        have h11_x7_nat : (s11.readReg64 (.gpr 7#5)).toNat = 2 * consolidationChurnAt m a := by
          rw [h11_regs, h10_x7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc3, Nat.mod_eq_of_lt hc3]
        have h11_x3_nat : (s11.readReg64 (.gpr 3#5)).toNat = 3 * churnGloasAt m a := by rw [h11_regs, h10_x3_nat]
        -- Step 11: g11 (adds x7, x7, x3)
        have hf11 : e.prog.fetchMem s11.mem s11.pc = some g11 := by
          rw [← dec_w1_11, h11_pc, h11_mem, hprog]
          exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨11, by decide⟩
        obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Arm64.State, s12 = e.prog.evalInst g11 s11 := ⟨_, rfl⟩
        have hst11 := step_adds_lsl0 e.prog 7#5 7#5 3#5 s11 (by decide)
        rw [← hs12_eq] at hst11
        obtain ⟨h12_pc0, h12_mem0, h12_run0, h12_sp0, h12_c0, h12_x7_0, h12_regs⟩ := hst11
        have h12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [h12_pc0, h11_pc]; exact pc_step4 e.base 11 12 rfl (by decide)
        have h12_mem : s12.mem = s0.mem := h12_mem0.trans h11_mem
        have h12_run : s12.status = .Running := h12_run0.trans h11_run
        have h12_sp : s12.sp = s0.sp := h12_sp0.trans h11_sp
        have h12_c : s12.pstate.c = decide (2 ^ 64 ≤ 2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
          rw [h12_c0, h11_x7_nat, h11_x3_nat]
        have h12_x7 : s12.readReg64 (.gpr 7#5) = BitVec.ofNat 64 ((2 * consolidationChurnAt m a + 3 * churnGloasAt m a) % 2 ^ 64) := by
          rw [h12_x7_0]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, h11_x7_nat, h11_x3_nat, BitVec.toNat_ofNat]; simp
        have h12_x0 : s12.readReg64 (.gpr 0#5) = addr a.config := by rw [h12_regs 0#5 (by decide), h11_regs, h10_x0]
        have h12_x1 : s12.readReg64 (.gpr 1#5) = addr a.out := by rw [h12_regs 1#5 (by decide), h11_regs, h10_x1]
        have h12_x6_nat : (s12.readReg64 (.gpr 6#5)).toNat = (3 * churnGloasAt m a) * consolidationChurnAt m a := by
          rw [h12_regs 6#5 (by decide), h11_regs, h10_x6_nat]
        have h12_keep : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 3#5 → k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 → k ≠ 7#5 →
            s12.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
          intro k hk0 hk3 hk4 hk5 hk6 hk7; rw [h12_regs k hk7, h11_regs, h10_keep k hk0 hk3 hk4 hk5 hk6 hk7]
        -- Step 12: g12 (b.hs +0x24 -> word 21)
        have hf12 : e.prog.fetchMem s12.mem s12.pc = some g12 := by
          rw [← dec_w1_12, h12_pc, h12_mem, hprog]
          exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨12, by decide⟩
        obtain ⟨s13, hs13_eq⟩ : ∃ s13 : Arm64.State, s13 = e.prog.evalInst g12 s12 := ⟨_, rfl⟩
        have hst12 := step_bcs e.prog 0x24#64 s12
        rw [← hs13_eq] at hst12
        obtain ⟨h13_pc0, h13_mem0, h13_run0, h13_sp0, _, h13_regs⟩ := hst12
        have h13_mem : s13.mem = s0.mem := h13_mem0.trans h12_mem
        have h13_run : s13.status = .Running := h13_run0.trans h12_run
        have h13_sp : s13.sp = s0.sp := h13_sp0.trans h12_sp
        have hev11 : (e.mkEvent g11 s11).accesses = [] := by rw [hmk]; simp [mkEv, g11, dataAccesses]
        have hev12 : (e.mkEvent g12 s12).accesses = [] := by rw [hmk]; simp [mkEv, g12, dataAccesses]
        by_cases hc4 : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a < 2 ^ 64
        · have hcf12_f : s12.pstate.c = false := by rw [h12_c]; exact decide_eq_false (by omega)
          have h13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
            rw [h13_pc0, ite_eq_right (by simp [hcf12_f]), h12_pc]; exact pc_step4 e.base 12 13 rfl (by decide)
          have h13_x7 : s13.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
            rw [h13_regs, h12_x7, Nat.mod_eq_of_lt hc4]
          have h13_x7_nat : (s13.readReg64 (.gpr 7#5)).toNat = 2 * consolidationChurnAt m a + 3 * churnGloasAt m a := by
            rw [h13_x7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc4]
          -- Step 13: g13 (cbz x7, +0x20 -> word 21)
          have hf13 : e.prog.fetchMem s13.mem s13.pc = some g13 := by
            rw [← dec_w1_13, h13_pc, h13_mem, hprog]
            exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨13, by decide⟩
          obtain ⟨s14, hs14_eq⟩ : ∃ s14 : Arm64.State, s14 = e.prog.evalInst g13 s13 := ⟨_, rfl⟩
          have hst13 := step_cbz e.prog 7#5 0x20#64 s13
          rw [← hs14_eq] at hst13
          obtain ⟨h14_pc0, h14_mem0, h14_run0, h14_sp0, _, h14_regs⟩ := hst13
          have h14_mem : s14.mem = s0.mem := h14_mem0.trans h13_mem
          have h14_run : s14.status = .Running := h14_run0.trans h13_run
          have h14_sp : s14.sp = s0.sp := h14_sp0.trans h13_sp
          have hev13 : (e.mkEvent g13 s13).accesses = [] := by rw [hmk]; simp [mkEv, g13, dataAccesses]
          by_cases hc5 : 2 * consolidationChurnAt m a + 3 * churnGloasAt m a = 0
          · have hz13 : s13.readReg64 (.gpr 7#5) = 0#64 := by rw [h13_x7, hc5]
            have h14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
              rw [h14_pc0, ite_eq_left (by simp [hz13]), h13_pc]; exact pc_jump e.base 13 21 0x20#64 rfl (by decide) (by decide)
            have hload14 : e.prog.CodeLoaded s14.mem := by rw [h14_mem]; exact hload
            have hret14 : s14.readReg64 (.gpr 30#5) = ret e := by rw [h14_regs, h13_regs, h12_keep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
            obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
              eval_ret_tail e s14 words1 4#16 21 22 (by decide) (by decide) rfl (by decide) dec_w1_21 dec_w1_22 hprog hmk hload14 h14_run h14_pc h14_sp hret14
            let evs := [e.mkEvent g0 s0, e.mkEvent g1 s1, e.mkEvent g2 s2, e.mkEvent g3 s3, e.mkEvent g4 s4,
              e.mkEvent g5 s5, e.mkEvent g6 s6, e.mkEvent g7 s7, e.mkEvent g8 s8, e.mkEvent g9 s9,
              e.mkEvent g10 s10, e.mkEvent g11 s11, e.mkEvent g12 s12, e.mkEvent g13 s13] ++ evs_t
            have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
              refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
              refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
              refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
              refine dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq ?_
              refine dwalk_flat_step_eq h4_run hf4 rfl rfl hs5_eq ?_
              refine dwalk_flat_step_eq h5_run hf5 rfl rfl hs6_eq ?_
              refine dwalk_flat_step_eq h6_run hf6 rfl rfl hs7_eq ?_
              refine dwalk_flat_step_eq h7_run hf7 rfl rfl hs8_eq ?_
              refine dwalk_flat_step_eq h8_run hf8 rfl rfl hs9_eq ?_
              refine dwalk_flat_step_eq h9_run hf9 rfl rfl hs10_eq ?_
              refine dwalk_flat_step_eq h10_run hf10 rfl rfl hs11_eq ?_
              refine dwalk_flat_step_eq h11_run hf11 rfl rfl hs12_eq ?_
              refine dwalk_flat_step_eq h12_run hf12 rfl rfl hs13_eq ?_
              exact dwalk_flat_step_eq h13_run hf13 rfl rfl hs14_eq hdw_t
            have hflat_lit : evs.flatMap Event.accesses =
                [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩,
              ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩] := by
              simp [evs, hfl_t, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13]
            have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
              rw [hflat_lit]; simp [expectedAccesses, hfk, hc5]
            have hlen : evs.length = expectedSteps m a := by
              dsimp only [evs, expectedSteps]; rw [hfk]; simp [hlen_t, hc1, hc2, hc3, hc5]
            have hcalls : calls e evs = [] := by
              apply calls_eq_nil_of_all; intro ev hev
              simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · rw [hmk]; rfl
              · exact hcall_t ev h
            have hstk : stackUse e evs = 0 := by
              apply stackUse_eq_zero_of_sp; intro ev hev
              simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
              · rw [hmk]; rfl
              · rw [hmk]; exact h1_sp
              · rw [hmk]; exact h2_sp
              · rw [hmk]; exact h3_sp
              · rw [hmk]; exact h4_sp
              · rw [hmk]; exact h5_sp
              · rw [hmk]; exact h6_sp
              · rw [hmk]; exact h7_sp
              · rw [hmk]; exact h8_sp
              · rw [hmk]; exact h9_sp
              · rw [hmk]; exact h10_sp
              · rw [hmk]; exact h11_sp
              · rw [hmk]; exact h12_sp
              · rw [hmk]; exact h13_sp
              · exact hsp_t ev h
            have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2, hc3, hc5]
            refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
                rw [result_iff_specVal, hspec_ov]; dsimp only [project, argReg]; rw [hf_x0]; decide
              · intro p hp; dsimp only [project] at hp
                simp [dataBytes, hflat_lit] at hp
              · intro p hp; dsimp only [project] at hp
                simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
                  beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.mem_append] at hp
                rcases hp.1 with h1 | h2
                · exact Or.inl (hin_E p h1)
                · exact Or.inl (hin_C p h2)
              · intro p _ _ _; dsimp only [project]; rw [hf_mem, h14_mem]; exact hadm.memory p
              · intro _ p _; dsimp only [project]; rw [hf_mem, h14_mem]; exact hadm.memory p
              · intro _; rfl
              · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
              · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
              · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hc1, hc2, hc3, hc5]
              · rfl
            · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
              · intro k hk1 hk2
                have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
                have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
                have hk4' : BitVec.ofNat 5 k ≠ 4#5 := reg_ne_of_cs k 4 hk1 hk2 (by omega)
                have hk5' : BitVec.ofNat 5 k ≠ 5#5 := reg_ne_of_cs k 5 hk1 hk2 (by omega)
                have hk6' : BitVec.ofNat 5 k ≠ 6#5 := reg_ne_of_cs k 6 hk1 hk2 (by omega)
                have hk7' : BitVec.ofNat 5 k ≠ 7#5 := reg_ne_of_cs k 7 hk1 hk2 (by omega)
                dsimp only [argReg]; rw [hf_keep _ hk0', h14_regs, h13_regs, h12_keep _ hk0' hk3' hk4' hk5' hk6' hk7']
              · dsimp only [argReg]; rw [hf_keep _ (by decide), h14_regs, h13_regs, h12_keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          · -- hc5 : 2*C + 3*E ≠ 0
            have hne13 : s13.readReg64 (.gpr 7#5) ≠ 0#64 := by
              rw [h13_x7]; intro heq
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc4] at this
              exact hc5 this
            have h14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
              rw [h14_pc0, ite_eq_right (by simp [hne13]), h13_pc]; exact pc_step4 e.base 13 14 rfl (by decide)
            have h14_x7_nz : s14.readReg64 (.gpr 7#5) ≠ 0#64 := by rw [h14_regs]; exact hne13
            have h14_x7_nat : (s14.readReg64 (.gpr 7#5)).toNat = 2 * consolidationChurnAt m a + 3 * churnGloasAt m a := by
              rw [h14_regs, h13_x7_nat]
            have h14_x6_nat : (s14.readReg64 (.gpr 6#5)).toNat = (3 * churnGloasAt m a) * consolidationChurnAt m a := by
              rw [h14_regs, h13_regs, h12_x6_nat]
            -- Step 14: g14 (udiv x6, x6, x7)
            have hf14 : e.prog.fetchMem s14.mem s14.pc = some g14 := by
              rw [← dec_w1_14, h14_pc, h14_mem, hprog]
              exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨14, by decide⟩
            obtain ⟨s15, hs15_eq⟩ : ∃ s15 : Arm64.State, s15 = e.prog.evalInst g14 s14 := ⟨_, rfl⟩
            have hst14 := step_udiv e.prog 6#5 6#5 7#5 s14 (by decide) h14_x7_nz
            rw [← hs15_eq] at hst14
            obtain ⟨h15_pc0, h15_mem0, h15_run0, h15_sp0, _, h15_x6_0, h15_regs⟩ := hst14
            have h15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 15) := by rw [h15_pc0, h14_pc]; exact pc_step4 e.base 14 15 rfl (by decide)
            have h15_mem : s15.mem = s0.mem := h15_mem0.trans h14_mem
            have h15_run : s15.status = .Running := h15_run0.trans h14_run
            have h15_sp : s15.sp = s0.sp := h15_sp0.trans h14_sp
            have hq_lt : ((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc2
            have h15_x6_nat : (s15.readReg64 (.gpr 6#5)).toNat =
                ((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
              rw [h15_x6_0, h14_x6_nat, h14_x7_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]
            have h15_x0 : s15.readReg64 (.gpr 0#5) = addr a.config := by
              rw [h15_regs 0#5 (by decide), h14_regs, h13_regs, h12_x0]
            have h15_x1 : s15.readReg64 (.gpr 1#5) = addr a.out := by
              rw [h15_regs 1#5 (by decide), h14_regs, h13_regs, h12_x1]
            -- Step 15: g15 (ldr x2, [x0, #0x80])
            have hf15 : e.prog.fetchMem s15.mem s15.pc = some g15 := by
              rw [← dec_w1_15, h15_pc, h15_mem, hprog]
              exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨15, by decide⟩
            obtain ⟨s16, hs16_eq⟩ : ∃ s16 : Arm64.State, s16 = e.prog.evalInst g15 s15 := ⟨_, rfl⟩
            have hst15 := step_ldr e.prog 2#5 0#5 0x80#64 (addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY)) s15 (by decide)
              (by rw [h15_x0, hadd_D]) (by rw [h15_mem]; exact hcanR_D)
            rw [← hs16_eq] at hst15
            obtain ⟨h16_pc0, h16_mem0, h16_run0, h16_sp0, _, h16_x2_0, h16_regs⟩ := hst15
            have h16_pc : s16.pc = e.base + BitVec.ofNat 64 (4 * 16) := by rw [h16_pc0, h15_pc]; exact pc_step4 e.base 15 16 rfl (by decide)
            have h16_mem : s16.mem = s0.mem := h16_mem0.trans h15_mem
            have h16_run : s16.status = .Running := h16_run0.trans h15_run
            have h16_sp : s16.sp = s0.sp := h16_sp0.trans h15_sp
            have h16_x2_nat : (s16.readReg64 (.gpr 2#5)).toNat = delayAt m a := by rw [h16_x2_0, h15_mem, hD_nat]
            have h16_x6_nat : (s16.readReg64 (.gpr 6#5)).toNat =
                ((3 * churnGloasAt m a) * consolidationChurnAt m a) /
                  (2 * consolidationChurnAt m a + 3 * churnGloasAt m a) := by
              rw [h16_regs 6#5 (by decide), h15_x6_nat]
            have h16_x1 : s16.readReg64 (.gpr 1#5) = addr a.out := by rw [h16_regs 1#5 (by decide), h15_x1]
            -- Step 16: g16 (adds x2, x2, x6, lsr #1)
            have hf16 : e.prog.fetchMem s16.mem s16.pc = some g16 := by
              rw [← dec_w1_16, h16_pc, h16_mem, hprog]
              exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨16, by decide⟩
            obtain ⟨s17, hs17_eq⟩ : ∃ s17 : Arm64.State, s17 = e.prog.evalInst g16 s16 := ⟨_, rfl⟩
            have hst16 := step_adds_lsr1 e.prog 2#5 2#5 6#5 s16 (by decide)
            rw [← hs17_eq] at hst16
            obtain ⟨h17_pc0, h17_mem0, h17_run0, h17_sp0, h17_c0, h17_x2_0, h17_regs⟩ := hst16
            have h17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * 17) := by rw [h17_pc0, h16_pc]; exact pc_step4 e.base 16 17 rfl (by decide)
            have h17_mem : s17.mem = s0.mem := h17_mem0.trans h16_mem
            have h17_run : s17.status = .Running := h17_run0.trans h16_run
            have h17_sp : s17.sp = s0.sp := h17_sp0.trans h16_sp
            let q := ((3 * churnGloasAt m a) * consolidationChurnAt m a) /
              (2 * consolidationChurnAt m a + 3 * churnGloasAt m a)
            have h17_c : s17.pstate.c = decide (2 ^ 64 ≤ delayAt m a + q / 2) := by
              rw [h17_c0, h16_x2_nat, h16_x6_nat]
            have h17_x2 : s17.readReg64 (.gpr 2#5) = BitVec.ofNat 64 ((delayAt m a + q / 2) % 2 ^ 64) := by
              dsimp only [q]; rw [h17_x2_0]; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, shift64_lsr1_toNat, h16_x2_nat, h16_x6_nat, BitVec.toNat_ofNat]; simp
            have h17_x1 : s17.readReg64 (.gpr 1#5) = addr a.out := by rw [h17_regs 1#5 (by decide), h16_x1]
            have h17_keep : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 2#5 → k ≠ 3#5 → k ≠ 4#5 → k ≠ 5#5 → k ≠ 6#5 → k ≠ 7#5 →
                s17.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
              intro k hk0 hk2 hk3 hk4 hk5 hk6 hk7
              rw [h17_regs k hk2, h16_regs k hk2, h15_regs k hk6, h14_regs, h13_regs, h12_keep k hk0 hk3 hk4 hk5 hk6 hk7]
            -- Step 17: g17 (b.hs +0x10 -> word 21)
            have hf17 : e.prog.fetchMem s17.mem s17.pc = some g17 := by
              rw [← dec_w1_17, h17_pc, h17_mem, hprog]
              exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨17, by decide⟩
            obtain ⟨s18, hs18_eq⟩ : ∃ s18 : Arm64.State, s18 = e.prog.evalInst g17 s17 := ⟨_, rfl⟩
            have hst17 := step_bcs e.prog 0x10#64 s17
            rw [← hs18_eq] at hst17
            obtain ⟨h18_pc0, h18_mem0, h18_run0, h18_sp0, _, h18_regs⟩ := hst17
            have h18_mem : s18.mem = s0.mem := h18_mem0.trans h17_mem
            have h18_run : s18.status = .Running := h18_run0.trans h17_run
            have h18_sp : s18.sp = s0.sp := h18_sp0.trans h17_sp
            have hev14 : (e.mkEvent g14 s14).accesses = [] := by rw [hmk]; simp [mkEv, g14, dataAccesses]
            have hev15 : (e.mkEvent g15 s15).accesses = [⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩] := by
              rw [hmk]; simp [mkEv, g15, dataAccesses, evalAddrMode, h15_x0, hadd_D]
            have hev16 : (e.mkEvent g16 s16).accesses = [] := by rw [hmk]; simp [mkEv, g16, dataAccesses]
            have hev17 : (e.mkEvent g17 s17).accesses = [] := by rw [hmk]; simp [mkEv, g17, dataAccesses]
            have hret18 : s18.readReg64 (.gpr 30#5) = ret e := by
              rw [h18_regs, h17_keep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
            by_cases hc6 : delayAt m a + q / 2 < 2 ^ 64
            · dsimp only [q] at hc6
              have hcf17_f : s17.pstate.c = false := by rw [h17_c]; exact decide_eq_false (by omega)
              have h18_pc : s18.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
                rw [h18_pc0, ite_eq_right (by simp [hcf17_f]), h17_pc]; exact pc_step4 e.base 17 18 rfl (by decide)
              have h18_x2 : s18.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (delayAt m a + q / 2) := by
                rw [h18_regs, h17_x2, Nat.mod_eq_of_lt hc6]
              have h18_x1 : s18.readReg64 (.gpr 1#5) = addr a.out := by rw [h18_regs, h17_x1]
              -- Step 18: g18 (str x2, [x1])
              have hf18 : e.prog.fetchMem s18.mem s18.pc = some g18 := by
                rw [← dec_w1_18, h18_pc, h18_mem, hprog]
                exact fetch_word_at e.base words1 s0.mem (by rw [← hprog]; exact hload) ⟨18, by decide⟩
              obtain ⟨s19, hs19_eq⟩ : ∃ s19 : Arm64.State, s19 = e.prog.evalInst g18 s18 := ⟨_, rfl⟩
              have hst18 := step_str e.prog 2#5 1#5 s18 (addr a.out) (BitVec.ofNat 64 (delayAt m a + q / 2)) h18_x1 h18_x2 (by rw [h18_mem]; exact hcanW_o)
              rw [← hs19_eq] at hst18
              obtain ⟨h19_pc0, h19_mem0, h19_run0, h19_sp0, _, h19_regs⟩ := hst18
              have h19_pc : s19.pc = e.base + BitVec.ofNat 64 (4 * 19) := by rw [h19_pc0, h18_pc]; exact pc_step4 e.base 18 19 rfl (by decide)
              have h19_mem : s19.mem = s0.mem.write64 (addr a.out) (BitVec.ofNat 64 (delayAt m a + q / 2)) := by rw [h19_mem0, h18_mem]
              have h19_run : s19.status = .Running := h19_run0.trans h18_run
              have h19_sp : s19.sp = s0.sp := h19_sp0.trans h18_sp
              have hload19 : e.prog.CodeLoaded s19.mem := by
                rw [h19_mem]; exact codeLoaded_write64 e words1 a.out _ hprog htb hload hout_fit hadm.dataApart
              have hret19 : s19.readReg64 (.gpr 30#5) = ret e := by rw [h19_regs, hret18]
              obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
                eval_ret_tail e s19 words1 0#16 19 20 (by decide) (by decide) rfl (by decide) dec_w1_19 dec_w1_20 hprog hmk hload19 h19_run h19_pc h19_sp hret19
              let evs := [e.mkEvent g0 s0, e.mkEvent g1 s1, e.mkEvent g2 s2, e.mkEvent g3 s3, e.mkEvent g4 s4,
                e.mkEvent g5 s5, e.mkEvent g6 s6, e.mkEvent g7 s7, e.mkEvent g8 s8, e.mkEvent g9 s9,
                e.mkEvent g10 s10, e.mkEvent g11 s11, e.mkEvent g12 s12, e.mkEvent g13 s13,
                e.mkEvent g14 s14, e.mkEvent g15 s15, e.mkEvent g16 s16, e.mkEvent g17 s17, e.mkEvent g18 s18] ++ evs_t
              have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
                refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
                refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
                refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
                refine dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq ?_
                refine dwalk_flat_step_eq h4_run hf4 rfl rfl hs5_eq ?_
                refine dwalk_flat_step_eq h5_run hf5 rfl rfl hs6_eq ?_
                refine dwalk_flat_step_eq h6_run hf6 rfl rfl hs7_eq ?_
                refine dwalk_flat_step_eq h7_run hf7 rfl rfl hs8_eq ?_
                refine dwalk_flat_step_eq h8_run hf8 rfl rfl hs9_eq ?_
                refine dwalk_flat_step_eq h9_run hf9 rfl rfl hs10_eq ?_
                refine dwalk_flat_step_eq h10_run hf10 rfl rfl hs11_eq ?_
                refine dwalk_flat_step_eq h11_run hf11 rfl rfl hs12_eq ?_
                refine dwalk_flat_step_eq h12_run hf12 rfl rfl hs13_eq ?_
                refine dwalk_flat_step_eq h13_run hf13 rfl rfl hs14_eq ?_
                refine dwalk_flat_step_eq h14_run hf14 rfl rfl hs15_eq ?_
                refine dwalk_flat_step_eq h15_run hf15 rfl rfl hs16_eq ?_
                refine dwalk_flat_step_eq h16_run hf16 rfl rfl hs17_eq ?_
                refine dwalk_flat_step_eq h17_run hf17 rfl rfl hs18_eq ?_
                exact dwalk_flat_step_eq h18_run hf18 rfl rfl hs19_eq hdw_t
              have hev18 : (e.mkEvent g18 s18).accesses = [⟨true, addr a.out, 8⟩] := by
                rw [hmk]; simp [mkEv, g18, dataAccesses, evalAddrMode, h18_x1]
              have hflat_lit : evs.flatMap Event.accesses =
                  [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩,
                  ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩,
                  ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩,
                  ⟨true, addr a.out, 8⟩] := by
                simp [evs, hfl_t, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15, hev16, hev17, hev18]
              have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
                rw [hflat_lit]; simp [expectedAccesses, hfk, hc1, hc2, hc3, hc4, hc6]; omega
              have hlen : evs.length = expectedSteps m a := by
                dsimp only [evs, expectedSteps]; rw [hfk]; simp [hlen_t, hc1, hc2, hc3, hc4, hc6]; omega
              have hcalls : calls e evs = [] := by
                apply calls_eq_nil_of_all; intro ev hev
                simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
                rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · exact hcall_t ev h
              have hstk : stackUse e evs = 0 := by
                apply stackUse_eq_zero_of_sp; intro ev hev
                simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
                rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
                · rw [hmk]; rfl
                · rw [hmk]; exact h1_sp
                · rw [hmk]; exact h2_sp
                · rw [hmk]; exact h3_sp
                · rw [hmk]; exact h4_sp
                · rw [hmk]; exact h5_sp
                · rw [hmk]; exact h6_sp
                · rw [hmk]; exact h7_sp
                · rw [hmk]; exact h8_sp
                · rw [hmk]; exact h9_sp
                · rw [hmk]; exact h10_sp
                · rw [hmk]; exact h11_sp
                · rw [hmk]; exact h12_sp
                · rw [hmk]; exact h13_sp
                · rw [hmk]; exact h14_sp
                · rw [hmk]; exact h15_sp
                · rw [hmk]; exact h16_sp
                · rw [hmk]; exact h17_sp
                · rw [hmk]; exact h18_sp
                · exact hsp_t ev h
              have hspec_ok : specVal m a = some (delayAt m a + q / 2) := by
                simp [specVal, hfk, gloasSpec, hc1, hc2, hc3, hc4, q, hc6]; omega
              refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
                  rw [result_iff_specVal, hspec_ok]; dsimp only [project]
                  refine ⟨?_, ?_⟩
                  · dsimp only [argReg]; rw [hf_x0]; rfl
                  · rw [hf_mem, h19_mem]; exact holdsU64_write64 s0.mem m a.out _ hadm.memory hout_fit hc6
                · intro p hp; dsimp only [project] at hp
                  simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
                    show (false == true) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
                  exact Or.inl (hin_o p hp.1)
                · intro p hp; dsimp only [project] at hp
                  simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
                    show (true == false) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hp
                  rcases hp.1 with h1 | h2 | h3
                  · exact Or.inl (hin_E p h1)
                  · exact Or.inl (hin_C p h2)
                  · exact Or.inl (hin_D p h3)
                · intro p hnw _ _; dsimp only [project]; rw [hf_mem, h19_mem]
                  exact unchanged_write64 s0.mem m a.out _ hadm.memory hout_fit p hnw
                · intro hne; exfalso; apply hne; dsimp only [project, argReg]; rw [hf_x0]; rfl
                · intro _; rfl
                · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
                · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
                · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hc1, hc2, hc3, hc4, hc6]; split <;> first | (exfalso; omega) | omega
                · rfl
              · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
                · intro k hk1 hk2
                  have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
                  have hk2' : BitVec.ofNat 5 k ≠ 2#5 := reg_ne_of_cs k 2 hk1 hk2 (by omega)
                  have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
                  have hk4' : BitVec.ofNat 5 k ≠ 4#5 := reg_ne_of_cs k 4 hk1 hk2 (by omega)
                  have hk5' : BitVec.ofNat 5 k ≠ 5#5 := reg_ne_of_cs k 5 hk1 hk2 (by omega)
                  have hk6' : BitVec.ofNat 5 k ≠ 6#5 := reg_ne_of_cs k 6 hk1 hk2 (by omega)
                  have hk7' : BitVec.ofNat 5 k ≠ 7#5 := reg_ne_of_cs k 7 hk1 hk2 (by omega)
                  dsimp only [argReg]; rw [hf_keep _ hk0', h19_regs, h18_regs, h17_keep _ hk0' hk2' hk3' hk4' hk5' hk6' hk7']
                · dsimp only [argReg]; rw [hf_keep _ (by decide), h19_regs, h18_regs, h17_keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            · -- hc6 false: b.hs +0x10 taken -> word 21
              dsimp only [q] at hc6
              have hcf17_t : s17.pstate.c = true := by rw [h17_c]; exact decide_eq_true (by omega)
              have h18_pc : s18.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
                rw [h18_pc0, ite_eq_left (by simp [hcf17_t]), h17_pc]; exact pc_jump e.base 17 21 0x10#64 rfl (by decide) (by decide)
              have hload18 : e.prog.CodeLoaded s18.mem := by rw [h18_mem]; exact hload
              obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
                eval_ret_tail e s18 words1 4#16 21 22 (by decide) (by decide) rfl (by decide) dec_w1_21 dec_w1_22 hprog hmk hload18 h18_run h18_pc h18_sp hret18
              let evs := [e.mkEvent g0 s0, e.mkEvent g1 s1, e.mkEvent g2 s2, e.mkEvent g3 s3, e.mkEvent g4 s4,
                e.mkEvent g5 s5, e.mkEvent g6 s6, e.mkEvent g7 s7, e.mkEvent g8 s8, e.mkEvent g9 s9,
                e.mkEvent g10 s10, e.mkEvent g11 s11, e.mkEvent g12 s12, e.mkEvent g13 s13,
                e.mkEvent g14 s14, e.mkEvent g15 s15, e.mkEvent g16 s16, e.mkEvent g17 s17] ++ evs_t
              have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
                refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
                refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
                refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
                refine dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq ?_
                refine dwalk_flat_step_eq h4_run hf4 rfl rfl hs5_eq ?_
                refine dwalk_flat_step_eq h5_run hf5 rfl rfl hs6_eq ?_
                refine dwalk_flat_step_eq h6_run hf6 rfl rfl hs7_eq ?_
                refine dwalk_flat_step_eq h7_run hf7 rfl rfl hs8_eq ?_
                refine dwalk_flat_step_eq h8_run hf8 rfl rfl hs9_eq ?_
                refine dwalk_flat_step_eq h9_run hf9 rfl rfl hs10_eq ?_
                refine dwalk_flat_step_eq h10_run hf10 rfl rfl hs11_eq ?_
                refine dwalk_flat_step_eq h11_run hf11 rfl rfl hs12_eq ?_
                refine dwalk_flat_step_eq h12_run hf12 rfl rfl hs13_eq ?_
                refine dwalk_flat_step_eq h13_run hf13 rfl rfl hs14_eq ?_
                refine dwalk_flat_step_eq h14_run hf14 rfl rfl hs15_eq ?_
                refine dwalk_flat_step_eq h15_run hf15 rfl rfl hs16_eq ?_
                refine dwalk_flat_step_eq h16_run hf16 rfl rfl hs17_eq ?_
                exact dwalk_flat_step_eq h17_run hf17 rfl rfl hs18_eq hdw_t
              have hflat_lit : evs.flatMap Event.accesses =
                  [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩,
                  ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩,
                  ⟨false, addr (a.config + CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY), 8⟩] := by
                simp [evs, hfl_t, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15, hev16, hev17]
              have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
                rw [hflat_lit]; simp [expectedAccesses, hfk, hc1, hc2, hc3, hc4, hc6]; omega
              have hlen : evs.length = expectedSteps m a := by
                dsimp only [evs, expectedSteps]; rw [hfk]; simp [hlen_t, hc1, hc2, hc3, hc4, hc6]; omega
              have hcalls : calls e evs = [] := by
                apply calls_eq_nil_of_all; intro ev hev
                simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
                rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · rw [hmk]; rfl
                · exact hcall_t ev h
              have hstk : stackUse e evs = 0 := by
                apply stackUse_eq_zero_of_sp; intro ev hev
                simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
                rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
                · rw [hmk]; rfl
                · rw [hmk]; exact h1_sp
                · rw [hmk]; exact h2_sp
                · rw [hmk]; exact h3_sp
                · rw [hmk]; exact h4_sp
                · rw [hmk]; exact h5_sp
                · rw [hmk]; exact h6_sp
                · rw [hmk]; exact h7_sp
                · rw [hmk]; exact h8_sp
                · rw [hmk]; exact h9_sp
                · rw [hmk]; exact h10_sp
                · rw [hmk]; exact h11_sp
                · rw [hmk]; exact h12_sp
                · rw [hmk]; exact h13_sp
                · rw [hmk]; exact h14_sp
                · rw [hmk]; exact h15_sp
                · rw [hmk]; exact h16_sp
                · rw [hmk]; exact h17_sp
                · exact hsp_t ev h
              have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2, hc3, hc4]; omega
              refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
                  rw [result_iff_specVal, hspec_ov]; dsimp only [project, argReg]; rw [hf_x0]; decide
                · intro p hp; dsimp only [project] at hp
                  simp [dataBytes, hflat_lit] at hp
                · intro p hp; dsimp only [project] at hp
                  simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
                    beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.mem_append] at hp
                  rcases hp.1 with h1 | h2 | h3
                  · exact Or.inl (hin_E p h1)
                  · exact Or.inl (hin_C p h2)
                  · exact Or.inl (hin_D p h3)
                · intro p _ _ _; dsimp only [project]; rw [hf_mem, h18_mem]; exact hadm.memory p
                · intro _ p _; dsimp only [project]; rw [hf_mem, h18_mem]; exact hadm.memory p
                · intro _; rfl
                · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
                · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
                · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hc1, hc2, hc3, hc4, hc6]; split <;> first | (exfalso; omega) | omega
                · rfl
              · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
                · intro k hk1 hk2
                  have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
                  have hk2' : BitVec.ofNat 5 k ≠ 2#5 := reg_ne_of_cs k 2 hk1 hk2 (by omega)
                  have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
                  have hk4' : BitVec.ofNat 5 k ≠ 4#5 := reg_ne_of_cs k 4 hk1 hk2 (by omega)
                  have hk5' : BitVec.ofNat 5 k ≠ 5#5 := reg_ne_of_cs k 5 hk1 hk2 (by omega)
                  have hk6' : BitVec.ofNat 5 k ≠ 6#5 := reg_ne_of_cs k 6 hk1 hk2 (by omega)
                  have hk7' : BitVec.ofNat 5 k ≠ 7#5 := reg_ne_of_cs k 7 hk1 hk2 (by omega)
                  dsimp only [argReg]; rw [hf_keep _ hk0', h18_regs, h17_keep _ hk0' hk2' hk3' hk4' hk5' hk6' hk7']
                · dsimp only [argReg]; rw [hf_keep _ (by decide), h18_regs, h17_keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        · -- hc4 false: g12 taken -> word 21
          have hcf12_t : s12.pstate.c = true := by rw [h12_c]; exact decide_eq_true (by omega)
          have h13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
            rw [h13_pc0, ite_eq_left (by simp [hcf12_t]), h12_pc]; exact pc_jump e.base 12 21 0x24#64 rfl (by decide) (by decide)
          have hload13 : e.prog.CodeLoaded s13.mem := by rw [h13_mem]; exact hload
          have hret13 : s13.readReg64 (.gpr 30#5) = ret e := by rw [h13_regs, h12_keep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
          obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
            eval_ret_tail e s13 words1 4#16 21 22 (by decide) (by decide) rfl (by decide) dec_w1_21 dec_w1_22 hprog hmk hload13 h13_run h13_pc h13_sp hret13
          let evs := [e.mkEvent g0 s0, e.mkEvent g1 s1, e.mkEvent g2 s2, e.mkEvent g3 s3, e.mkEvent g4 s4,
            e.mkEvent g5 s5, e.mkEvent g6 s6, e.mkEvent g7 s7, e.mkEvent g8 s8, e.mkEvent g9 s9,
            e.mkEvent g10 s10, e.mkEvent g11 s11, e.mkEvent g12 s12] ++ evs_t
          have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
            refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
            refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
            refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
            refine dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq ?_
            refine dwalk_flat_step_eq h4_run hf4 rfl rfl hs5_eq ?_
            refine dwalk_flat_step_eq h5_run hf5 rfl rfl hs6_eq ?_
            refine dwalk_flat_step_eq h6_run hf6 rfl rfl hs7_eq ?_
            refine dwalk_flat_step_eq h7_run hf7 rfl rfl hs8_eq ?_
            refine dwalk_flat_step_eq h8_run hf8 rfl rfl hs9_eq ?_
            refine dwalk_flat_step_eq h9_run hf9 rfl rfl hs10_eq ?_
            refine dwalk_flat_step_eq h10_run hf10 rfl rfl hs11_eq ?_
            refine dwalk_flat_step_eq h11_run hf11 rfl rfl hs12_eq ?_
            exact dwalk_flat_step_eq h12_run hf12 rfl rfl hs13_eq hdw_t
          have hflat_lit : evs.flatMap Event.accesses =
              [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩,
              ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩] := by
            simp [evs, hfl_t, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12]
          have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
            rw [hflat_lit]; simp [expectedAccesses, hfk, hc4]
          have hlen : evs.length = expectedSteps m a := by
            dsimp only [evs, expectedSteps]; rw [hfk]; simp [hlen_t, hc1, hc2, hc3, hc4]
          have hcalls : calls e evs = [] := by
            apply calls_eq_nil_of_all; intro ev hev
            simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · rw [hmk]; rfl
            · exact hcall_t ev h
          have hstk : stackUse e evs = 0 := by
            apply stackUse_eq_zero_of_sp; intro ev hev
            simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
            · rw [hmk]; rfl
            · rw [hmk]; exact h1_sp
            · rw [hmk]; exact h2_sp
            · rw [hmk]; exact h3_sp
            · rw [hmk]; exact h4_sp
            · rw [hmk]; exact h5_sp
            · rw [hmk]; exact h6_sp
            · rw [hmk]; exact h7_sp
            · rw [hmk]; exact h8_sp
            · rw [hmk]; exact h9_sp
            · rw [hmk]; exact h10_sp
            · rw [hmk]; exact h11_sp
            · rw [hmk]; exact h12_sp
            · exact hsp_t ev h
          have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2, hc3, hc4]
          refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
              rw [result_iff_specVal, hspec_ov]; dsimp only [project, argReg]; rw [hf_x0]; decide
            · intro p hp; dsimp only [project] at hp
              simp [dataBytes, hflat_lit] at hp
            · intro p hp; dsimp only [project] at hp
              simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
                beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_append] at hp
              rcases hp.1 with h1 | h2
              · exact Or.inl (hin_E p h1)
              · exact Or.inl (hin_C p h2)
            · intro p _ _ _; dsimp only [project]; rw [hf_mem, h13_mem]; exact hadm.memory p
            · intro _ p _; dsimp only [project]; rw [hf_mem, h13_mem]; exact hadm.memory p
            · intro _; rfl
            · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
            · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
            · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hc1, hc2, hc3, hc4]
            · rfl
          · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
            · intro k hk1 hk2
              have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
              have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
              have hk4' : BitVec.ofNat 5 k ≠ 4#5 := reg_ne_of_cs k 4 hk1 hk2 (by omega)
              have hk5' : BitVec.ofNat 5 k ≠ 5#5 := reg_ne_of_cs k 5 hk1 hk2 (by omega)
              have hk6' : BitVec.ofNat 5 k ≠ 6#5 := reg_ne_of_cs k 6 hk1 hk2 (by omega)
              have hk7' : BitVec.ofNat 5 k ≠ 7#5 := reg_ne_of_cs k 7 hk1 hk2 (by omega)
              dsimp only [argReg]; rw [hf_keep _ hk0', h13_regs, h12_keep _ hk0' hk3' hk4' hk5' hk6' hk7']
            · dsimp only [argReg]; rw [hf_keep _ (by decide), h13_regs, h12_keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      · -- hc3 false: g10 taken -> word 21
        have hcf10_t : s10.pstate.c = true := by rw [h10_c]; exact decide_eq_true (by omega)
        have h11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
          rw [h11_pc0, ite_eq_left (by simp [hcf10_t]), h10_pc]; exact pc_jump e.base 10 21 0x2c#64 rfl (by decide) (by decide)
        have hload11 : e.prog.CodeLoaded s11.mem := by rw [h11_mem]; exact hload
        have hret11 : s11.readReg64 (.gpr 30#5) = ret e := by rw [h11_regs, h10_keep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
        obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
          eval_ret_tail e s11 words1 4#16 21 22 (by decide) (by decide) rfl (by decide) dec_w1_21 dec_w1_22 hprog hmk hload11 h11_run h11_pc h11_sp hret11
        let evs := [e.mkEvent g0 s0, e.mkEvent g1 s1, e.mkEvent g2 s2, e.mkEvent g3 s3, e.mkEvent g4 s4,
          e.mkEvent g5 s5, e.mkEvent g6 s6, e.mkEvent g7 s7, e.mkEvent g8 s8, e.mkEvent g9 s9, e.mkEvent g10 s10] ++ evs_t
        have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
          refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
          refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
          refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
          refine dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq ?_
          refine dwalk_flat_step_eq h4_run hf4 rfl rfl hs5_eq ?_
          refine dwalk_flat_step_eq h5_run hf5 rfl rfl hs6_eq ?_
          refine dwalk_flat_step_eq h6_run hf6 rfl rfl hs7_eq ?_
          refine dwalk_flat_step_eq h7_run hf7 rfl rfl hs8_eq ?_
          refine dwalk_flat_step_eq h8_run hf8 rfl rfl hs9_eq ?_
          refine dwalk_flat_step_eq h9_run hf9 rfl rfl hs10_eq ?_
          exact dwalk_flat_step_eq h10_run hf10 rfl rfl hs11_eq hdw_t
        have hflat_lit : evs.flatMap Event.accesses =
            [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩,
              ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩] := by
          simp [evs, hfl_t, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10]
        have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
          rw [hflat_lit]; simp [expectedAccesses, hfk, hc3]
        have hlen : evs.length = expectedSteps m a := by
          dsimp only [evs, expectedSteps]; rw [hfk]; simp [hlen_t, hc1, hc2, hc3]
        have hcalls : calls e evs = [] := by
          apply calls_eq_nil_of_all; intro ev hev
          simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · rw [hmk]; rfl
          · exact hcall_t ev h
        have hstk : stackUse e evs = 0 := by
          apply stackUse_eq_zero_of_sp; intro ev hev
          simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
          · rw [hmk]; rfl
          · rw [hmk]; exact h1_sp
          · rw [hmk]; exact h2_sp
          · rw [hmk]; exact h3_sp
          · rw [hmk]; exact h4_sp
          · rw [hmk]; exact h5_sp
          · rw [hmk]; exact h6_sp
          · rw [hmk]; exact h7_sp
          · rw [hmk]; exact h8_sp
          · rw [hmk]; exact h9_sp
          · rw [hmk]; exact h10_sp
          · exact hsp_t ev h
        have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2, hc3]
        refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
            rw [result_iff_specVal, hspec_ov]; dsimp only [project, argReg]; rw [hf_x0]; decide
          · intro p hp; dsimp only [project] at hp
            simp [dataBytes, hflat_lit] at hp
          · intro p hp; dsimp only [project] at hp
            simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
              beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append] at hp
            rcases hp.1 with h1 | h2
            · exact Or.inl (hin_E p h1)
            · exact Or.inl (hin_C p h2)
          · intro p _ _ _; dsimp only [project]; rw [hf_mem, h11_mem]; exact hadm.memory p
          · intro _ p _; dsimp only [project]; rw [hf_mem, h11_mem]; exact hadm.memory p
          · intro _; rfl
          · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
          · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
          · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hc1, hc2, hc3]
          · rfl
        · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
          · intro k hk1 hk2
            have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
            have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
            have hk4' : BitVec.ofNat 5 k ≠ 4#5 := reg_ne_of_cs k 4 hk1 hk2 (by omega)
            have hk5' : BitVec.ofNat 5 k ≠ 5#5 := reg_ne_of_cs k 5 hk1 hk2 (by omega)
            have hk6' : BitVec.ofNat 5 k ≠ 6#5 := reg_ne_of_cs k 6 hk1 hk2 (by omega)
            have hk7' : BitVec.ofNat 5 k ≠ 7#5 := reg_ne_of_cs k 7 hk1 hk2 (by omega)
            dsimp only [argReg]; rw [hf_keep _ hk0', h11_regs, h10_keep _ hk0' hk3' hk4' hk5' hk6' hk7']
          · dsimp only [argReg]; rw [hf_keep _ (by decide), h11_regs, h10_keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · -- hc2 false: g7 taken -> word 21
      have hne7 : s7.readReg64 (.gpr 6#5) ≠ 0#64 := by rw [h7_x6]; intro heq; exact hc2 (hmul2_iff.mp heq)
      have h8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
        rw [h8_pc0, ite_eq_left (by simp [hne7]), h7_pc]; exact pc_jump e.base 7 21 0x38#64 rfl (by decide) (by decide)
      have hload8 : e.prog.CodeLoaded s8.mem := by rw [h8_mem]; exact hload
      have hret8 : s8.readReg64 (.gpr 30#5) = ret e := by rw [h8_regs, h7_keep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
      obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
        eval_ret_tail e s8 words1 4#16 21 22 (by decide) (by decide) rfl (by decide) dec_w1_21 dec_w1_22 hprog hmk hload8 h8_run h8_pc h8_sp hret8
      let evs := [e.mkEvent g0 s0, e.mkEvent g1 s1, e.mkEvent g2 s2, e.mkEvent g3 s3, e.mkEvent g4 s4,
        e.mkEvent g5 s5, e.mkEvent g6 s6, e.mkEvent g7 s7] ++ evs_t
      have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
        refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
        refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
        refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
        refine dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq ?_
        refine dwalk_flat_step_eq h4_run hf4 rfl rfl hs5_eq ?_
        refine dwalk_flat_step_eq h5_run hf5 rfl rfl hs6_eq ?_
        refine dwalk_flat_step_eq h6_run hf6 rfl rfl hs7_eq ?_
        exact dwalk_flat_step_eq h7_run hf7 rfl rfl hs8_eq hdw_t
      have hflat_lit : evs.flatMap Event.accesses =
          [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩,
              ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩] := by
        simp [evs, hfl_t, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
      have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
        rw [hflat_lit]; simp [expectedAccesses, hfk, hc2]
      have hlen : evs.length = expectedSteps m a := by
        dsimp only [evs, expectedSteps]; rw [hfk]; simp [hlen_t, hc1, hc2]
      have hcalls : calls e evs = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
        · rw [hmk]; rfl
        · rw [hmk]; rfl
        · rw [hmk]; rfl
        · rw [hmk]; rfl
        · rw [hmk]; rfl
        · rw [hmk]; rfl
        · rw [hmk]; rfl
        · rw [hmk]; rfl
        · exact hcall_t ev h
      have hstk : stackUse e evs = 0 := by
        apply stackUse_eq_zero_of_sp; intro ev hev
        simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h
        · rw [hmk]; rfl
        · rw [hmk]; exact h1_sp
        · rw [hmk]; exact h2_sp
        · rw [hmk]; exact h3_sp
        · rw [hmk]; exact h4_sp
        · rw [hmk]; exact h5_sp
        · rw [hmk]; exact h6_sp
        · rw [hmk]; exact h7_sp
        · exact hsp_t ev h
      have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1, hc2]
      refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
          rw [result_iff_specVal, hspec_ov]; dsimp only [project, argReg]; rw [hf_x0]; decide
        · intro p hp; dsimp only [project] at hp
          simp [dataBytes, hflat_lit] at hp
        · intro p hp; dsimp only [project] at hp
          simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
            beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append] at hp
          rcases hp.1 with h1 | h2
          · exact Or.inl (hin_E p h1)
          · exact Or.inl (hin_C p h2)
        · intro p _ _ _; dsimp only [project]; rw [hf_mem, h8_mem]; exact hadm.memory p
        · intro _ p _; dsimp only [project]; rw [hf_mem, h8_mem]; exact hadm.memory p
        · intro _; rfl
        · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
        · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
        · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hc1, hc2]
        · rfl
      · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
        · intro k hk1 hk2
          have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
          have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
          have hk4' : BitVec.ofNat 5 k ≠ 4#5 := reg_ne_of_cs k 4 hk1 hk2 (by omega)
          have hk5' : BitVec.ofNat 5 k ≠ 5#5 := reg_ne_of_cs k 5 hk1 hk2 (by omega)
          have hk6' : BitVec.ofNat 5 k ≠ 6#5 := reg_ne_of_cs k 6 hk1 hk2 (by omega)
          dsimp only [argReg]; rw [hf_keep _ hk0', h8_regs, h7_keep _ hk0' hk3' hk4' hk5' hk6']
        · dsimp only [argReg]; rw [hf_keep _ (by decide), h8_regs, h7_keep _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  · -- hc1 false: g4 taken -> word 21
    have hc1_m : ¬ churnGloasAt m a * 3 < 2 ^ 64 := by omega
    have hne4 : s4.readReg64 (.gpr 6#5) ≠ 0#64 := by rw [h4_x6]; intro heq; exact hc1_m (hmul1_iff.mp heq)
    have h5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
      rw [h5_pc0, ite_eq_left (by simp [hne4]), h4_pc]; exact pc_jump e.base 4 21 0x44#64 rfl (by decide) (by decide)
    have hload5 : e.prog.CodeLoaded s5.mem := by rw [h5_mem]; exact hload
    have hret5 : s5.readReg64 (.gpr 30#5) = ret e := by rw [h5_regs, h4_keep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
    obtain ⟨f, evs_t, hdw_t, hfl_t, hlen_t, hf_run, hf_pc, hf_sp, hf_mem, hf_x0, hf_keep, hsp_t, hcall_t⟩ :=
      eval_ret_tail e s5 words1 4#16 21 22 (by decide) (by decide) rfl (by decide) dec_w1_21 dec_w1_22 hprog hmk hload5 h5_run h5_pc h5_sp hret5
    let evs := [e.mkEvent g0 s0, e.mkEvent g1 s1, e.mkEvent g2 s2, e.mkEvent g3 s3, e.mkEvent g4 s4] ++ evs_t
    have hdw : DWalk e.prog e.mkEvent 0 s0 f evs := by
      refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq h1_run hf1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq h2_run hf2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq h3_run hf3 rfl rfl hs4_eq ?_
      exact dwalk_flat_step_eq h4_run hf4 rfl rfl hs5_eq hdw_t
    have hflat_lit : evs.flatMap Event.accesses =
        [⟨false, addr (a.config + CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS), 8⟩,
              ⟨false, addr (a.config + CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT), 8⟩] := by
      simp [evs, hfl_t, hev0, hev1, hev2, hev3, hev4]
    have hflat : evs.flatMap Event.accesses = expectedAccesses m a := by
      rw [hflat_lit]; simp [expectedAccesses, hfk, hc1]
    have hlen : evs.length = expectedSteps m a := by
      dsimp only [evs, expectedSteps]; rw [hfk]; simp [hlen_t, hc1]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | h
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · rw [hmk]; rfl
      · exact hcall_t ev h
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | h
      · rw [hmk]; rfl
      · rw [hmk]; exact h1_sp
      · rw [hmk]; exact h2_sp
      · rw [hmk]; exact h3_sp
      · rw [hmk]; exact h4_sp
      · exact hsp_t ev h
    have hspec_ov : specVal m a = none := by simp [specVal, hfk, gloasSpec, hc1]
    refine ⟨f, evs, hdw, hflat, hlen, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [spec, ComputeMinEpochsForBlockRequests.spec]
        rw [result_iff_specVal, hspec_ov]; dsimp only [project, argReg]; rw [hf_x0]; decide
      · intro p hp; dsimp only [project] at hp
        simp [dataBytes, hflat_lit] at hp
      · intro p hp; dsimp only [project] at hp
        simp only [dataBytes, hflat_lit, List.mem_filter, List.filter_cons, List.filter_nil,
          beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append] at hp
        rcases hp.1 with h1 | h2
        · exact Or.inl (hin_E p h1)
        · exact Or.inl (hin_C p h2)
      · intro p _ _ _; dsimp only [project]; rw [hf_mem, h5_mem]; exact hadm.memory p
      · intro _ p _; dsimp only [project]; rw [hf_mem, h5_mem]; exact hadm.memory p
      · intro _; rfl
      · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
      · dsimp only [project]; rw [hstk]; exact Nat.le_refl _
      · dsimp only [project, stepBound]; rw [hlen]; simp [expectedSteps, hfk, hc1]
      · rfl
    · refine ⟨hf_pc, hf_sp, ?_, ?_⟩
      · intro k hk1 hk2
        have hk0' : BitVec.ofNat 5 k ≠ 0#5 := reg_ne_of_cs k 0 hk1 hk2 (by omega)
        have hk3' : BitVec.ofNat 5 k ≠ 3#5 := reg_ne_of_cs k 3 hk1 hk2 (by omega)
        have hk4' : BitVec.ofNat 5 k ≠ 4#5 := reg_ne_of_cs k 4 hk1 hk2 (by omega)
        have hk5' : BitVec.ofNat 5 k ≠ 5#5 := reg_ne_of_cs k 5 hk1 hk2 (by omega)
        have hk6' : BitVec.ofNat 5 k ≠ 6#5 := reg_ne_of_cs k 6 hk1 hk2 (by omega)
        dsimp only [argReg]; rw [hf_keep _ hk0', h5_regs, h4_keep _ hk0' hk3' hk4' hk5' hk6']
      · dsimp only [argReg]; rw [hf_keep _ (by decide), h5_regs, h4_keep _ (by decide) (by decide) (by decide) (by decide) (by decide)]

/-! ## Top-Level Required Theorems -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : ForkMatch e a.fork) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = expectedAccesses m a ∧
      evs.length = expectedSteps m a ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  by_cases hfk : a.fork = .gloas
  · exact eval_gloas e m a hent hfk hadm hfmatch
  · exact eval_preGloas e m a hent hfk hadm hfmatch

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hfmatch⟩
  obtain ⟨f, evs, hdw, _, _, hguar, hret⟩ := eval_fn e m a hent hfix hadm hfmatch
  refine ⟨⟨f, project e f evs, evs, hdw, rfl⟩, ?_⟩
  intro f' r' ⟨evs', hdw', hr'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw' hdw
  rw [hr']
  exact ⟨hguar, hret⟩

private theorem readLE_congr (m₁ m₂ : Lantern.Reference.Memory) (a n : Nat)
    (h : ∀ j < n, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    readLE m₁ a n = readLE m₂ a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [readLE, byteAt]
    have h0 : m₁ (addr a) = m₂ (addr a) := by simpa using h 0 (by omega)
    rw [h0, ih (a + 1) (fun j hj => by rw [Nat.add_assoc]; exact h (1 + j) (by omega))]

private theorem u64At_eq_of_pubMem (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hcfg : Fits a.config CONFIG_SIZE)
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (off : Nat) (hoff : off + 8 ≤ CONFIG_SIZE) :
    u64At m₁ (a.config + off) = u64At m₂ (a.config + off) := by
  apply readLE_congr
  intro j hj
  apply hpub
  · change Within a.config CONFIG_SIZE (addr (a.config + off + j))
    unfold Within Lantern.Reference.addr
    have hfit : a.config + off + j < 2 ^ 64 := by unfold Fits CONFIG_SIZE at *; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; omega
  · intro hsec; exact absurd hsec (by simp [spec, ComputeMinEpochsForBlockRequests.spec])

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨⟨hfix₁, hadm₁⟩, hfmatch₁⟩ ⟨⟨hfix₂, hadm₂⟩, hfmatch₂⟩
    hsame hpubm ⟨evs₁, hdw₁, hr₁⟩ ⟨evs₂, hdw₂, hr₂⟩
  obtain ⟨f₁', evs₁', hdw₁', hflat₁, hlen₁, hg₁, _⟩ := eval_fn e₁ m₁ a hent₁ hfix₁ hadm₁ hfmatch₁
  obtain ⟨f₂', evs₂', hdw₂', hflat₂, hlen₂, hg₂, _⟩ := eval_fn e₂ m₂ a hent₂ hfix₂ hadm₂ hfmatch₂
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw₂'
  change Env at e₁ e₂
  rcases hsame with ⟨hbase, htb, heoff, hsb, hpc, hsp, _⟩
  have hfilt_eq : ∀ (xs : List DataAccess) (w : Bool),
      (((xs.filter fun a => a.write == w).flatMap DataAccess.addresses).filter fun p =>
          !decide (stack e₁ p) && !decide (image e₁ p)) =
        (((xs.filter fun a => a.write == w).flatMap DataAccess.addresses).filter fun p =>
          !decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro xs w
    congr 1; funext p
    have hstk : stack e₁ p ↔ stack e₂ p := by
      unfold stack; rw [hsp, hadm₁.stackBytes, hadm₂.stackBytes,
        show spec.stackBound .arm64 m₁ a = 0 from rfl,
        show spec.stackBound .arm64 m₂ a = 0 from rfl]
    have himg : image e₁ p ↔ image e₂ p := by unfold image; rw [hbase, htb]
    simp [hstk, himg]
  have hcfg : Fits a.config CONFIG_SIZE := hent₁.2.1
  have hD_eq : delayAt m₁ a = delayAt m₂ a :=
    u64At_eq_of_pubMem m₁ m₂ a hcfg hpubm CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY (by unfold CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY CONFIG_SIZE; omega)
  have hQ_eq : churnAt m₁ a = churnAt m₂ a :=
    u64At_eq_of_pubMem m₁ m₂ a hcfg hpubm CONFIG_CHURN_LIMIT_QUOTIENT (by unfold CONFIG_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)
  have hE_eq : churnGloasAt m₁ a = churnGloasAt m₂ a :=
    u64At_eq_of_pubMem m₁ m₂ a hcfg hpubm CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS (by unfold CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS CONFIG_SIZE; omega)
  have hC_eq : consolidationChurnAt m₁ a = consolidationChurnAt m₂ a :=
    u64At_eq_of_pubMem m₁ m₂ a hcfg hpubm CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT (by unfold CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT CONFIG_SIZE; omega)
  have hacc_eq : expectedAccesses m₁ a = expectedAccesses m₂ a := by
    unfold expectedAccesses; rw [hD_eq, hQ_eq, hE_eq, hC_eq]
  have hsteps_eq : expectedSteps m₁ a = expectedSteps m₂ a := by
    unfold expectedSteps; rw [hD_eq, hQ_eq, hE_eq, hC_eq]
  rw [hr₁, hr₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]; rw [hflat₁, hflat₂, hacc_eq, hfilt_eq]
  · dsimp only [project, dataBytes]; rw [hflat₁, hflat₂, hacc_eq, hfilt_eq]
  · have hc1 : (project e₁ f₁ evs₁).calls = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun c hc => by have := hg₁.calls c hc; cases this
    have hc2 : (project e₂ f₂ evs₂).calls = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun c hc => by have := hg₂.calls c hc; cases this
    rw [hc1, hc2]
  · dsimp only [project]; rw [hlen₁, hlen₂, hsteps_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.deneb, 0x20000, 0x30000⟩
  let base : BitVec 64 := 0x1000#64
  let prog : Arm64.Program := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + CONFIG_SIZE then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let sp : BitVec 64 := 0x40000#64
  let regs0 := (((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.config)).write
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
      textBytes := 36
      calleeName := fun _ => ""
      state := s
      stackBytes := 0
      mkEvent := mkEv
      entryOffset := 0 }
  have hlen : prog.code.length = 36 := by decide
  have hcm := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi36 : i < 36 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb0 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi36 _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hv : ⟨none, .mainnet, some .deneb, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .deneb, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a, ⟨by decide,
    by unfold Fits CONFIG_SIZE; decide, by decide, by unfold Fits; decide,
    by unfold Apart CONFIG_SIZE; simp only [a]; omega⟩,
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
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 36 at hc
        omega
      stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 1928 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 36); omega
        have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
          dsimp only [mem]
          simp [hnot_code, hp, CONFIG_SIZE]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide
      writePerm := fun p hp => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 36); omega
        have hnot_ro : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + CONFIG_SIZE) := by
          unfold CONFIG_SIZE; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]
          simp [hnot_code, hnot_ro, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.ARM64.lantern_compute_min_epochs_for_block_requests
