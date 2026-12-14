import LanternReference.AppFork
import LanternModels.ARM64.lantern_app_forkImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_app_fork

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_app_fork
open Lantern.Reference
open Lantern.Reference.AppFork
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

open Lantern.Reference.ComputeForkVersion (u64At_lt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

abbrev spec := Lantern.Reference.AppFork.spec
abbrev argsList := Lantern.Reference.AppFork.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 50

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

/-! ### Decoded AArch64 Instructions & Variants -/

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0#64)

private def i1 (k : Nat) : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 10#5) (BitVec.ofNat 16 (16 * k)) 0

private def i2 : Arm64.Instr := .cbz .W64 false (.gpr 10#5) 0x18#64

private def i3 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 11#5) (.RegOffset (.gpr 1#5) (.gpr 10#5) .UXTX 0)

private def i4 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 11#5) .LSL 0

private def i5 : Arm64.Instr := .bCond .CS 0xc#64

private def i6 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 10#5) 16#12 false

private def i7 : Arm64.Instr := .b 0xffffffffffffffec#64
def shift (reg : BitVec 5) (count : Nat) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr reg) (.gpr reg) count 63

def iShift (p : Preset) : Arm64.Instr := shift 9#5 (epochShift p)

private def i9 : Arm64.Instr := shift 10#5 4

private def i10 : Arm64.Instr := .str .X64 (.gpr 10#5) (.Offset (.gpr 2#5) 0#64)

private def i11 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0

private def i12 : Arm64.Instr := .ret (.gpr 30#5)

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

theorem presetWords_size (p : Preset) : (presetWords p).size = 13 := by cases p <;> decide

def HasImage (e : Env) (p : Preset) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (presetWords p).toList ∧
  e.textBytes = 4 * (presetWords p).size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList (fun _ => True)
  { base with
    returned := fun e f => Returned e f ∧ floatingState f = floatingState e.state
    admissible := fun e m a => HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m }

private theorem fetch_decode (e : Env) (s : Arm64.State) (p : Preset) (idx : Nat)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords p).toList)
    (hload : e.prog.CodeLoaded s.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * idx))
    (hi : idx < (presetWords p).size) (i : Instr)
    (hd : Arm64.decode ((presetWords p)[idx]'hi) = some i) :
    e.prog.fetchMem s.mem s.pc = some i := by
  rw [hpc, hprog, ← hd]
  exact fetch_word_at e.base (presetWords p) s.mem (hprog ▸ hload) ⟨idx, hi⟩

/-! ### Bitvector, Memory & Permission Helpers -/

private theorem canWrite8_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 8)
    (hperm : ∀ p, Within a 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true) :
    m.canWrite (addr a) 8 = true := by
  apply allPerm_of_forall 8
  intro j hj
  have h := (hperm (addr a + BitVec.ofNat 64 j) (by
    rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
    unfold Within at ⊢; unfold Fits at hfit
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)).2
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm] using h

private theorem canRead8_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 8)
    (hperm : ∀ p, Within a 8 p → m.canRead p 1 = true) :
    m.canRead (addr a) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hperm
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within at ⊢; unfold Fits at hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  have hnoty : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnoty]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, husum]
  by_cases h : y.toNat ≤ x.toNat
  · have hge : 2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat := by omega
    simp [h, hge]
  · have hlt : ¬(2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat) := by omega
    simp [h, hlt]

private theorem codeLoaded_write64 {e : Contract.Env} {p : Preset}
    {mem : Arm64.Memory} {out : Nat} (hfit_o : Fits out 8) (v : BitVec 64)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords p).toList)
    (htb : e.textBytes = 52)
    (hapart : ∀ p, Within out 8 p → ¬Contract.image e p)
    (hload : e.prog.CodeLoaded mem) :
    e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨halign, hfit, hcells⟩ := hload
  refine ⟨halign, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hperm, hlazy⟩ := hcells i hi
  have hlen : e.prog.code.length = 52 := by
    rw [hprog]; simpa [Array.length_toList, presetWords_size] using
      ofWords_code_length e.base (presetWords p).toList
  rw [hlen] at hi
  have hbase : e.prog.base = e.base := by rw [hprog]; rfl
  have hOut : ¬Within out 8 (e.prog.base + BitVec.ofNat 64 i) := fun hw => by
    apply hapart _ hw
    unfold Contract.image Within
    rw [hbase] at hfit
    rw [hlen] at hfit
    rw [hbase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), htb]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [read8_write64_outside mem out hfit_o v _ hOut]; exact hread
  · rw [perm_write64]; exact hperm
  · exact isLazyFree_write64_false _ _ _ _ hlazy

/-! ### Per-Instruction Step Lemmas -/

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) (src : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = src) (hcan : s.mem.canRead src 8 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 9#5) = s.mem.read64 src ∧
    (∀ k : BitVec 5, k ≠ 9#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, Arm64.State.writeReg, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, hx0, BitVec.add_zero, hcan, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s _ (by decide) _

private theorem readReg64_advancePC (s : Arm64.State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem step_i1 (prog : Arm64.Program) (fkNum : Nat) (s : Arm64.State) :
    let s' := prog.evalInst (i1 fkNum) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 10#5) = (BitVec.ofNat 16 (16 * fkNum)).zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ 10#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, BitVec.shiftLeft_zero]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 10#5 (by decide)]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = (if s.readReg64 (.gpr 10#5) == 0#64 then s.pc + 0x18#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr 10#5) == 0#64) = true
  · have heq : prog.evalInst i2 s = s.setPC (s.pc + 0x18#64) := by
      simp [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst i2 s = s.advancePC := by
      simp [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) (b idx : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = b) (hx4 : s.readReg64 (.gpr 10#5) = idx)
    (hcan : s.mem.canRead (b + idx) 8 = true) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 11#5) = s.mem.read64 (b + idx) ∧
    (∀ k : BitVec 5, k ≠ 11#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hext : extendVal .W64 idx .UXTX 0 = idx := by simp [extendVal]
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, hx1, hx4, hext, Arm64.State.writeReg, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s _ (by decide) _

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr 11#5)).toNat ≤ (s.readReg64 (.gpr 9#5)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsh : shiftVal .W64 (s.readReg64 (.gpr 11#5)) .LSL 0 = s.readReg64 (.gpr 11#5) := by
    simp [shiftVal, shift64]
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState, Arm64.State.advancePC, hsh]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  exact addWithCarry64_sub_c (s.readReg64 (.gpr 9#5)) (s.readReg64 (.gpr 11#5))

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = (if s.pstate.c then s.pc + 0xc#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst i5 s = s.setPC (s.pc + 0xc#64) := by
      simp [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst i5 s = s.advancePC := by
      simp [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem sub_imm_eq_addWithCarry (x : BitVec 64) (imm : Nat) (himm : imm < 2 ^ 64) :
    (AddWithCarry64 x (~~~(BitVec.ofNat 64 imm)) true).1 = x - BitVec.ofNat 64 imm := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hnot : (~~~(BitVec.ofNat 64 imm)).toNat = 2 ^ 64 - 1 - imm := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm]
  change (1#65 + ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 =
    (x - BitVec.ofNat 64 imm).toNat
  have hn65 : ((~~~(BitVec.ofNat 64 imm)).setWidth 65).toNat = 2 ^ 64 - 1 - imm := by
    rw [BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65).toNat =
      2 ^ 64 - 1 - imm + x.toNat := by
    rw [BitVec.toNat_add, hn65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65)).toNat =
      2 ^ 64 - imm + x.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [husum, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm]

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 10#5) = s.readReg64 (.gpr 10#5) - 16#64 ∧
    (∀ k : BitVec 5, k ≠ 10#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (16#12 : BitVec 12).zeroExtend 64 = 16#64 := rfl
  have hsub := sub_imm_eq_addWithCarry (s.readReg64 (.gpr 10#5)) 16 (by decide)
  unfold Arm64.Program.evalInst i6 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [him, Bool.false_eq_true, ↓reduceIte]
  rw [hsub]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 10#5 (by decide)]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 0xffffffffffffffec#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hs : prog.evalInst i7 s = { s with pc := s.pc + 0xffffffffffffffec#64 } := rfl
  refine ⟨by rw [hs], by rw [hs], by rw [hs], by rw [hs], fun k => ?_⟩
  rw [hs]; simp [Arm64.State.readReg64]

private theorem step_shift (prog : Program) (s : State) (r : BitVec 5) (n : Nat)
    (hr : r ≠ 31#5) (hn : n = 3 ∨ n = 4 ∨ n = 5) :
    let t := prog.evalInst (shift r n) s
    t.pc = s.pc + 4#64 ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) >>> n ∧
    (∀ k : BitVec 5, k ≠ r → t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have h : prog.evalInst (shift r n) s =
      (s.writeReg64 (.gpr r) (s.readReg64 (.gpr r) >>> n)).advancePC := by
    rcases hn with rfl | rfl | rfl <;>
      simp [shift, Program.evalInst, execInstWithSvc, execBitfield, evalBitfield, State.readReg,
        State.writeReg, show (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true from rfl]
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, writeReg64_readReg64_same s _ hr _,
    fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩

private theorem step_i10 (prog : Arm64.Program) (s : Arm64.State) (dst : BitVec 64)
    (hx2 : s.readReg64 (.gpr 2#5) = dst) (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i10 s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem.write64 dst (s.readReg64 (.gpr 10#5)) ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i10, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, hx2, BitVec.add_zero, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i11 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i11 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i11, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s _ (by decide) _

private theorem step_i12 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i12 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp [Arm64.Program.evalInst, i12, Arm64.execInstWithSvc, Arm64.State.setPC]
  exact fun _ => rfl

private theorem fpLoadSlot (p : Program) (s : State) :
    floatingState (p.evalInst i0 s) = floatingState s := by
  simp only [Program.evalInst, i0, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, BitVec.add_zero, State.writeReg, MemWidth.bytes, AddrMode.baseReg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private theorem fpLoadSchedule (p : Program) (s : State) :
    floatingState (p.evalInst i3 s) = floatingState s := by
  simp only [Program.evalInst, i3, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, State.writeReg, MemWidth.bytes, AddrMode.baseReg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have fold (c : Prop) [Decidable c] (x y : State)
      (hx : floatingState x = floatingState s) (hy : floatingState y = floatingState s) :
      floatingState (if c then x else y) = floatingState s := by
    split <;> assumption
  exact fold _ _ _ rfl rfl

private theorem fpMoveIndex (p : Program) (s : State) :
    floatingState (p.evalInst (i1 7) s) = floatingState s := rfl

private theorem fpBranchZero (p : Program) (s : State) :
    floatingState (p.evalInst i2 s) = floatingState s := by
  simp only [Program.evalInst, i2, execInstWithSvc, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private theorem fpCompare (p : Program) (s : State) :
    floatingState (p.evalInst i4 s) = floatingState s := rfl

private theorem fpBranchCarry (p : Program) (s : State) :
    floatingState (p.evalInst i5 s) = floatingState s := by
  simp only [Program.evalInst, i5, execInstWithSvc]
  split <;> rfl

private theorem fpSubtract (p : Program) (s : State) :
    floatingState (p.evalInst i6 s) = floatingState s := rfl

set_option maxRecDepth 4096 in
private theorem fpJump (p : Program) (s : State) :
    floatingState (p.evalInst i7 s) = floatingState s := by
  have next : p.evalInst i7 s = {s with pc := s.pc + 0xffffffffffffffec#64} := rfl
  rw [next]
  change (s.vregs, s.fpsr) = (s.vregs, s.fpsr)
  rfl

private theorem fpEpoch (p : Program) (s : State) (preset : Preset) :
    floatingState (p.evalInst (iShift preset) s) = floatingState s := by
  have h (n : Nat) (hn : n = 3 ∨ n = 5) :
      p.evalInst (shift 9#5 n) s =
        (s.writeReg64 (.gpr 9#5) (s.readReg64 (.gpr 9#5) >>> n)).advancePC := by
    rcases hn with rfl | rfl <;>
      simp [shift, Program.evalInst, execInstWithSvc, execBitfield, evalBitfield, State.readReg,
        State.writeReg, show (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true from rfl]
  rw [iShift, h _ (by cases preset <;> decide)]
  rfl

private theorem fpIndex (p : Program) (s : State) :
    floatingState (p.evalInst i9 s) = floatingState s := rfl

private theorem fpStore (p : Program) (s : State) :
    floatingState (p.evalInst i10 s) = floatingState s := by
  simp only [Program.evalInst, i10, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, BitVec.add_zero, MemWidth.bytes, AddrMode.baseReg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private theorem fpStatus (p : Program) (s : State) :
    floatingState (p.evalInst i11 s) = floatingState s := rfl

private theorem fpReturn (p : Program) (s : State) :
    floatingState (p.evalInst i12 s) = floatingState s := rfl

/-! ### Epilogue & Loop Trace Evaluation -/

private theorem mem_dataBytes_iff (e : Contract.Env) (wr : Bool) (evs : List Event)
    (p : Lantern.Reference.Address) :
    p ∈ Contract.dataBytes e wr evs →
      ∃ acc ∈ evs.flatMap Event.accesses, acc.write = wr ∧ p ∈ DataAccess.addresses acc := by
  intro hp
  unfold Contract.dataBytes at hp
  simp only [List.mem_filter, List.mem_flatMap] at hp
  obtain ⟨⟨acc, ⟨hmem, hwr⟩, hp_acc⟩, _⟩ := hp
  exact ⟨acc, List.mem_flatMap.mpr hmem, by simpa using hwr, hp_acc⟩

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Contract.Env) (wr : Bool)
    (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.stackBytes = e₂.stackBytes) (hsp : e₁.state.sp = e₂.state.sp) :
    Contract.dataBytes e₁ wr evs₁ = Contract.dataBytes e₂ wr evs₂ := by
  unfold Contract.dataBytes
  rw [hacc]
  congr 1
  funext p
  have hstk : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
    decide_eq_decide.mpr (by unfold Contract.stack; rw [hsp, hsb])
  have himg : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
    decide_eq_decide.mpr (by unfold Contract.image; rw [hbase, htb])
  rw [hstk, himg]

def slotEpoch (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  epoch a.preset (u64At m a.slot)

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) : Nat → List DataAccess
  | 0 => [⟨true, addr a.out, 8⟩]
  | k + 1 =>
    ⟨false, addr (a.schedule + 16 * (k + 1)), 8⟩ ::
      if u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a then
        [⟨true, addr a.out, 8⟩]
      else loopAccesses m a k

private theorem loopAccesses_succ (m : Lantern.Reference.Memory) (a : Args) (k : Nat) :
    loopAccesses m a (k + 1) =
      ⟨false, addr (a.schedule + 16 * (k + 1)), 8⟩ ::
        (if u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a then
          [⟨true, addr a.out, 8⟩]
        else loopAccesses m a k) := rfl

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat
  | 0 => 5
  | k + 1 =>
    if u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a then 8
    else 6 + loopSteps m a k

private theorem loopSteps_succ (m : Lantern.Reference.Memory) (a : Args) (k : Nat) :
    loopSteps m a (k + 1) =
      if u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a then 8
      else 6 + loopSteps m a k := rfl

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ k, loopSteps m a k ≤ 6 * k + 5
  | 0 => by simp [loopSteps]
  | k + 1 => by
    rw [loopSteps_succ]
    split
    · omega
    · have := loopSteps_le m a k; omega

def pcAt (e : Env) (i : Nat) : Lantern.Reference.Address := e.base + addr (4 * i)

def epiloguePcs (e : Env) : List Lantern.Reference.Address := [pcAt e 9, pcAt e 10, pcAt e 11, pcAt e 12]

def loopPcs (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → List Lantern.Reference.Address
  | 0 => pcAt e 3 :: epiloguePcs e
  | k+1 => [pcAt e 3, pcAt e 4, pcAt e 5, pcAt e 6] ++
    if u64At m (a.schedule + 16 * (k+1)) ≤ slotEpoch m a then epiloguePcs e
    else pcAt e 7 :: pcAt e 8 :: loopPcs e m a k

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  [pcAt e 0, pcAt e 1, pcAt e 2] ++ loopPcs e m a 7

private theorem eval_epilogue (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (s : Arm64.State) (n : Nat) (hn : n ≤ 7)
    (hload : e.prog.CodeLoaded s.mem)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 52)
    (hmkEv : e.mkEvent = mkEv)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 9))
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx4 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * n))
    (hsp : s.sp = e.state.sp)
    (hk_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s.readReg64 (.gpr k) = e.state.readReg64 (.gpr k))
    (hm_eq : s.mem = e.state.mem)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 4 ∧
      f.status = .Running ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      Returned e f ∧
      u64At f.mem.read8 a.out = n ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      evs.flatMap Event.accesses =
        [⟨true, addr a.out, 8⟩] ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      evs.map Event.pc = epiloguePcs e ∧ floatingState f = floatingState s := by
  have hfit_o : Fits a.out 8 := hent.outFits
  have hcanW : s.mem.canWrite (addr a.out) 8 = true := by
    rw [hm_eq]
    apply canWrite8_of_perm hfit_o
    intro p hp
    exact hadm.writePerm p hp

  have hfetch9 : e.prog.fetchMem s.mem s.pc = some i9 :=
    fetch_decode e s a.preset 9 hprog hload hpc (by rw [presetWords_size]; decide)
      i9 (by cases a.preset <;> decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i9 s := ⟨_, rfl⟩
  have hst9 := step_shift e.prog s 10#5 4 (by decide) (by decide)
  change (_  = s.pc + 4#64 ∧ _) at hst9
  rw [show shift 10#5 4 = i9 from rfl, ← hs1_eq] at hst9
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, hs1_idx0, hs1_regs⟩ := hst9
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs1_pc0, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_idx : s1.readReg64 (.gpr 10#5) = addr n := by
    rw [hs1_idx0, hx4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow, addr,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    omega
  have hs1_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs1_regs k (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hk_kept k hk1 hk2]

  have hfetch10 : e.prog.fetchMem s1.mem s1.pc = some i10 :=
    fetch_decode e s1 a.preset 10 hprog (hs1_mem ▸ hload) hs1_pc (by rw [presetWords_size]; decide)
      i10 (by cases a.preset <;> decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i10 s1 := ⟨_, rfl⟩
  have hst10 := step_i10 e.prog s1 (addr a.out) hs1_x2 (by rw [hs1_mem]; exact hcanW)
  rw [← hs2_eq] at hst10
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_regs⟩ := hst10
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_mem : s2.mem = s.mem.write64 (addr a.out) (addr n) := by
    rw [hs2_mem0, hs1_mem, hs1_idx]
  have hs2_load : e.prog.CodeLoaded s2.mem := by
    rw [hs2_mem]
    exact codeLoaded_write64 hfit_o (addr n) hprog htb
      (fun p hp => hadm.dataApart p hp) hload
  have hs2_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s2.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs2_regs, hs1_kept k hk1 hk2]

  have hfetch11 : e.prog.fetchMem s2.mem s2.pc = some i11 :=
    fetch_decode e s2 a.preset 11 hprog (hs2_load) hs2_pc (by rw [presetWords_size]; decide)
      i11 (by cases a.preset <;> decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i11 s2 := ⟨_, rfl⟩
  have hst11 := step_i11 e.prog s2
  rw [← hs3_eq] at hst11
  obtain ⟨hs3_pc0, hs3_mem, hs3_run0, hs3_sp0, hs3_x0, hs3_regs⟩ := hst11
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s3.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs3_regs k (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs2_kept k hk1 hk2]

  have hfetch12 : e.prog.fetchMem s3.mem s3.pc = some i12 :=
    fetch_decode e s3 a.preset 12 hprog (hs3_mem ▸ hs2_load) hs3_pc (by rw [presetWords_size]; decide)
      i12 (by cases a.preset <;> decide)
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i12 s3 := ⟨_, rfl⟩
  have hst12 := step_i12 e.prog s3
  rw [← hf_eq] at hst12
  obtain ⟨hf_pc, hf_mem, hf_run0, hf_sp0, hf_regs⟩ := hst12
  have hf_run : f.status = .Running := by rw [hf_run0, hs3_run]
  have hf_sp : f.sp = e.state.sp := by rw [hf_sp0, hs3_sp]

  let evs : List Event := [e.mkEvent i9 s, e.mkEvent i10 s1, e.mkEvent i11 s2, e.mkEvent i12 s3]
  have hwalk : DWalk e.prog e.mkEvent 0 s f evs := by
    refine dwalk_flat_step hrun hfetch9 rfl rfl ?_
    rw [← hs1_eq]
    refine dwalk_flat_step hs1_run hfetch10 rfl rfl ?_
    rw [← hs2_eq]
    refine dwalk_flat_step hs2_run hfetch11 rfl rfl ?_
    rw [← hs3_eq, hf_eq]
    exact DWalk.last hs3_run hfetch12 rfl (by rw [← hf_eq, hf_run])

  have hk_f : ∀ k : Nat, 18 ≤ k → k ≤ 30 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [hf_regs, hs3_kept _ (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; exact hk1)
      (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; exact hk2)]

  refine ⟨f, evs, hwalk, rfl, hf_run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (f.readReg64 (.gpr 0#5)).toNat = 0; rw [hf_regs, hs3_x0]; rfl
  · refine ⟨?_, hf_sp, fun k hk1 hk2 => hk_f k (by omega) (by omega), hk_f 18 (by omega) (by omega)⟩
    rw [hf_pc, ← hf_regs 30#5]; exact hk_f 30 (by omega) (by omega)
  · rw [hf_mem, hs3_mem, hs2_mem, readLE_write64 _ _ _ hfit_o]
    exact Nat.mod_eq_of_lt (by omega)
  · intro p hnw
    rw [hf_mem, hs3_mem, hs2_mem, read8_write64_outside s.mem a.out hfit_o _ p hnw, hm_eq, hadm.memory]
  · dsimp only [evs]
    rw [hmkEv]
    simp [mkEv, i9, shift, i10, i11, i12, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hs1_x2]
  · intro ev hev
    dsimp only [evs] at hev
    rw [hmkEv] at hev
    simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> rfl
  · intro ev hev
    dsimp only [evs] at hev
    rw [hmkEv] at hev
    simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> simp [hsp, hs1_sp, hs2_sp, hs3_sp]

  · simp [evs, hmkEv, mkEv, epiloguePcs, pcAt, hpc, hs1_pc, hs2_pc, hs3_pc]

  · rw [hf_eq, fpReturn, hs3_eq, fpStatus, hs2_eq, fpStore, hs1_eq, fpIndex]

private theorem eval_loop (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hprog : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 52) (hmkEv : e.mkEvent = mkEv)
    (hmem_eq : ∀ p, e.state.mem.read8 p = m p)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ (k : Nat) (_hk : k ≤ 7) (s : Arm64.State),
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * 3) →
      s.mem = e.state.mem →
      s.readReg64 (.gpr 1#5) = addr a.schedule →
      s.readReg64 (.gpr 2#5) = addr a.out →
      s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotEpoch m a) →
      s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * k) →
      s.sp = e.state.sp →
      (∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s.readReg64 (.gpr g) = e.state.readReg64 (.gpr g)) →
      ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
        evs.length = loopSteps m a k ∧
        f.status = .Running ∧
        (f.readReg64 (argReg 0)).toNat = Status.OK ∧
        Returned e f ∧
        u64At f.mem.read8 a.out = select m a.schedule (slotEpoch m a) k ∧
        (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
        evs.flatMap Event.accesses = loopAccesses m a k ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp) ∧
        evs.map Event.pc = loopPcs e m a k ∧ floatingState f = floatingState s
  | 0, _, s, hrun, hpc, hmem, hx1, hx2, hx3, hx4, hsp, hk_kept => by

    have hfetch2 : e.prog.fetchMem s.mem s.pc = some i2 :=
      fetch_decode e s a.preset 3 hprog (hmem ▸ hload) hpc (by rw [presetWords_size]; decide)
        i2 (by cases a.preset <;> decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i2 s := ⟨_, rfl⟩
    have hst2 := step_i2 e.prog s
    rw [← hs1_eq] at hst2
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst2
    have hcond : (s.readReg64 (.gpr 10#5) == 0#64) = true := by rw [hx4]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs1_pc0, hcond]; simp only [↓reduceIte]; rw [hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs1_regs, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs, hx2]
    have hs1_x4 : s1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 0 := by rw [hs1_regs, hx4]
    have hs1_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s1.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs1_regs, hk_kept g hg1 hg2]

    obtain ⟨f, evs_ep, hwalk_ep, hlen_ep, hf_run, hf_ok, hf_ret, hf_hold, hf_nw,
        hacc_ep, hcalls_ep, hlow_ep, hpcs_ep, hfp_ep⟩ :=
      eval_epilogue e m a s1 0 (by decide) (hs1_mem ▸ hload) hprog htb hmkEv hs1_run hs1_pc
        hs1_x2 hs1_x4 hs1_sp hs1_kept hs1_mem hent hadm

    have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent i2 s :: evs_ep) := by
      refine dwalk_flat_step hrun hfetch2 rfl rfl ?_
      rw [← hs1_eq]; exact hwalk_ep

    refine ⟨f, e.mkEvent i2 s :: evs_ep, hwalk, by simp [hlen_ep, loopSteps], hf_run, hf_ok, hf_ret, ?_, hf_nw, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [select] using hf_hold
    · rw [List.flatMap_cons, hacc_ep, hmkEv]
      simp [mkEv, i2, dataAccesses, loopAccesses]
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · rw [hmkEv]; rfl
      · exact hcalls_ep ev hev
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · rw [hmkEv]; exact hsp
      · exact hlow_ep ev hev

    · simp [loopPcs, pcAt, hmkEv, mkEv, hpc, hpcs_ep]

    · rw [hfp_ep, hs1_eq, fpBranchZero]

  | k + 1, hk, s, hrun, hpc, hmem, hx1, hx2, hx3, hx4, hsp, hk_kept => by
    have hfit_c : Fits a.schedule scheduleBytes := hent.scheduleFits
    have hcmp_fit : Fits (a.schedule + 16 * (k + 1)) 8 := by
      unfold Fits at hfit_c ⊢; unfold scheduleBytes at hfit_c; omega
    have hcmp_addr : addr a.schedule + BitVec.ofNat 64 (16 * (k + 1)) = addr (a.schedule + 16 * (k + 1)) :=
      addr_add_nat a.schedule (16 * (k + 1)) (by unfold Fits scheduleBytes at hfit_c; omega)
    have hcanR_cmp : s.mem.canRead (addr (a.schedule + 16 * (k + 1))) 8 = true := by
      rw [hmem]
      apply canRead8_of_perm hcmp_fit
      intro p hp
      apply hadm.readPerm
      right
      unfold Within at hp ⊢
      unfold scheduleBytes at hfit_c ⊢
      omega

    have hfetch2 : e.prog.fetchMem s.mem s.pc = some i2 :=
      fetch_decode e s a.preset 3 hprog (hmem ▸ hload) hpc (by rw [presetWords_size]; decide)
        i2 (by cases a.preset <;> decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i2 s := ⟨_, rfl⟩
    have hst2 := step_i2 e.prog s
    rw [← hs1_eq] at hst2
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst2
    have hcond_f : (s.readReg64 (.gpr 10#5) == 0#64) = false := by
      rw [hx4]
      apply beq_false_of_ne
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      omega
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs1_pc0, hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs1_regs, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs, hx2]
    have hs1_x3 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs1_regs, hx3]
    have hs1_x4 : s1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs1_regs, hx4]
    have hs1_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s1.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs1_regs, hk_kept g hg1 hg2]

    have hfetch3 : e.prog.fetchMem s1.mem s1.pc = some i3 :=
      fetch_decode e s1 a.preset 4 hprog (hs1_mem ▸ hload) hs1_pc (by rw [presetWords_size]; decide)
        i3 (by cases a.preset <;> decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i3 s1 := ⟨_, rfl⟩
    have hst3 := step_i3 e.prog s1 (addr a.schedule) (BitVec.ofNat 64 (16 * (k + 1))) hs1_x1 hs1_x4
      (by rw [hcmp_addr, hs1_mem, ← hmem]; exact hcanR_cmp)
    rw [← hs2_eq] at hst3
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x5_0, hs2_regs⟩ := hst3
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs2_regs 1#5 (by decide), hs1_x1]
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_regs 2#5 (by decide), hs1_x2]
    have hs2_x3 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotEpoch m a) := by
      rw [hs2_regs 9#5 (by decide), hs1_x3]
    have hs2_x4 : s2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [hs2_regs 10#5 (by decide), hs1_x4]
    have hs2_x5 : s2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (u64At m (a.schedule + 16 * (k + 1))) := by
      rw [hs2_x5_0, hcmp_addr, hs1_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_eq (a.schedule + 16 * (k + 1)), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m _)]
    have hs2_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s2.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs2_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs1_kept g hg1 hg2]

    have hfetch4 : e.prog.fetchMem s2.mem s2.pc = some i4 :=
      fetch_decode e s2 a.preset 5 hprog (hs2_mem ▸ hload) hs2_pc (by rw [presetWords_size]; decide)
        i4 (by cases a.preset <;> decide)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i4 s2 := ⟨_, rfl⟩
    have hst4 := step_i4 e.prog s2
    rw [← hs3_eq] at hst4
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_c0, hs3_regs⟩ := hst4
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs3_regs, hs2_x1]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := by rw [hs3_regs, hs2_x2]
    have hs3_x3 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs3_regs, hs2_x3]
    have hs3_x4 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs3_regs, hs2_x4]
    have hs3_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s3.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs3_regs, hs2_kept g hg1 hg2]
    have hEpochLt : slotEpoch m a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (u64At_lt m _)
    have hs3_c : s3.pstate.c = decide (u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a) := by
      rw [hs3_c0, hs2_x5, hs2_x3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m _), Nat.mod_eq_of_lt hEpochLt]

    have hfetch5 : e.prog.fetchMem s3.mem s3.pc = some i5 :=
      fetch_decode e s3 a.preset 6 hprog (hs3_mem ▸ hload) hs3_pc (by rw [presetWords_size]; decide)
        i5 (by cases a.preset <;> decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i5 s3 := ⟨_, rfl⟩
    have hst5 := step_i5 e.prog s3
    rw [← hs4_eq] at hst5
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst5
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs4_regs, hs3_x1]
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := by rw [hs4_regs, hs3_x2]
    have hs4_x3 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs4_regs, hs3_x3]
    have hs4_x4 : s4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs4_regs, hs3_x4]
    have hs4_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s4.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs4_regs, hs3_kept g hg1 hg2]

    have hext_i3 : extendVal .W64 (s1.readReg64 (.gpr 10#5)) .UXTX 0 = BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [hs1_x4]; simp [extendVal]

    by_cases hle : u64At m (a.schedule + 16 * (k + 1)) ≤ slotEpoch m a
    · have hc_t : s3.pstate.c = true := by rw [hs3_c]; exact decide_eq_true hle
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        rw [hs4_pc0, hc_t]; simp only [↓reduceIte]
        rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      obtain ⟨f, evs_ep, hwalk_ep, hlen_ep, hf_run, hf_ok, hf_ret, hf_hold, hf_nw,
          hacc_ep, hcalls_ep, hlow_ep, hpcs_ep, hfp_ep⟩ :=
        eval_epilogue e m a s4 (k + 1) hk (hs4_mem ▸ hload) hprog htb hmkEv
          hs4_run hs4_pc hs4_x2 hs4_x4 hs4_sp hs4_kept hs4_mem hent hadm

      let pre : List Event := [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3]
      have hwalk : DWalk e.prog e.mkEvent 0 s f (pre ++ evs_ep) := by
        dsimp only [pre]
        refine dwalk_flat_step hrun hfetch2 rfl rfl ?_; rw [← hs1_eq]
        refine dwalk_flat_step hs1_run hfetch3 rfl rfl ?_; rw [← hs2_eq]
        refine dwalk_flat_step hs2_run hfetch4 rfl rfl ?_; rw [← hs3_eq]
        refine dwalk_flat_step hs3_run hfetch5 rfl rfl ?_; rw [← hs4_eq]
        exact hwalk_ep

      refine ⟨f, pre ++ evs_ep, hwalk, by rw [List.length_append, hlen_ep, loopSteps_succ]; simp [pre, hle], hf_run, hf_ok, hf_ret, ?_, hf_nw, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [select, hle] using hf_hold
      · rw [List.flatMap_append, hacc_ep, loopAccesses_succ]
        simp only [hle, ↓reduceIte]
        dsimp only [pre]
        rw [hmkEv]
        simp only [mkEv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          i2, i3, i4, i5, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
          hs1_x1, hext_i3, hcmp_addr, List.cons_append, List.nil_append]
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · dsimp only [pre] at hev
          rw [hmkEv] at hev
          simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;> rfl
        · exact hcalls_ep ev hev
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · dsimp only [pre] at hev
          rw [hmkEv] at hev
          simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;> simp [hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
        · exact hlow_ep ev hev

      · simp [pre, List.map_append, hmkEv, mkEv, hpc, hs1_pc, hs2_pc, hs3_pc,
          loopPcs, pcAt, hle, hpcs_ep]

      · rw [hfp_ep, hs4_eq, fpBranchCarry, hs3_eq, fpCompare, hs2_eq, fpLoadSchedule,
          hs1_eq, fpBranchZero]

    · -- Miss: subtract 16 at word 7, then branch from word 8 back to word 3.
      have hc_f : s3.pstate.c = false := by rw [hs3_c]; exact decide_eq_false hle
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
        rw [hs4_pc0, hc_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

      have hfetch6 : e.prog.fetchMem s4.mem s4.pc = some i6 :=
        fetch_decode e s4 a.preset 7 hprog (hs4_mem ▸ hload) hs4_pc (by rw [presetWords_size]; decide)
          i6 (by cases a.preset <;> decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i6 s4 := ⟨_, rfl⟩
      have hst6 := step_i6 e.prog s4
      rw [← hs5_eq] at hst6
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x4_0, hs5_regs⟩ := hst6
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
      have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs5_regs 1#5 (by decide), hs4_x1]
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by rw [hs5_regs 2#5 (by decide), hs4_x2]
      have hs5_x3 : s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotEpoch m a) := by
        rw [hs5_regs 9#5 (by decide), hs4_x3]
      have hs5_x4 : s5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * k) := by
        rw [hs5_x4_0, hs4_x4]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
        omega
      have hs5_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
          s5.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
        rw [hs5_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs4_kept g hg1 hg2]

      have hfetch7 : e.prog.fetchMem s5.mem s5.pc = some i7 :=
        fetch_decode e s5 a.preset 8 hprog (hs5_mem ▸ hload) hs5_pc (by rw [presetWords_size]; decide)
          i7 (by cases a.preset <;> decide)
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i7 s5 := ⟨_, rfl⟩
      have hst7 := step_i7 e.prog s5
      rw [← hs6_eq] at hst7
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst7
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
      have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs6_regs, hs5_x1]
      have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.out := by rw [hs6_regs, hs5_x2]
      have hs6_x3 : s6.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotEpoch m a) := by rw [hs6_regs, hs5_x3]
      have hs6_x4 : s6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * k) := by rw [hs6_regs, hs5_x4]
      have hs6_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
          s6.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
        rw [hs6_regs, hs5_kept g hg1 hg2]

      obtain ⟨f, evs_rec, hwalk_rec, hlen_rec, hf_run, hf_ok, hf_ret, hf_hold, hf_nw,
          hacc_rec, hcalls_rec, hlow_rec, hpcs_rec, hfp_rec⟩ :=
        eval_loop e m a hload hprog htb hmkEv hmem_eq hent hadm k (by omega) s6
          hs6_run hs6_pc hs6_mem hs6_x1 hs6_x2 hs6_x3 hs6_x4 hs6_sp hs6_kept

      let pre : List Event :=
        [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i6 s4, e.mkEvent i7 s5]
      have hwalk : DWalk e.prog e.mkEvent 0 s f (pre ++ evs_rec) := by
        dsimp only [pre]
        refine dwalk_flat_step hrun hfetch2 rfl rfl ?_; rw [← hs1_eq]
        refine dwalk_flat_step hs1_run hfetch3 rfl rfl ?_; rw [← hs2_eq]
        refine dwalk_flat_step hs2_run hfetch4 rfl rfl ?_; rw [← hs3_eq]
        refine dwalk_flat_step hs3_run hfetch5 rfl rfl ?_; rw [← hs4_eq]
        refine dwalk_flat_step hs4_run hfetch6 rfl rfl ?_; rw [← hs5_eq]
        refine dwalk_flat_step hs5_run hfetch7 rfl rfl ?_; rw [← hs6_eq]
        exact hwalk_rec

      refine ⟨f, pre ++ evs_rec, hwalk, by rw [List.length_append, hlen_rec, loopSteps_succ]; simp [pre, hle], hf_run, hf_ok, hf_ret, ?_, hf_nw, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [select, hle] using hf_hold
      · rw [List.flatMap_append, hacc_rec, loopAccesses_succ]
        simp only [hle, ↓reduceIte]
        dsimp only [pre]
        rw [hmkEv]
        simp only [mkEv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          i2, i3, i4, i5, i6, i7, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
          hs1_x1, hext_i3, hcmp_addr, List.cons_append, List.nil_append]
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · dsimp only [pre] at hev
          rw [hmkEv] at hev
          simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact hcalls_rec ev hev
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · dsimp only [pre] at hev
          rw [hmkEv] at hev
          simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
        · exact hlow_rec ev hev

      · simp [pre, List.map_append, hmkEv, mkEv, hpc, hs1_pc, hs2_pc, hs3_pc, hs4_pc, hs5_pc,
          loopPcs, pcAt, hle, hpcs_rec]

      · rw [hfp_rec, hs6_eq, fpJump, hs5_eq, fpSubtract, hs4_eq, fpBranchCarry,
          hs3_eq, fpCompare, hs2_eq, fpLoadSchedule, hs1_eq, fpBranchZero]

/-! ### Top-Level Entry Simulation & Contract Theorems -/

theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (him : HasImage e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.slot, 8⟩] ++ loopAccesses m a 7 ∧
      evs.length = 3 + loopSteps m a 7 ∧
      evs.length ≤ stepBound m a ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      result m a (f.readReg64 (argReg 0)).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      Contract.calls e evs = [] ∧
      Contract.stackUse e evs = 0 ∧
      Returned e f ∧ evs.map Event.pc = path e m a ∧
      floatingState f = floatingState e.state ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) := by
  have hprog := him.1
  have htb : e.textBytes = 52 := by rw [him.2.1, presetWords_size]
  have hmkEv := him.2.2.1
  have hpc0 : e.state.pc = e.base := by simpa [him.2.2.2] using hadm.pc
  have hload := hadm.loaded
  have hrun0 := hadm.running
  have hmem0 := hadm.memory
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.slot := by
    simpa [argsList, AppFork.argsList, argReg] using hadm.argRegs 0 (by simp [argsList, AppFork.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.schedule := by
    simpa [argsList, AppFork.argsList, argReg] using hadm.argRegs 1 (by simp [argsList, AppFork.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, AppFork.argsList, argReg] using hadm.argRegs 2 (by simp [argsList, AppFork.argsList])
  have hfit_e : Fits a.slot 8 := hent.slotFits
  have hcanR_e : e.state.mem.canRead (addr a.slot) 8 = true :=
    canRead8_of_perm hfit_e (fun p hp => hadm.readPerm p (Or.inl hp))

  have hfetch0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 :=
    fetch_decode e e.state a.preset 0 hprog (hload) (by simpa using hpc0) (by rw [presetWords_size]; decide)
      i0 (by cases a.preset <;> decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hst0 := step_i0 e.prog e.state (addr a.slot) hx0 hcanR_e
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, hs1_x3_0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x3 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (u64At m a.slot) := by
    rw [hs1_x3_0]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem0 a.slot, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m _)]
  have hs1_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
      s1.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
    rw [hs1_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega)]

  have hfetch_shift : e.prog.fetchMem s1.mem s1.pc = some (iShift a.preset) :=
    fetch_decode e s1 a.preset 1 hprog (hs1_mem ▸ hload) hs1_pc (by rw [presetWords_size]; decide)
      (iShift a.preset) (by cases a.preset <;> decide)
  obtain ⟨q, hq_eq⟩ : ∃ q, q = e.prog.evalInst (iShift a.preset) s1 := ⟨_, rfl⟩
  have hq0 := step_shift e.prog s1 9#5 (epochShift a.preset) (by decide) (by cases a.preset <;> decide)
  change (_ = s1.pc + 4#64 ∧ _) at hq0
  rw [show shift 9#5 (epochShift a.preset) = iShift a.preset from rfl, ← hq_eq] at hq0
  obtain ⟨hq_pc, hq_mem, hq_run, hq_sp, hq_x9, hq_regs⟩ := hq0
  have hqPC : q.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hq_pc, hs1_pc, BitVec.add_assoc]; rfl
  have hqMem : q.mem = e.state.mem := hq_mem.trans hs1_mem
  have hqRun : q.status = .Running := hq_run.trans hs1_run
  have hqSP : q.sp = e.state.sp := hq_sp.trans hs1_sp
  have hqX1 : q.readReg64 (.gpr 1#5) = addr a.schedule := (hq_regs _ (by decide)).trans hs1_x1
  have hqX2 : q.readReg64 (.gpr 2#5) = addr a.out := (hq_regs _ (by decide)).trans hs1_x2
  have hqEpoch : q.readReg64 (.gpr 9#5) = addr (slotEpoch m a) := by
    rw [hq_x9, hs1_x3]
    apply BitVec.eq_of_toNat_eq
    have hlt : slotEpoch m a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (u64At_lt m _)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m _), show (addr (slotEpoch m a)).toNat = slotEpoch m a % 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt hlt]
    rfl
  have hqKept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
      q.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
    rw [hq_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs1_kept g hg1 hg2]
  have hfetch1 : e.prog.fetchMem q.mem q.pc = some (i1 7) :=
    fetch_decode e q a.preset 2 hprog (hqMem ▸ hload) hqPC (by rw [presetWords_size]; decide)
      (i1 7) (by cases a.preset <;> decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst (i1 7) q := ⟨_, rfl⟩
  have hst1 := step_i1 e.prog 7 q
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x4_0, hs2_regs⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs2_pc0, hqPC, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hqMem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hqRun]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hqSP]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.schedule := by rw [hs2_regs 1#5 (by decide), hqX1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_regs 2#5 (by decide), hqX2]
  have hs2_x3 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotEpoch m a) := by
    rw [hs2_regs 9#5 (by decide), hqEpoch]
  have hs2_x4 : s2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (16 * 7) := by
    rw [hs2_x4_0]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : 16 * 7 < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : 16 * 7 < 2 ^ 64)]
  have hs2_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
      s2.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
    rw [hs2_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hqKept g hg1 hg2]

  obtain ⟨f, evs_lp, hwalk_lp, hlen_lp, _hf_run, hf_ok, hf_ret, hf_hold, hf_nw,
      hacc_lp, hcalls_lp, hlow_lp, hpcs_lp, hfp_lp⟩ :=
    eval_loop e m a hload hprog htb hmkEv hmem0 hent hadm 7 (by decide) s2
      hs2_run hs2_pc hs2_mem hs2_x1 hs2_x2 hs2_x3 hs2_x4 hs2_sp hs2_kept

  let evs := e.mkEvent i0 e.state :: e.mkEvent (iShift a.preset) s1 :: e.mkEvent (i1 7) q :: evs_lp
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
    refine dwalk_flat_step hrun0 hfetch0 rfl rfl ?_; rw [← hs1_eq]
    refine dwalk_flat_step hs1_run hfetch_shift rfl rfl ?_; rw [← hq_eq]
    refine dwalk_flat_step hqRun hfetch1 rfl rfl ?_; rw [← hs2_eq]
    exact hwalk_lp

  have hcalls : Contract.calls e evs = [] :=
    calls_eq_nil_of_all e evs fun ev hev => by
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hev
      · rw [hmkEv]; rfl
      · rw [hmkEv]; rfl
      · rw [hmkEv]; rfl
      · exact hcalls_lp ev hev
  have hlow : ∀ ev ∈ evs, ev.low = e.state.sp := by
    intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | hev
    · rw [hmkEv]; rfl
    · rw [hmkEv]; exact hs1_sp
    · rw [hmkEv]; exact hqSP
    · exact hlow_lp ev hev
  have hstk := stackUse_eq_zero_of_sp e evs hlow

  refine ⟨f, evs, hwalk, ?_, ?_, ?_, hf_ok, ?_, hf_nw, hcalls, hstk, hf_ret, ?_, ?_, hlow⟩
  · simp only [evs, List.flatMap_cons]
    rw [hacc_lp, hmkEv]
    simp [mkEv, i0, i1, iShift, shift, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hx0]
  · simp only [evs, List.length_cons, hlen_lp]; omega
  · have hls := loopSteps_le m a 7
    simp only [evs, List.length_cons, hlen_lp]
    dsimp only [stepBound]
    omega
  · exact (result_iff_select ..).2 ⟨hf_ok, hf_hold⟩

  · simp [evs, hmkEv, mkEv, hpc0, hs1_pc, hqPC, hpcs_lp, path, pcAt, addr]

  · rw [hfp_lp, hs2_eq, fpMoveIndex, hq_eq, fpEpoch, hs1_eq, fpLoadSlot]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hvm, hadm⟩
  obtain ⟨f, evs, hwalk, hacc, _hlen_eq, hlen, hf_ok, hf_hold, hf_nw, hcalls, hstk, hret, _, hfp, _⟩ :=
    eval_fn e m a hent hvm hadm
  have hfit_e : Fits a.slot 8 := hent.slotFits
  have hfit_c : Fits a.schedule scheduleBytes := hent.scheduleFits
  have hfit_o : Fits a.out 8 := hent.outFits
  refine ⟨⟨f, Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj']
  refine ⟨{
    result := by
      exact hf_hold
    writes := fun p hp => by
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
      have hloop_w : ∀ k x, x ∈ loopAccesses m a k → x.write = true → x = ⟨true, addr a.out, 8⟩ := by
        intro k
        induction k with
        | zero => intro x hx _; simpa [loopAccesses] using hx
        | succ k ih =>
          intro x hx hw
          rw [loopAccesses_succ, List.mem_cons] at hx
          rcases hx with rfl | hx
          · cases hw
          · split at hx
            · simpa using hx
            · exact ih x hx hw
      have hacc_w : acc = ⟨true, addr a.out, 8⟩ := by
        rcases hmem with rfl | hmem
        · cases hwr
        · exact hloop_w 7 acc hmem hwr
      subst hacc_w
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      obtain ⟨j, hj, rfl⟩ := hp_acc
      rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
      left
      dsimp only [spec, AppFork.spec, writable]
      unfold Within at ⊢; unfold Fits at hfit_o
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    reads := fun p hp => by
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
      have hloop_r : ∀ k, k ≤ 7 → ∀ x ∈ loopAccesses m a k, x.write = false →
          ∃ off len, off + len ≤ scheduleBytes ∧ x = ⟨false, addr (a.schedule + off), len⟩ := by
        intro k hk x hx hxr
        induction k with
        | zero =>
          have h : x = ⟨true, addr a.out, 8⟩ := by simpa [loopAccesses] using hx
          subst h; cases hxr
        | succ k ih =>
          rw [loopAccesses_succ, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨16 * (k + 1), 8, by unfold scheduleBytes; omega, rfl⟩
          · split at hx
            · have h : x = ⟨true, addr a.out, 8⟩ := by simpa using hx
              subst h; cases hxr
            · exact ih (by omega) hx
      left
      rcases hmem with h1 | hmem
      · rw [h1] at hp_acc
        left
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat a.slot j (by unfold Fits at hfit_e; omega)]
        unfold Within at ⊢; unfold Fits at hfit_e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      · right
        obtain ⟨off, len, hsub, rfl⟩ := hloop_r 7 (by decide) acc hmem hwr
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat (a.schedule + off) j (by unfold Fits at hfit_c; omega)]
        unfold Within at ⊢; unfold Fits at hfit_c
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
    unchanged := fun p hnw _ _ => hf_nw p hnw
    rollback := fun hnz => by
      dsimp only [Contract.project] at hnz
      exact absurd hf_ok hnz
    noFailedEffects := fun _ => rfl
    calls := fun c hc => by simp [Contract.project, hcalls] at hc
    stack := by
      dsimp only [spec, AppFork.spec, Contract.project]
      rw [hstk]; exact Nat.le_refl 0
    steps := by dsimp only [Contract.project]; exact hlen
    effects := rfl
  }, hret, hfp⟩

private theorem u64At_eq_of_readable {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (hagree : ∀ p, Within a 8 p → m₁ p = m₂ p) (hfit : Fits a 8) :
    u64At m₁ a = u64At m₂ a := by
  unfold u64At
  have hle : ∀ n off, off + n ≤ 8 →
      readLE m₁ (a + off) n = readLE m₂ (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro off hbound
      unfold readLE Lantern.Reference.byteAt
      have hp : m₁ (addr (a + off)) = m₂ (addr (a + off)) := by
        apply hagree
        unfold Within at ⊢; unfold Fits at hfit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hp, show a + off + 1 = a + (off + 1) by omega, ih (off + 1) (by omega)]
  exact hle 8 0 (by omega)

private theorem loopAccesses_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (heq_ep : slotEpoch m₁ a = slotEpoch m₂ a)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j)) :
    ∀ k, k ≤ 7 → loopAccesses m₁ a k = loopAccesses m₂ a k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [loopAccesses_succ, loopAccesses_succ, heq_ep, heq_cfg (k + 1) hk]
    split
    · rfl
    · congr 1; exact loopAccesses_eq_of_agree m₁ m₂ a heq_ep heq_cfg k (by omega)

private theorem loopSteps_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (heq_ep : slotEpoch m₁ a = slotEpoch m₂ a)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j)) :
    ∀ k, k ≤ 7 → loopSteps m₁ a k = loopSteps m₂ a k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [loopSteps_succ, loopSteps_succ, heq_ep, heq_cfg (k + 1) hk]
    split
    · rfl
    · congr 1; exact loopSteps_eq_of_agree m₁ m₂ a heq_ep heq_cfg k (by omega)

private theorem publicWords {m₁ m₂ : Lantern.Reference.Memory} {a : Args} (hent₁ : Entry m₁ a)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    slotEpoch m₁ a = slotEpoch m₂ a ∧
      ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j) := by
  have heq_ep : slotEpoch m₁ a = slotEpoch m₂ a :=
    congrArg (epoch a.preset) (u64At_eq_of_readable (fun p hp => hnonsec p (Or.inl hp) False.elim) hent₁.slotFits)
  have heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j) := by
    intro j hj
    have hfit_c : Fits a.schedule scheduleBytes := hent₁.scheduleFits
    have hj7 : 16 * j + 8 ≤ 120 := by omega
    have hfit_j : Fits (a.schedule + 16 * j) 8 := by
      unfold Fits at hfit_c ⊢; unfold scheduleBytes at hfit_c; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hnonsec p
      · right; unfold Within at hp ⊢; unfold scheduleBytes; omega
      · exact False.elim) hfit_j
  exact ⟨heq_ep, heq_cfg⟩

private theorem publicTrace_aux (e₁ e₂ : Contract.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Args) (f₁ f₂ : Arm64.State) (r₁ r₂ : Contract.Run)
    (hent₁ : spec.entry m₁ a) (hent₂ : spec.entry m₂ a)
    (hadm₁ : machine.admissible e₁ m₁ a) (hadm₂ : machine.admissible e₂ m₂ a)
    (hpub : SamePublic e₁ e₂)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hex₁ : Exec e₁ f₁ r₁) (hex₂ : Exec e₂ f₂ r₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  rcases hadm₁ with ⟨hvm1, hadm1⟩
  rcases hadm₂ with ⟨hvm2, hadm2⟩
  rcases hex₁ with ⟨evs1', hw1', rfl⟩
  rcases hex₂ with ⟨evs2', hw2', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  obtain ⟨_f1', evs1, hwalk1, hacc1, hlen1, _hlen1, _, _, _, hcalls1, _, _, _, _, _⟩ :=
    eval_fn e₁ m₁ a hent₁ hvm1 hadm1
  obtain ⟨_f2', evs2, hwalk2, hacc2, hlen2, _hlen2, _, _, _, hcalls2, _, _, _, _, _⟩ :=
    eval_fn e₂ m₂ a hent₂ hvm2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'

  obtain ⟨heq_ep, heq_cfg⟩ := publicWords hent₁ hnonsec

  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, loopAccesses_eq_of_agree m₁ m₂ a heq_ep heq_cfg 7 (by decide)]
  have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
    dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 hacc_eq hbase htb hsb hsp

  have hlen_eq : evs1.length = evs2.length := by
    rw [hlen1, hlen2, loopSteps_eq_of_agree m₁ m₂ a heq_ep heq_cfg 7 (by decide)]
  dsimp only [Contract.project]
  exact ⟨hdb false, hdb true, by rw [hcalls1, hcalls2], rfl, hlen_eq⟩

theorem publicTrace : spec.PublicTrace machine := publicTrace_aux

theorem loopPcs_eq (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (hb : e₁.base = e₂.base)
    (ep : slotEpoch m₁ a = slotEpoch m₂ a)
    (cfg : ∀ j, j ≤ 7 → u64At m₁ (a.schedule + 16 * j) = u64At m₂ (a.schedule + 16 * j)) :
    ∀ k, k ≤ 7 → loopPcs e₁ m₁ a k = loopPcs e₂ m₂ a k
  | 0, _ => by simp [loopPcs, epiloguePcs, pcAt, hb]
  | k+1, hk => by
    simp only [loopPcs, ep, cfg (k+1) hk, epiloguePcs, pcAt, hb]
    split
    · rfl
    · rw [loopPcs_eq e₁ e₂ m₁ m₂ a hb ep cfg k (by omega)]

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧ pcs = evs.map Event.pc

theorem controlTrace : ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm ex₁ ex₂
  obtain ⟨_, _, hwalk₁, _, _, _, _, _, _, _, _, _, hpcs₁, _, _⟩ := eval_fn e₁ m₁ a he₁ ha₁.1 ha₁.2
  obtain ⟨_, _, hwalk₂, _, _, _, _, _, _, _, _, _, hpcs₂, _, _⟩ := eval_fn e₂ m₂ a he₂ ha₂.1 ha₂.2
  obtain ⟨_, hw₁, rfl⟩ := ex₁
  obtain ⟨_, hw₂, rfl⟩ := ex₂
  obtain ⟨ep, cfg⟩ := publicWords he₁ hm
  rw [(DWalk.unique hwalk₁ hw₁).2.symm, (DWalk.unique hwalk₂ hw₂).2.symm, hpcs₁, hpcs₂]
  unfold path
  rw [loopPcs_eq e₁ e₂ m₁ m₂ a hpub.1 ep cfg 7 (by decide)]
  simp only [pcAt, hpub.1]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x30000, 0x40000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + scheduleBytes then
          some (some Perm.ro, 0#8)
        else if 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    (((Arm64.RegFile.empty.write 0#5 0x20000#64).write 1#5 0x30000#64).write 2#5 0x40000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x10000#64
      pc := base
      mem := mem
      status := .Running }
  let e : Contract.Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hlen : prog.code.length = 52 := by
    change (Arm64.Program.ofWords base words0.toList).code.length = 52
    rw [ofWords_code_length]; decide
  have hloaded : prog.CodeLoaded mem := by
    have hcl := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
    rw [Arm64.Program.CodeLoaded] at hcl ⊢
    obtain ⟨halign, hfit, hcells⟩ := hcl
    refine ⟨halign, hfit, fun i hi => ?_⟩
    have hi52 : i < 52 := by rw [← hlen]; exact hi
    have hbase_eq : prog.base = base := rfl
    have haddr : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [hbase_eq, BitVec.toNat_add]
      have hbt : base.toNat = 0x1000 := rfl
      have hi64 : i < 2 ^ 64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, hbt]
      omega
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [haddr]; exact ⟨Nat.le_add_right _ _, by omega⟩
    have hidx : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [haddr]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [hidx]
      rfl
    change mem.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (prog.base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  have him : HasImage e .mainnet :=
    ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits scheduleBytes; decide,
     by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
     by unfold Apart scheduleBytes; dsimp [a]; omega⟩,
    ⟨him, ?_⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 52 from by decide]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := by simpa [argsList, AppFork.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, AppFork.argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
      argFit := fun x hx => by
        simp only [argsList, AppFork.argsList, a,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 8 at hw
        unfold Contract.image Within at hc
        dsimp only [e, base] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      readPerm := fun p hp => by
        rcases hp with he | hc
        · change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at he
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52); omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; simp [hnot_code, he]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + scheduleBytes at hc
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52); omega
          have hnot_e : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; simp [hnot_code, hnot_e, hc]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun p hp => by
        change 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 8 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52); omega
        have hnot_e : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
        have hnot_c : ¬(0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + scheduleBytes) := by
          dsimp only [scheduleBytes]; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [hnot_code, hnot_e, hnot_c, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_app_fork

namespace Lantern.ARM64.lantern_app_fork

abbrev machine : Lantern.Contract.Machine Lantern.Reference.AppFork.Args :=
  Lantern.Proofs.ARM64.lantern_app_fork.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.AppFork.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_app_fork.stepBound

theorem equal :
    Lantern.Reference.AppFork.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_app_fork.equal

theorem publicTrace :
    Lantern.Reference.AppFork.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_app_fork.publicTrace

abbrev controlExecution := Lantern.Proofs.ARM64.lantern_app_fork.controlExecution

theorem controlTrace : Lantern.Reference.AppFork.ControlTrace machine controlExecution :=
  Lantern.Proofs.ARM64.lantern_app_fork.controlTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.AppFork.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_app_fork.nonVacuity

end Lantern.ARM64.lantern_app_fork
