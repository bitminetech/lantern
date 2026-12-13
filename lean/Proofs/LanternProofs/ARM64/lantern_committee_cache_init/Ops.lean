import LanternProofs.ARM64.lantern_committee_cache_init.Program

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open lantern_committee_cache_size (r)

set_option linter.unusedSimpArgs false

theorem evalComputeSize (p : Program) (s : State) :
    p.evalInst computeSize s =
      (s.writeReg64 (r 11) (s.readReg64 (r 10) + (s.readReg64 (r 9) <<< (5 : Nat)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    addWithCarry64_false_res, State.readReg, State.writeReg]

theorem evalLoadExtent (p : Program) (s : State)
    (h : s.mem.canRead (s.readReg64 (r 1)) 8 = true) :
    p.evalInst loadExtent s = (s.writeReg64 (r 12) (s.mem.read64 (s.readReg64 (r 1)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, h, MemWidth.bytes, Arm64.Memory.readSized, State.writeReg]

theorem evalCompareExtent (p : Program) (s : State) :
    p.evalInst compareExtent s =
      (s.setPState (AddWithCarry64 (s.readReg64 (r 12)) (~~~s.readReg64 (r 11)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64]

theorem below (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  dsimp only [AddWithCarry64, ↓reduceIte]
  simp only [BitVec.msb_eq_toNat, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_not, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
  have hlt1 : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have hlt2 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  simp only [Nat.mod_eq_of_lt hlt1]
  change Bool.not (decide ((1 + (2 ^ 64 - 1 - y.toNat + x.toNat)) % 2 ^ 65 ≥ 2 ^ 64)) = _
  simp only [Nat.mod_eq_of_lt hlt2]
  by_cases h : x.toNat < y.toNat
  · simp [h, show ¬(1 + (2 ^ 64 - 1 - y.toNat + x.toNat) ≥ 2 ^ 64) by omega]
  · simp [h, show 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) ≥ 2 ^ 64 by omega]

theorem evalStore (p : Program) (s : State) (k : Nat) (reg : Reg) (offset : BitVec 64)
    (_hk : BitVec.ofNat 5 k ≠ 31#5)
    (h : s.mem.canWrite (s.readReg64 (r k) + offset) 8 = true) :
    p.evalInst (.str .X64 reg (.Offset (r k) offset)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (r k) + offset) (s.readReg64 reg))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, h, MemWidth.bytes, Arm64.Memory.writeSized]

theorem evalScaleCount (p : Program) (s : State) :
    p.evalInst scaleCount s =
      (s.writeReg64 (r 10) (s.readReg64 (r 9) <<< (3 : Nat))).advancePC := rfl

theorem evalEntryStride (p : Program) (s : State) :
    p.evalInst entryStride s = (s.writeReg64 (r 10) (s.readReg64 (r 10) + 152)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

theorem evalEntryCursor (p : Program) (s : State) :
    p.evalInst entryCursor s = (s.writeReg64 (r 12) (s.readReg64 (r 1) + 24)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

theorem evalAdvance (p : Program) (s : State) :
    p.evalInst advanceEntry s =
      (s.writeReg64 (r 12) (s.readReg64 (r 12) + s.readReg64 (r 10))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    addWithCarry64_false_res, State.readReg, State.writeReg]

theorem evalDecrease (p : Program) (s : State) :
    p.evalInst decrease s =
      let out := AddWithCarry64 (s.readReg64 (r 11)) (~~~(1#64)) true
      ((s.writeReg64 (r 11) out.1).setPState out.2).advancePC := rfl

theorem decreaseCount (i : Nat) (hi : i < 4) :
    (AddWithCarry64 (addr (4 - i)) (~~~(1#64)) true).1 = addr (4 - (i + 1)) ∧
    ConditionHolds .NE (AddWithCarry64 (addr (4 - i)) (~~~(1#64)) true).2 =
      decide (i + 1 < 4) := by
  have ho : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem wordShift (n k : Nat) (hn : n < 2 ^ 64) :
    addr n <<< k = addr ((2 ^ k) * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Nat.mul_comm n]

theorem cursorWord (a : Args) (n i : Nat) :
    addr (a.cache + validOffset n i) + addr (stride n) = addr (a.cache + validOffset n (i + 1)) := by
  rw [← BitVec.ofNat_add]
  simp [validOffset, Nat.add_mul, Nat.add_assoc]

theorem pcAdvance {e : Env} {s : State} {offset : Nat} (h : s.pc = e.base + addr offset) :
    s.pc + 4#64 = e.base + addr (offset + 4) := by
  rw [h, BitVec.add_assoc]
  change e.base + (addr offset + addr 4) = _
  rw [← BitVec.ofNat_add]

theorem readAdvance (s : State) (q : Reg) :
    s.advancePC.readReg64 q = s.readReg64 q := by cases q <;> rfl

theorem readFlags (s : State) (ps : PState) (q : Reg) :
    (s.setPState ps).readReg64 q = s.readReg64 q := by cases q <;> rfl

theorem readAfterWriteSame (s : State) (q : BitVec 5) (hq : q ≠ 31#5) (v : BitVec 64) :
    (s.writeReg64 (.gpr q) v).advancePC.readReg64 (.gpr q) = v := by
  rw [readAdvance]
  exact writeReg64_readReg64_same s q hq v

theorem readAfterWriteDiff (s : State) (dst q : BitVec 5) (v : BitVec 64) (hq : q ≠ dst) :
    (s.writeReg64 (.gpr dst) v).advancePC.readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
  rw [readAdvance]
  exact writeReg64_readReg64_diff s dst q v hq

end Lantern.Proofs.ARM64.lantern_committee_cache_init
