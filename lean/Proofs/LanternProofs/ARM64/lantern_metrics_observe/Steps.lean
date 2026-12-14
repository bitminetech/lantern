import LanternProofs.ARM64.lantern_metrics_observe.Execution
import LanternProofs.ARM64.lantern_seen_size.Execution
import Std.Tactic.BVDecide

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.MetricsObserve.Linked

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev put (s : State) (r : Nat) (v : BitVec 64) : State := s.writeReg64 (g r) v
abbrev val (s : State) (r : Nat) : BitVec 64 := s.readReg64 (g r)

theorem load64Step (p : Program) (s : State) (dst src : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (val s src + off) 8 = true) :
    p.evalInst (load64 dst src off) s =
      (put s dst (s.mem.read64 (val s src + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 src)) + off) _ = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  try rfl

theorem load32Step (p : Program) (s : State) (dst src : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (val s src + off) 4 = true) :
    p.evalInst (load32 dst src off) s =
      (put s dst ((s.mem.read32 (val s src + off)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 src)) + off) _ = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc,
    State.writeReg, State.writeReg64]
  simp [put, val, argReg, State.writeReg64]

theorem pairLoadStep (p : Program) (s : State) (h₀ : s.mem.canRead (val s 0) 8 = true)
    (h₈ : s.mem.canRead (val s 0 + 8) 8 = true) :
    p.evalInst pairLoad s =
      (put (put s 9 (s.mem.read64 (val s 0))) 10 (s.mem.read64 (val s 0 + 8))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5)) 8 = true at h₀
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + 8#64) 8 = true at h₈
  simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, State.writeReg, h₀, h₈]
  try rfl

theorem pairStoreStep (p : Program) (s : State) (h₀ : s.mem.canWrite (val s 0) 8 = true)
    (h₈ : s.mem.canWrite (val s 0 + 8) 8 = true) :
    p.evalInst pairStore s =
      (s.setMem ((s.mem.write64 (val s 0) (val s 9)).write64 (val s 0 + 8) (val s 10))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 0#5)) 8 = true at h₀
  change s.mem.canWrite (s.readReg64 (.gpr 0#5) + 8#64) 8 = true at h₈
  simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, h₀, h₈]
  try rfl

theorem addImmStep (p : Program) (s : State) (dst src : Nat) (k : BitVec 12) :
    p.evalInst (addImm dst src k) s =
      (put s dst (val s src + k.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, addWithCarry64_false_res]

theorem addShiftStep (p : Program) (s : State) (dst lhs rhs n : Nat) (hn : n < 64) :
    p.evalInst (addShift dst lhs rhs n) s =
      (put s dst (val s lhs + (val s rhs <<< n))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    shiftVal, shift64, addWithCarry64_false_res, Nat.mod_eq_of_lt hn]

theorem adrpStep (p : Program) (s : State) (dst : Nat) (word : BitVec 32) :
    p.evalInst (.adr true (g dst) (adrpOffset word)) s =
      (put s dst (((s.pc >>> 12) <<< 12) + adrpOffset word)).advancePC := by
  have h (x : BitVec 64) : x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by
    have mask : ∀ j : Fin 64, (0xfffffffffffff000#64)[j.val] = decide (12 ≤ j.val) := by decide
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, mask ⟨j, hj⟩]
    by_cases hlt : j < 12
    · have hge : ¬12 ≤ j := by omega
      simp [hlt, hge]
    · have hge : 12 ≤ j := by omega
      have eq : 12 + (j - 12) = j := by omega
      rw [eq, BitVec.getLsbD_eq_getElem hj]
      simp [hlt, hge]
  simp [Program.evalInst, execInstWithSvc, h]

theorem compareStep (p : Program) (s : State) (x y : Nat) :
    p.evalInst (cmp x y) s =
      (s.setPState (AddWithCarry64 (val s x) (~~~val s y) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, shiftVal, shift64]

theorem cmpAboveEqual (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) := by
  exact lantern_seen_size.cmpCarry x y

private theorem cmpZero (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide),
      BitVec.setWidth_add _ _ (by decide),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65),
      BitVec.setWidth_eq, BitVec.setWidth_eq,
      show (1#65).setWidth 64 = 1#64 by rfl, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  rw [hres]
  by_cases h : x = y
  · subst y
    simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, beq_false_of_ne hne]

theorem cmpBelowEqual (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  change (!((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z)) = _
  rw [lantern_seen_size.cmpCarry, cmpZero]
  by_cases h : x = y
  · subst y
    simp
  · have hnat : x.toNat ≠ y.toNat := fun hx => h (BitVec.eq_of_toNat_eq hx)
    by_cases hlt : x.toNat < y.toNat
    · have h₁ : ¬ y.toNat ≤ x.toNat := by omega
      have h₂ : x.toNat ≤ y.toNat := by omega
      simp [h, h₁, h₂]
    · have h₁ : y.toNat ≤ x.toNat := by omega
      have h₂ : ¬x.toNat ≤ y.toNat := by omega
      simp [h, h₁, h₂]

theorem branchStep (p : Program) (s : State) (cc : CondCode) (offset : BitVec 64)
    (taken : Bool) (ht : ConditionHolds cc s.pstate = taken) :
    p.evalInst (.bCond cc offset) s =
      s.setPC (if taken then s.pc + offset else s.pc + 4) := by
  cases taken <;> simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, ht]

theorem backStep (p : Program) (s : State) :
    p.evalInst (.b (-28)) s = s.setPC (s.pc - 28) := by
  change s.setPC (s.pc + (-28)) = s.setPC (s.pc - 28)
  exact congrArg s.setPC (by bv_omega)

theorem clearStep (p : Program) (s : State) (dst : Nat) :
    p.evalInst (clear dst) s = (put s dst 0).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

theorem indexedEA (s : State) : (evalAddrMode s bucketMode).1 = val s 9 + (val s 13 <<< 3) := by
  simp [evalAddrMode, extendVal]

theorem indexedLoadStep (p : Program) (s : State)
    (h : s.mem.canRead (val s 9 + (val s 13 <<< 3)) 8 = true) :
    p.evalInst bucketLoad s = (put s 10 (s.mem.read64 (val s 9 + (val s 13 <<< 3)))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 9#5) + (s.readReg64 (.gpr 13#5) <<< 3)) 8 = true at h
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, MemWidth.bytes, Memory.readSized, indexedEA, argReg, h, evalAddrMode,
    extendVal, State.writeReg]
  rfl

theorem indexedStoreStep (p : Program) (s : State)
    (h : s.mem.canWrite (val s 9 + (val s 13 <<< 3)) 8 = true) :
    p.evalInst bucketStore s =
      (s.setMem (s.mem.write64 (val s 9 + (val s 13 <<< 3)) (val s 10))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 9#5) + (s.readReg64 (.gpr 13#5) <<< 3)) 8 = true at h
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, indexedEA, argReg, h, evalAddrMode, extendVal]
  rfl

theorem returnStep (p : Program) (s : State) :
    p.evalInst (.ret (g 30)) s = s.setPC (val s 30) := by
  rfl

end Lantern.Proofs.ARM64.lantern_metrics_observe
