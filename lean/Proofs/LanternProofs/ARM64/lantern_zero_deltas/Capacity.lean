import LanternProofs.ARM64.lantern_zero_deltas.Branches

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 950000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem addImm (p : Program) (s : State) (dst src : Nat) (off : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD (r dst) (r src) off false) s =
      (put s dst (reg s src + off.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, put,
    addWithCarry64_false_res]

theorem pcAdvance (e : Env) {s : State} {i : Nat} (hp : s.pc = pc e i) :
    s.advancePC.pc = pc e (i + 1) := by
  change s.pc + 4 = _
  rw [hp, pc, pc, BitVec.add_assoc]
  congr 1
  change addr (4 * i) + addr 4 = addr (4 * (i + 1))
  simp only [addr, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]

abbrev afterShift (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (countBranch e m a) 3 (addr (8 * count m a))).advancePC
abbrev afterRequired (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (afterShift e m a) 4 (addr (required m a))).advancePC
abbrev afterSize (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (afterRequired e m a) 5 (addr a.extent)).advancePC
abbrev afterCmpCapacity (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ((afterSize e m a).setPState
    (AddWithCarry64 (addr a.extent) (~~~(addr (required m a))) true).2).advancePC

def capacityEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) : List Event :=
  [e.mkEvent (inst e c 6) (countBranch e m a), e.mkEvent (inst e c 7) (afterShift e m a),
    e.mkEvent (inst e c 8) (afterRequired e m a), e.mkEvent (inst e c 9) (afterSize e m a),
    e.mkEvent (inst e c 10) (afterCmpCapacity e m a)]

def capacityBranch (e : Env) (m : Lantern.Reference.Memory) (a : Args) : State :=
  (afterCmpCapacity e m a).setPC (if a.extent < required m a then pc e 20 else pc e 11)

theorem capacityPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) {c : BitVec 64}
    (ha : Admitted e m a) (he : Entry m a) (hm : Match e c)
    (hn : count m a ≤ validatorLimit) :
    Prefix e (countBranch e m a) (capacityBranch e m a) (capacityEvents e m a c) := by
  have hl := frameCodeLoaded e m a ha ha.loaded (codeApart e m a ha c hm)
  have hp6 : (countBranch e m a).pc = pc e 6 := by
    simp only [countBranch, ite_eq_right (Nat.not_lt.mpr hn)]
    rfl
  have hp7 : (afterShift e m a).pc = pc e 7 := pcAdvance e hp6
  have hp8 : (afterRequired e m a).pc = pc e 8 := pcAdvance e hp7
  have hp9 : (afterSize e m a).pc = pc e 9 := pcAdvance e hp8
  have hp10 : (afterCmpCapacity e m a).pc = pc e 10 := pcAdvance e hp9
  have hv2 : reg (countBranch e m a) 2 = addr (count m a) :=
    (writeReg64_readReg64_diff _ 3 2 _ (by decide)).trans (writeReg64_readReg64_same _ 2 (by decide) _)
  have hv3 : reg (afterShift e m a) 3 = addr (8 * count m a) := writeReg64_readReg64_same _ 3 (by decide) _
  have harg : reg (afterRequired e m a) 1 = addr a.list := by
    change reg (put (afterShift e m a) 4 (addr (required m a))) 1 = _
    rw [show reg (put (afterShift e m a) 4 (addr (required m a))) 1 = reg (afterShift e m a) 1 from
      writeReg64_readReg64_diff _ 4 1 _ (by decide)]
    change reg (put (countBranch e m a) 3 (addr (8 * count m a))) 1 = _
    rw [show reg (put (countBranch e m a) 3 (addr (8 * count m a))) 1 = reg (countBranch e m a) 1 from
      writeReg64_readReg64_diff _ 3 1 _ (by decide)]
    change reg (put (afterCount e m a) 3 (addr validatorLimit)) 1 = _
    rw [show reg (put (afterCount e m a) 3 (addr validatorLimit)) 1 = reg (afterCount e m a) 1 from
      writeReg64_readReg64_diff _ 3 1 _ (by decide)]
    change reg (put (afterFrame e) 2 (addr (count m a))) 1 = _
    rw [show reg (put (afterFrame e) 2 (addr (count m a))) 1 = reg (afterFrame e) 1 from
      writeReg64_readReg64_diff _ 2 1 _ (by decide)]
    change reg (put (savedFrame e) 29 (frame e)) 1 = _
    rw [show reg (put (savedFrame e) 29 (frame e)) 1 = reg e.state 1 from
      writeReg64_readReg64_diff _ 29 1 _ (by decide)]
    exact ha.argRegs 1 (by simp [argsList])
  have hshift : e.prog.evalInst (inst e c 6) (countBranch e m a) = afterShift e m a := by
    change e.prog.evalInst (Lantern.Proofs.ARM64.lantern_seen_size.lsl 3 2 3) (countBranch e m a) = _
    rw [Lantern.Proofs.ARM64.lantern_seen_size.lslStep _ _ _ _ 3 (by decide) (by decide)]
    change (put (countBranch e m a) 3 (reg (countBranch e m a) 2 <<< 3)).advancePC = _
    rw [hv2]
    have h : addr (count m a) <<< 3 = addr (8 * count m a) := by
      apply BitVec.eq_of_toNat_eq
      have hcount : count m a < 2 ^ 64 := by
        unfold count
        exact Zero.count_lt m ⟨a.countPtr, 0⟩
      rw [BitVec.toNat_shiftLeft, show (addr (count m a)).toNat = count m a from Nat.mod_eq_of_lt hcount]
      change (count m a <<< 3) % 2 ^ 64 = (8 * count m a) % 2 ^ 64
      rw [Nat.shiftLeft_eq, Nat.mul_comm]
    rw [h]
  have hreq : e.prog.evalInst (inst e c 7) (afterShift e m a) = afterRequired e m a := by
    change e.prog.evalInst (.addSubImm .W64 .ADD (r 4) (r 3) 24 false) (afterShift e m a) = _
    rw [addImm, hv3]
    have h : addr (8 * count m a) + 24#64 = addr (required m a) := by
      change addr (8 * count m a) + addr 24 = _
      simp only [addr, ← BitVec.ofNat_add, required, Nat.add_comm]
    change (put (afterShift e m a) 4 (addr (8 * count m a) + 24#64)).advancePC = _
    rw [h]
  have hw := frameReadWord e m a ha (show Fits a.list 8 from by have hh := he.listFits; have hs := he.headerFits; unfold Fits at hh ⊢; omega)
    (fun _ hp => .inr hp)
  have hsize : e.prog.evalInst (inst e c 8) (afterRequired e m a) = afterSize e m a := by
    change e.prog.evalInst (.ldr .W64 .X64 false (r 5) (.Offset (r 1) 0)) (afterRequired e m a) = _
    rw [loadWordStep _ _ _ _ (by rw [harg]; exact hw.1), harg]
    change (put (afterRequired e m a) 5 ((frameMem e).read64 (addr a.list))).advancePC = _
    rw [hw.2]
    have hh : u64At m a.list = a.extent := he.accurate
    rw [hh]
  have hcmp : e.prog.evalInst (inst e c 9) (afterSize e m a) = afterCmpCapacity e m a := by
    change e.prog.evalInst (.addSubShift .W64 .SUBS .xzr (r 5) (r 4) .LSL 0) (afterSize e m a) = _
    rw [compareStep]
    have hx : reg (afterSize e m a) 5 = addr a.extent := writeReg64_readReg64_same _ 5 (by decide) _
    have hy : reg (afterSize e m a) 4 = addr (required m a) :=
      (writeReg64_readReg64_diff _ 5 4 _ (by decide)).trans (writeReg64_readReg64_same _ 4 (by decide) _)
    rw [hx, hy]
  have hc : (afterCmpCapacity e m a).pstate.c = decide (required m a ≤ a.extent) := by
    change (AddWithCarry64 (addr a.extent) (~~~(addr (required m a))) true).2.c = _
    rw [Lantern.Proofs.ARM64.lantern_seen_size.cmpCarry, show (addr (required m a)).toNat = required m a from Nat.mod_eq_of_lt (required_fits hn)]
    have h : a.extent < 2 ^ 64 := by
      rw [← he.accurate]
      exact Zero.count_lt m ⟨a.list, 0⟩
    rw [show (addr a.extent).toNat = a.extent from Nat.mod_eq_of_lt h]
  have hj : e.prog.evalInst (inst e c 10) (afterCmpCapacity e m a) = capacityBranch e m a := by
    change e.prog.evalInst (.bCond .CC 40) (afterCmpCapacity e m a) = _
    rw [branchCC, hc, hp10, capacityBranch]
    have hj0 : pc e 10 + 40 = pc e 20 := by simp only [pc, BitVec.add_assoc]; rfl
    have hj1 : pc e 10 + 4 = pc e 11 := by simp only [pc, BitVec.add_assoc]; rfl
    by_cases hh : a.extent < required m a
    · rw [ite_eq_left hh, decide_eq_false_iff_not.mpr (Nat.not_le_of_gt hh)]
      exact congrArg (afterCmpCapacity e m a).setPC hj0
    · rw [ite_eq_right hh, decide_eq_true (Nat.le_of_not_gt hh)]
      exact congrArg (afterCmpCapacity e m a).setPC hj1
  have h6 := (Prefix.nil e (countBranch e m a)).push ha.running (fetch e hm hl ⟨6, by decide⟩ hp6) hshift rfl rfl
  have h7 := h6.push ha.running (fetch e hm hl ⟨7, by decide⟩ hp7) hreq rfl rfl
  have h8 := h7.push ha.running (fetch e hm hl ⟨8, by decide⟩ hp8) hsize rfl rfl
  have h9 := h8.push ha.running (fetch e hm hl ⟨9, by decide⟩ hp9) hcmp rfl rfl
  exact h9.push ha.running (fetch e hm hl ⟨10, by decide⟩ hp10) hj rfl rfl

end Lantern.Proofs.ARM64.lantern_zero_deltas
