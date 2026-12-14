import LanternProofs.ARM64.lantern_zero_deltas.Count

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem frameCodeLoaded (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) {prog : Program} (hl : prog.CodeLoaded e.state.mem)
    (apart : ∀ i < prog.code.length, ¬stack e (prog.base + addr i)) :
    prog.CodeLoaded (frameMem e) := by
  unfold Program.CodeLoaded at *
  refine ⟨hl.1, hl.2.1, fun i hi => ?_⟩
  obtain ⟨hb, hp, hf⟩ := hl.2.2 i hi
  refine ⟨(frameSafe e m a ha (apart i hi)).trans hb, ?_, ?_⟩
  · rw [frameMem, perm_write64, perm_write64]; exact hp
  · exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hf)

theorem codeApart (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) (c : BitVec 64) (hm : Match e c) :
    ∀ i < e.prog.code.length, ¬stack e (e.prog.base + addr i) := by
  have hbase : e.prog.base = e.base := by rw [hm.image]; rfl
  have hsize : e.prog.code.length = 92 := by
    rw [hm.image, ofWords_code_length]
    rfl
  rw [hbase, hsize]
  intro i hi hs
  apply (ha.stackApart _ hs).1
  unfold image
  rw [hm.textSize]
  have hf : e.base.toNat + 92 ≤ 2 ^ 64 := hm.textSize ▸ ha.placed
  have hi' : (addr i).toNat = i := Nat.mod_eq_of_lt (by omega)
  rw [Within, BitVec.toNat_add, hi', Nat.mod_eq_of_lt (by omega)]
  omega

theorem moveFromSP (p : Program) (s : State) (dst : Nat) (off : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD (r dst) .sp off false) s =
      (put s dst (s.sp + off.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    State.readReg64, r, argReg, put, addWithCarry64_false_res]

theorem moveWide (p : Program) (s : State) (dst : Nat) (v : BitVec 16) (shift : Nat) :
    p.evalInst (.moveWide .W64 .MOVZ (r dst) v shift) s =
      (put s dst ((v.zeroExtend 64) <<< shift)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg, put]

abbrev afterFrame (e : Env) := (put (savedFrame e) 29 (frame e)).advancePC
abbrev afterCount (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (afterFrame e) 2 (addr (count m a))).advancePC
abbrev afterLimit (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (afterCount e m a) 3 (addr validatorLimit)).advancePC
abbrev afterCmp (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ((afterLimit e m a).setPState
    (AddWithCarry64 (addr validatorLimit) (~~~(addr (count m a))) true).2).advancePC

def countEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) : List Event :=
  [e.mkEvent (inst e c 0) e.state, e.mkEvent (inst e c 1) (savedFrame e),
   e.mkEvent (inst e c 2) (afterFrame e), e.mkEvent (inst e c 3) (afterCount e m a),
   e.mkEvent (inst e c 4) (afterLimit e m a), e.mkEvent (inst e c 5) (afterCmp e m a)]

def countBranch (e : Env) (m : Lantern.Reference.Memory) (a : Args) : State :=
  (afterCmp e m a).setPC (if validatorLimit < count m a then pc e 18 else pc e 6)

theorem countPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) {c : BitVec 64}
    (ha : Admitted e m a) (he : Entry m a) (hm : Match e c) :
    Prefix e e.state (countBranch e m a) (countEvents e m a c) := by
  have hb : e.state.pc = e.base := by rw [ha.pc, hm.offset]; simp
  have hl := frameCodeLoaded e m a ha ha.loaded (codeApart e m a ha c hm)
  have hp1 : (savedFrame e).pc = pc e 1 := by simp [savedFrame, State.advancePC, State.setPC, hb, pc, addr]
  have hp2 : (afterFrame e).pc = pc e 2 := by
    change (savedFrame e).pc + 4 = pc e 2
    rw [hp1, pc, pc, BitVec.add_assoc]
    rfl
  have hp3 : (afterCount e m a).pc = pc e 3 := by
    change (afterFrame e).pc + 4 = pc e 3
    rw [hp2, pc, pc, BitVec.add_assoc]
    rfl
  have hp4 : (afterLimit e m a).pc = pc e 4 := by
    change (afterCount e m a).pc + 4 = pc e 4
    rw [hp3, pc, pc, BitVec.add_assoc]
    rfl
  have hp5 : (afterCmp e m a).pc = pc e 5 := by
    change (afterLimit e m a).pc + 4 = pc e 5
    rw [hp4, pc, pc, BitVec.add_assoc]
    rfl
  have harg : reg (afterFrame e) 0 = addr a.countPtr := by
    change reg (put (savedFrame e) 29 (frame e)) 0 = _
    rw [show reg (put (savedFrame e) 29 (frame e)) 0 = reg e.state 0 from
      writeReg64_readReg64_diff _ 29 0 _ (by decide)]
    exact ha.argRegs 0 (by simp [argsList])
  have hw := frameReadWord e m a ha he.countFits (fun p hp => .inl hp)
  have hload : e.prog.evalInst (inst e c 2) (afterFrame e) = afterCount e m a := by
    change e.prog.evalInst (.ldr .W64 .X64 false (r 2) (.Offset (r 0) 0)) (afterFrame e) = _
    rw [loadWordStep _ _ _ _ (by rw [harg]; exact hw.1), harg]
    change (put (afterFrame e) 2 ((frameMem e).read64 (addr a.countPtr))).advancePC = _
    have hn : u64At m a.countPtr = count m a := by unfold count; rfl
    rw [hw.2, hn]
  have hcmp : e.prog.evalInst (inst e c 4) (afterLimit e m a) = afterCmp e m a := by
    change e.prog.evalInst (.addSubShift .W64 .SUBS .xzr (r 3) (r 2) .LSL 0) (afterLimit e m a) = _
    rw [compareStep]
    have hx : reg (afterLimit e m a) 3 = addr validatorLimit := writeReg64_readReg64_same _ 3 (by decide) _
    have hy : reg (afterLimit e m a) 2 = addr (count m a) :=
      (writeReg64_readReg64_diff _ 3 2 _ (by decide)).trans (writeReg64_readReg64_same _ 2 (by decide) _)
    rw [hx, hy]
  have hc : (afterCmp e m a).pstate.c = decide (count m a ≤ validatorLimit) := by
    change (AddWithCarry64 (addr validatorLimit) (~~~(addr (count m a))) true).2.c = _
    rw [Lantern.Proofs.ARM64.lantern_seen_size.cmpCarry]
    have hz : count m a < 2 ^ 64 := by
      unfold count
      exact Zero.count_lt m ⟨a.countPtr, 0⟩
    have hn : (addr (count m a)).toNat = count m a := Nat.mod_eq_of_lt hz
    rw [hn]
    rfl
  have hj : e.prog.evalInst (inst e c 5) (afterCmp e m a) = countBranch e m a := by
    change e.prog.evalInst (.bCond .CC 52) (afterCmp e m a) = _
    rw [branchCC, hc, hp5, countBranch]
    have hj0 : pc e 5 + 52 = pc e 18 := by simp only [pc, BitVec.add_assoc]; rfl
    have hj1 : pc e 5 + 4 = pc e 6 := by simp only [pc, BitVec.add_assoc]; rfl
    by_cases hh : validatorLimit < count m a
    · rw [ite_eq_left hh, decide_eq_false_iff_not.mpr (Nat.not_le_of_gt hh)]
      exact congrArg (afterCmp e m a).setPC hj0
    · rw [ite_eq_right hh, decide_eq_true (Nat.le_of_not_gt hh)]
      exact congrArg (afterCmp e m a).setPC hj1
  have h0 := (Prefix.nil e e.state).push ha.running (fetch e hm ha.loaded ⟨0, by decide⟩ (by simpa [pc, addr] using hb))
    (saveFrameStep e m a ha c) rfl rfl
  have hframeMove : e.prog.evalInst (inst e c 1) (savedFrame e) = afterFrame e := by
    change e.prog.evalInst (.addSubImm .W64 .ADD (r 29) .sp 0 false) (savedFrame e) = _
    rw [moveFromSP]
    change (put (savedFrame e) 29 (frame e + 0#64)).advancePC = _
    rw [BitVec.add_zero]
  have h1 := h0.push ha.running (fetch e hm hl ⟨1, by decide⟩ hp1) hframeMove rfl rfl
  have h2 := h1.push ha.running (fetch e hm hl ⟨2, by decide⟩ hp2) hload rfl rfl
  have h3 := h2.push ha.running (fetch e hm hl ⟨3, by decide⟩ hp3)
    (show e.prog.evalInst (inst e c 3) (afterCount e m a) = afterLimit e m a from moveWide _ _ 3 256 32) rfl rfl
  have h4 := h3.push ha.running (fetch e hm hl ⟨4, by decide⟩ hp4) hcmp rfl rfl
  exact h4.push ha.running (fetch e hm hl ⟨5, by decide⟩ hp5) hj rfl rfl

end Lantern.Proofs.ARM64.lantern_zero_deltas
