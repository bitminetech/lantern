import LanternProofs.ARM64.lantern_zero_deltas.Observe

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem regSetPC (s : State) (p : BitVec 64) (k : Nat) :
    reg (s.setPC p) k = reg s k := rfl

theorem regSetFlags (s : State) (ps : Arm64.PState) (k : Nat) :
    reg (s.setPState ps) k = reg s k := rfl

theorem regSetSP (s : State) (p : BitVec 64) (k : Nat) :
    reg (s.writeReg64 .sp p) k = reg s k := rfl

theorem entryCountPreserved (e : Env) (m : Lantern.Reference.Memory) (a : Args) (k : Nat)
    (hk : 18 ≤ k) (hk' : k ≤ 28) : reg (countBranch e m a) k = reg e.state k := by
  simp (disch := omega) only [countBranch, afterCmp, afterLimit, afterCount, afterFrame, savedFrame,
    regAdvance, regSetPC, regSetFlags, regSetSP, regSetMem, regPutOther]

theorem checkedCapacityPreserved (e : Env) (m : Lantern.Reference.Memory) (a : Args) (k : Nat)
    (hk : 18 ≤ k) (hk' : k ≤ 28) : reg (capacityBranch e m a) k = reg e.state k := by
  simp (disch := omega) only [capacityBranch, afterCmpCapacity, afterSize, afterRequired, afterShift,
    regAdvance, regSetPC, regSetFlags, regPutOther, entryCountPreserved e m a k hk hk']

theorem leafEntryPreserved (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (k : Nat) (hk : 18 ≤ k) (hk' : k ≤ 28) :
    reg (inLeaf e m a c) k = reg e.state k := by
  simp (disch := omega) only [inLeaf, atCall, afterArg0, afterStage, afterPublish, afterOffset, regAdvance,
    regSetPC, regSetMem, regPutOther, checkedCapacityPreserved e m a k hk hk']

theorem returnRegOther (e : Env) (s : State) (k : Nat) (hk : k ≤ 28) :
    reg (returnedState e s) k = reg s k := by
  simp (disch := omega) only [regSetPC, regAdvance, regSetSP, regPutOther]

theorem returnedFrom (e : Env) (s : State)
    (hkeep : ∀ k, 18 ≤ k → k ≤ 28 → reg s k = reg e.state k)
    (hf : (s.vregs, s.fpsr) = (e.state.vregs, e.state.fpsr)) :
    machine.returned e (returnedState e s) := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, hf⟩
  · intro k hk h29
    by_cases he : k = 29
    · subst k
      simp only [regSetPC, regAdvance, regPutOther _ 30 29 _ (by decide), regPutSame _ 29 _ (by decide)]
    · exact (returnRegOther e s k (by omega)).trans (hkeep k (by omega) (by omega))
  · exact (returnRegOther e s 18 (by decide)).trans (hkeep 18 (by decide) (by decide))

structure Outcome (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) (f : State) : Prop where
  walks : DWalk e.prog e.mkEvent 0 e.state f (canonicalTrace e m a c)
  result : result m a (reg f 0).toNat f.mem.read8
  unchanged : ∀ p, ¬writable m a p → ¬stack e p → f.mem.read8 p = m p
  returned : machine.returned e f

theorem failedResult (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    {s : State} (hm : s.mem = frameMem e) (hs : (reg s 0).toNat = expectedStatus m a)
    (hf : (reg s 0).toNat ≠ Status.OK) :
    result m a (reg (returnedState e s) 0).toNat (returnedState e s).mem.read8 := by
  have hreg := returnRegOther e s 0 (by decide)
  rw [hreg]
  refine ⟨hs, ?_⟩
  rw [ite_eq_right hf]
  intro p hp
  change s.mem.read8 p = m p
  rw [hm]
  exact (frameSafe e m a ha (fun hst => (ha.stackApart p hst).2.2 hp)).trans (ha.memory p)

theorem evaluate (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c) : ∃ f, Outcome e m a c f := by
  by_cases hn : validatorLimit < count m a
  · let s := invalidJoin e m a
    refine ⟨returnedState e s, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [← observeInvalid e m a ha hm hn]
      exact invalidWalk e m a he ha hm hn
    · have h0 : reg s 0 = 70 := by
        simp only [s, regSetPC, regAdvance, regPutSame _ 0 _ (by decide)]
      apply failedResult e m a ha rfl
      · rw [h0, expectedStatus, ite_eq_left hn]
        rfl
      · rw [h0]
        decide
    · intro p _ hs
      exact (frameSafe e m a ha hs).trans (ha.memory p)
    · apply returnedFrom e s _ rfl
      intro k hk hk'
      simp (disch := omega) only [s, regSetPC, regAdvance, regPutOther,
        entryCountPreserved e m a k hk hk']
  · have hn' := Nat.le_of_not_lt hn
    by_cases hc : a.extent < required m a
    · let s := shortJoin e m a
      refine ⟨returnedState e s, ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [← observeShort e m a ha hm hn' hc]
        exact shortWalk e m a he ha hm hn' hc
      · have h0 : reg s 0 = 1 := by
          simp only [s, regAdvance, regPutSame _ 0 _ (by decide)]
        apply failedResult e m a ha rfl
        · rw [h0, expectedStatus, ite_eq_right hn, ite_eq_left hc]
          rfl
        · rw [h0]
          decide
      · intro p _ hs
        exact (frameSafe e m a ha hs).trans (ha.memory p)
      · apply returnedFrom e s _ rfl
        intro k hk hk'
        simp (disch := omega) only [s, regAdvance, regPutOther,
          checkedCapacityPreserved e m a k hk hk']
    · have hs : sufficient m a := Nat.le_of_not_lt hc
      obtain ⟨f, hw, hg, hr, hfloat, hmeta⟩ := leafEval e m a he hm ha hn' hs
      have hzero : (reg f 0).toNat = Status.OK := hg.result.1
      refine ⟨returnedState e (afterJoin e f), ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [← observeSuccess e m a ha hm hn' hs hr]
        exact finishSuccessful e m a he hm ha hn' hs hw hr hg.result.2.2 hmeta
      · have hh := returnRegOther e (afterJoin e f) 0 (by decide)
        rw [hh, regSetPC, hzero]
        apply successfulResult e m a he ha hn' hs
        have hg' := hg.result
        change Zero.result (staged e m a) (leafArgs e a) (reg f 0).toNat f.mem.read8 at hg'
        rwa [hzero] at hg'
      · intro p hp hsp
        have hp' : ¬Zero.writable (staged e m a) (leafArgs e a) p :=
          fun hz => hp (payloadSubset m a hs ((leafWritable e m a ha he hs hn' _).mp hz))
        exact (hg.result.2.2 p hp').trans ((callSafe e m a ha he hs hsp hp).trans (ha.memory p))
      · apply returnedFrom e (afterJoin e f)
        · intro k hk hk'
          rw [regSetPC, ← leafEntryPreserved e m a c k hk hk']
          by_cases h18 : k = 18
          · subst k
            exact hr.2.2.2
          · exact hr.2.2.1 k (by omega) (by omega)
        · exact hfloat

end Lantern.Proofs.ARM64.lantern_zero_deltas
