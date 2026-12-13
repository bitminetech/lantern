import LanternProofs.ARM64.lantern_merkle_add.Trace
import LanternProofs.ARM64.lantern_merkle_add.Odd

/-! Induct over the carry budget and compose the concrete tree update. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

theorem evenEvents_bound (e : Contract.Env) (a : Args) (level : Nat) (hash : List Event)
    (h : hash.length ≤ 9000) : (evenEvents e a level hash).length ≤ 9023 := by
  by_cases hc : level + 1 < MERKLE_DEPTH <;>
    simp [evenEvents, preHashEvents, copy32Events, callSetupEvents, digestCopyEvents, carryTailEvents, hc] <;> omega

set_option maxHeartbeats 500000 in
theorem runLoop
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (layout : HasLinkedCode e) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (branch : Vector Root MERKLE_DEPTH) (rem level size : Nat) (node : Root) (s : Arm64.State)
    (hrem : 0 < rem) (hbudget : level + rem = MERKLE_DEPTH)
    (hl : LoopInv e m a branch size level rem node s) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length ≤ 9023 * rem + 8 ∧
      TraceSafe e m a evs ∧ Returned e f ∧ f.readReg64 (.gpr 0#5) = 0#64 ∧
      HoldsU64 (fun p => f.mem.read8 p) a.tree (expectedSize m a.tree) ∧
      (∀ i : Fin MERKLE_DEPTH, HoldsRoot (fun p => f.mem.read8 p) (a.tree + 8 + 32 * i.val)
        (climbLoop branch level rem size node)[i]) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) := by
  have hDepth : MERKLE_DEPTH = 40 := rfl
  induction rem generalizing level size node s with
  | zero => omega
  | succ rem ih =>
    have hlevel : level < MERKLE_DEPTH := by omega
    by_cases hodd : size % 2 = 1
    · obtain ⟨f, evs, w, _, hlen, hallowed, _, returned, status, sizeResult, outside⟩ :=
        stepOdd e m a branch size level (rem + 1) node s layout hent hadm hl (by omega) (by omega) hodd
      exact ⟨f, evs, w, by omega, TraceSafe.ofAllowed layout hallowed, returned, status, sizeResult.1, sizeResult.2, outside⟩
    · have heven : size % 2 = 0 := by omega
      obtain ⟨t, hash, input, output, hw, hNew, inputSp, _, _, _, _, _, inputLen, hashBound, eShort, aShort, xShort⟩ :=
        stepEven e m a branch size level (rem + 1) node s layout hent hadm hl hlevel heven
      have hprefix := evenEvents_bound e a level hash (by exact hashBound)
      have hTraceHash := TraceSafe.short e m a input output hadm inputSp inputLen hash eShort aShort ⟨hash, xShort, rfl⟩
      have hTraceEven := TraceSafe.even e m a level layout hlevel hent hadm hash hTraceHash
      by_cases hNext : level + 1 < MERKLE_DEPTH
      · have hNew' : LoopInv e m a branch (size / 2) (level + 1) rem
            (EthLib.Consensus.DepositMerkleTree.hashPair branch[level] node) t := by
          simpa [hNext] using hNew
        obtain ⟨f, evs, wTail, hlen, hTraceTail, hRet, zero, sizeResult, branchResult, outside⟩ :=
          ih (level + 1) (size / 2) _ t (by omega) (by omega) hNew'
        exact ⟨f, _, hw.toDWalk wTail, by simp [List.length_append]; omega, hTraceEven.append hTraceTail, hRet, zero,
          sizeResult, by rw [climbLoop_step_even branch level rem size node hlevel heven]; exact branchResult, outside⟩
      · have hr0 : rem = 0 := by omega
        subst rem
        have hExit : t.pc = caller e + BitVec.ofNat 64 (4 * 49) := by
          have := hNew.pc
          simpa [hNext] using this
        obtain ⟨f, evs, wTail, _, hlen, hEpiAllowed, _, hmem, hRet, zero⟩ :=
          runEpilogue e layout e.state.sp t rfl hadm.stackBytes hadm.spAligned hadm.stackRoom
            hadm.stackPerm hNew.cl hNew.run hExit hNew.sp hNew.x18 hNew.perm hNew.saved29 hNew.saved30 hNew.saved
        have hTraceTail : TraceSafe e m a evs := TraceSafe.ofAllowed layout (fun ev hev =>
          let h := hEpiAllowed ev hev
          ⟨Or.inl h.1, fun acc ha i hi => Or.inl (h.2.1 acc ha i hi), by have := h.2.2; omega⟩)
        refine ⟨f, _, hw.toDWalk wTail, by simp [List.length_append]; omega, hTraceEven.append hTraceTail, hRet, zero, ?_, ?_, ?_⟩
        · rw [hmem]; exact hNew.sizeHolds
        · rw [hmem, climbLoop_step_even branch level 0 size node hlevel heven]
          exact hNew.branchHolds
        · intro p hnt hns
          rw [hmem, read8_of_cells_eq _ _ _ (hNew.out p hns hnt)]
          exact hadm.memory p

theorem runTreeEffect
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (layout : HasLinkedCode e) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.length ≤ 9023 * MERKLE_DEPTH + 27 ∧
      TraceSafe e m a evs ∧ Returned e f ∧ f.readReg64 (.gpr 0#5) = 0#64 ∧
      HoldsU64 (fun p => f.mem.read8 p) a.tree (expectedSize m a.tree) ∧
      (∀ i : Fin MERKLE_DEPTH, HoldsRoot (fun p => f.mem.read8 p) (a.tree + 8 + 32 * i.val)
        (expectedBranch m a.tree a.leaf)[i]) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) := by
  obtain ⟨s, prologue, wPro, _, hlenPro, hProAllowed, hl⟩ := runPrologue e m a layout hent hadm
  obtain ⟨f, evs, wLoop, hlen, hTraceLoop, hRet, zero, sizeResult, branchResult, outside⟩ :=
    runLoop e m a layout hent hadm _ MERKLE_DEPTH 0 _ _ s (by decide) (by decide) hl
  exact ⟨f, _, wPro.toDWalk wLoop, by simp [List.length_append, hlenPro]; omega, (TraceSafe.ofAllowed layout hProAllowed).append hTraceLoop, hRet, zero,
    sizeResult, branchResult, outside⟩

end Lantern.Proofs.ARM64.lantern_merkle_add
