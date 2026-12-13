import LanternProofs.X86_64.lantern_merkle_add.Carry

/-! Functional state and return replay for the production x86-64 baseline. -/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Reference
open Lantern.Reference.MerkleAdd

private def carryCost : Nat := 14 + 64 + 17 + Crypto.X86_64.callSteps 64 + 10

def oddView (e : Env) (a : Args) (level : Nat) : PublicView :=
  ⟨[], frontierBytes e a level true, [], 19⟩

def loopView (e : Env) (a : Args) : Nat → Nat → Nat → PublicView
  | 0, _, _ => ⟨[], [], [], 0⟩
  | rem + 1, level, size =>
    if size % 2 = 1 then oddView e a level
    else if rem = 0 then evenView e a level false
    else (evenView e a level true).append (loopView e a rem (level + 1) (size / 2))

def entryView (e : Env) (m : Lantern.Reference.Memory) (a : Args) : PublicView :=
  (prologueView e a).append (loopView e a MERKLE_DEPTH 0 (expectedSize m a.tree))

set_option maxHeartbeats 1500000 in
/-- Replay the carry loop for every 64-bit count, including all 40 carries. -/
theorem runCarryLoop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (entry : spec.entry m a) (layout : HasLinkedCode e)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (bound : e.bound = 864) (branch : Vector Root MERKLE_DEPTH)
    (rem level size : Nat) (node : Root) (s : Cpu)
    (inv : LoopState e m a branch size level rem node s) :
    ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧ Returned e f ∧ f.ms = none ∧
      f.regs.get .rax = 0#64 ∧ HoldsU64 f.mem.read a.tree (expectedSize m a.tree) ∧
      (∀ i : Fin MERKLE_DEPTH, HoldsRoot f.mem.read (a.tree + 8 + 32 * i.val)
        (climbLoop branch level rem size node)[i]) ∧
      (∀ p, ¬Within a.tree TREE_BYTES p → ¬stack e p → f.mem.read p = e.cpu.mem.read p) ∧
      tr.length ≤ 19 + rem * carryCost ∧
      TraceSafe e m a (observe s (tr.map Prod.snd)) ∧
      publicView e s tr = loopView e a rem level size := by
  induction rem generalizing level size node s with
  | zero =>
    have := inv.rem_pos
    omega
  | succ rem ih =>
    by_cases odd : size % 2 = 1
    · obtain ⟨f, tr, run, closed, returned, live, status, count, tree, outside, len, stk, reads, writes, emptyCalls⟩ :=
        runOddExit e m a entry layout adm bound branch size level (rem + 1) node s inv odd
      refine ⟨f, tr, run, closed, returned, live, status, count, tree, outside,
        by rw [len]; omega, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [reads]; simp
        · intro p hp
          rw [writes] at hp
          simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
            or_false] at hp
          have levelFits : level < MERKLE_DEPTH := by have := inv.level_rem; have := inv.rem_pos; omega
          rcases hp with ⟨⟨d, rfl | rfl, h⟩, _⟩
          · exact accessWithinBuffer (off := 8 + 32 * level) (width := 16) entry.2.1 (by unfold TREE_BYTES MERKLE_DEPTH at *; omega) (by decide) (by simpa [Nat.add_assoc] using h)
          · exact accessWithinBuffer (off := 8 + 32 * level + 16) (width := 16) entry.2.1
              (by unfold TREE_BYTES MERKLE_DEPTH at *; omega) (by decide) (by simpa [Nat.add_assoc] using h)
        · rw [emptyCalls]; simp
        · intro x hx
          obtain ⟨lo, hi⟩ := stk x hx
          exact localStackDepth _ _ adm.stackFits.2 lo hi
      · rw [loopView, ite_eq_left odd]
        unfold publicView
        dsimp only
        rw [reads, writes, emptyCalls, len]
        rfl
    · have even : size % 2 = 0 := by omega
      have levelFits : level < MERKLE_DEPTH := by have := inv.level_rem; omega
      have body := runEvenCarry e m a entry layout adm bound branch size level (rem + 1)
        node s inv even
      rw [climbLoop_step_even branch level rem size node levelFits even]
      cases rem with
      | zero =>
        simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at body
        obtain ⟨f, tr, run, closed, returned, live, status, count, tree, outside, len, safe, shape⟩ := body
        refine ⟨f, tr, run, closed, returned, live, status, count, ?_, outside, ?_, safe, ?_⟩
        · simpa using tree
        · unfold carryCost
          simp only [Nat.zero_add, Nat.one_mul]
          omega
        · simpa [loopView, odd] using shape
      | succ rem =>
        have more : 1 < rem + 1 + 1 := by omega
        rw [ite_eq_left more] at body
        obtain ⟨mid, tr, run, balanced, len, safe, shape, next⟩ := body
        have nodeEq : branch[level]! = branch[level] := getElem!_pos branch level levelFits
        rw [nodeEq] at next
        have decrement : rem + 1 + 1 - 1 = rem + 1 := by omega
        rw [decrement] at next
        obtain ⟨f, tail, runTail, closeTail, returned, live, status, count, tree, outside, lenTail, tailSafe, tailShape⟩ :=
          ih (level + 1) (size / 2) _ mid next
        refine ⟨f, tr ++ tail, run.append runTail, (balanced tail).trans closeTail,
          returned, live, status, count, tree, outside, ?_, safe.runAppend run tailSafe, ?_⟩
        · change tr.length ≤ carryCost at len
          rw [List.length_append, Nat.succ_mul]
          omega
        · rw [publicView_append run, shape, tailShape]
          simp [loopView, odd]

set_option maxHeartbeats 1500000 in
/-- The physical return status and complete tree effect at the caller ABI. -/
theorem runTreeEffect (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (entry : spec.entry m a) (layout : HasLinkedCode e)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (bound : e.bound = 864) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ Returned e f ∧ f.ms = none ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ p, ¬Within a.tree TREE_BYTES p → ¬stack e p → f.mem.read p = e.cpu.mem.read p) ∧
      tr.length ≤ 18 + 19 + MERKLE_DEPTH * carryCost ∧
      TraceSafe e m a (observe e.cpu (tr.map Prod.snd)) ∧
      publicView e e.cpu tr = entryView e m a := by
  obtain ⟨s, prologue, ran, len, plain, safePrologue, prologueShape, state⟩ := startLoop e m a entry layout adm bound
  obtain ⟨f, tr, replay, closed, returned, live, status, count, branch, outside, steps, safeLoop, loopShape⟩ :=
    runCarryLoop e m a entry layout adm bound (readBranch m a.tree) MERKLE_DEPTH 0
      (expectedSize m a.tree) (rootAt m a.leaf) s state
  refine ⟨f, prologue ++ tr, ran.append replay, (closesPlain plain).trans closed, returned,
    live, ⟨by rw [status]; rfl, count, branch⟩, outside, ?_, safePrologue.runAppend ran safeLoop, ?_⟩
  · rw [List.length_append, len]
    omega
  · rw [publicView_append ran, prologueShape, loopShape]
    rfl

def linkedStepBound (_m : Lantern.Reference.Memory) (_a : Args) : Nat :=
  18 + 19 + MERKLE_DEPTH * carryCost

def linkedProject (e : Env) (f : Cpu) (trace : List (Val × Instr)) : Lantern.Contract.Run :=
  let obs := observe e.cpu (trace.map Prod.snd)
  { status := (f.regs.get .rax).toNat
    after := f.mem.read
    reads := fnDataBytes e false obs
    writes := fnDataBytes e true obs
    calls := calls e obs
    effects := []
    stack := stackUse e obs
    steps := trace.length }

def linkedMachine : Lantern.Contract.Machine Args :=
  { Contract.machine spec argsList HasLinkedCode with
    exec := fun e f run =>
      ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ run = linkedProject e f tr }

theorem linkedEqual : spec.Equal .x86_64 linkedStepBound linkedMachine := by
  intro e m a entry ⟨layout, adm, bound⟩
  obtain ⟨f, trace, replay, closed, returned, _, result, outside, steps, safe, _⟩ :=
    runTreeEffect e m a entry layout adm bound
  refine ⟨⟨f, linkedProject e f trace, trace, replay, closed, rfl⟩, ?_⟩
  intro f' projection ⟨trace', replay', closed', projected⟩
  obtain ⟨rfl, rfl⟩ := closes_unique replay closed replay' closed'
  rw [projected]
  refine ⟨{
    result := result
    writes := fun p hp => Or.inl (safe.writes p hp)
    reads := fun p hp => Or.inl (safe.reads p hp)
    unchanged := ?_
    rollback := ?_
    noFailedEffects := fun _ => rfl
    calls := safe.calls
    stack := stackUse_le_of_all e _ 864 safe.stack
    steps := steps
    effects := rfl }, returned⟩
  · intro p nt _ ns
    exact (outside p nt ns).trans (adm.memory _)
  · intro bad
    exact False.elim (bad result.1)

end Lantern.Proofs.X86_64.lantern_merkle_add
