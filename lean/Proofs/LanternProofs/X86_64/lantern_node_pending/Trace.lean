import LanternProofs.X86_64.lantern_node_pending.Complete

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def traceOps (p : Preset) (f : Fork) (n : Nat) : List Encoded :=
  (if active f then kindEntry :: scan f n (kinds f) else []) ++
  match select f n with
  | none => absentEntries f
  | some k => caseEntries p f k ++ (if k = .builderPayments then [] else descEntries f) ++ storeEntries f

theorem pathEq (e : Env) (m : Memory) (a : Args) :
    path e m a = locate e (traceOps a.preset a.fork (u64At m a.kind)) := rfl

def closesOps (ops : List Encoded) : Bool :=
  closes 0 (ops.map fun i => ((0 : Val), i.instr))

theorem closesCong (base : Val) (d : Nat) (ops : List Encoded) :
    closes d (ops.map fun i => (base + addr i.offset, i.instr)) =
    closes d (ops.map fun i => ((0 : Val), i.instr)) := by
  induction ops generalizing d with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, closes]
    split
    · cases d with
      | zero => simp
      | succ d => apply ih
    · split <;> apply ih

theorem scanLarge (f : Fork) (n : Nat) (hn : 4 < n) :
    scan f n (kinds f) = scan f 5 (kinds f) := by
  suffices ∀ ks : List Kind, scan f n ks = scan f 5 ks from this _
  intro ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk : k.number ≤ 4 := by cases k <;> decide
    have h₁ : n ≠ k.number := by omega
    have h₂ : 5 ≠ k.number := by omega
    simp [scan, h₁, h₂, ih]

theorem traceChecks (p : Preset) (f : Fork) (n : Nat) :
    closesOps (traceOps p f n) = true ∧
    ((traceOps p f n).map Encoded.instr).all (fun i => !isCall i) = true ∧
    (traceOps p f n).length ≤ (program p f).length := by
  by_cases h : 4 < n
  · have ht : traceOps p f n = traceOps p f 5 := by
      unfold traceOps
      rw [select_above f n h, select_above f 5 (by decide), scanLarge f n h]
    rw [ht]
    cases p <;> cases f <;> decide
  · have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> cases p <;> cases f <;> decide

theorem closesPath (e : Env) (m : Memory) (a : Args) : closes 0 (path e m a) = true := by
  rw [pathEq]
  unfold locate
  rw [closesCong]
  exact (traceChecks _ _ _).1

theorem pathSteps (e : Env) (m : Memory) (a : Args) : (path e m a).length ≤ stepBound m a := by
  rw [pathEq]
  simp only [locate, List.length_map, stepBound]
  exact (traceChecks _ _ _).2.2

theorem noCalls (e : Env) (m : Memory) (a : Args) :
    calls e (observe e.cpu ((path e m a).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have ix := observe_mem_snd hx
  rw [pathEq, locate, List.map_map] at ix
  have h := (traceChecks a.preset a.fork (u64At m a.kind)).2.1
  exact by simpa using List.all_eq_true.mp h _ ix

end Lantern.Proofs.X86_64.lantern_node_pending
