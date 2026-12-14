import LanternProofs.ARM64.lantern_node_pending.Dispatch

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def scan (e : Env) (n : Nat) : List Kind → List Event
  | [] => []
  | k :: ks => [atIndex e (compareIndex k) [], atIndex e (branchIndex k) []] ++
      (if n = k.number then [] else scan e n ks)

def prefixEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  if active a.fork then
    [kindEvent e a, atIndex e 1 []] ++
      (if u64At m a.kind = 0 then [] else scan e (u64At m a.kind) ((kinds a.fork).drop 1))
  else []

def scanTarget (p : Preset) (f : Fork) (n : Nat) (ks : List Kind) : Nat :=
  match ks.find? (fun k => n == k.number) with
  | some k => caseIndex p f k
  | none => absentIndex f

def route (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  match selected m a with
  | none => absentIndex a.fork
  | some k => caseIndex a.preset a.fork k

theorem findKind (f : Fork) (n : Nat) :
    (kinds f).find? (fun k => n == k.number) = select f n := by
  by_cases h : 4 < n
  · rw [select_above f n h]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    cases f <;> simp [kinds, available, Kind.since, forkToEthLib, Kind.number, h0, h1, h2, h3, h4]
  · have h' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases h' with rfl | rfl | rfl | rfl | rfl <;> cases f <;> decide

def TestPoint.reindex (p : TestPoint e m a i tr) (hi : i = j) (ht : tr = tr') :
    TestPoint e m a j tr' := hi ▸ ht ▸ p

inductive Chain (f : Fork) : Nat → List Kind → Prop
  | done : Chain f (absentIndex f) []
  | more (k : Kind) (ks : List Kind) (hk : available f k = true) (nz : k ≠ .deposits)
      (tail : Chain f (branchIndex k + 1) ks) :
      Chain f (compareIndex k) (k :: ks)

theorem realChain (f : Fork) (h : active f = true) : Chain f 2 ((kinds f).drop 1) := by
  cases f <;> try contradiction
  · exact .more .partialWithdrawals _ rfl (by decide) (.more .consolidations _ rfl (by decide) .done)
  · exact .more .partialWithdrawals _ rfl (by decide) (.more .consolidations _ rfl (by decide) .done)
  · exact .more .partialWithdrawals _ rfl (by decide) (.more .consolidations _ rfl (by decide)
      (.more .builderPayments _ rfl (by decide) (.more .builderWithdrawals _ rfl (by decide) .done)))

theorem walkChain (ha : Match e a) (chain : Chain a.fork i ks) (p : TestPoint e m a i tr) :
    Nonempty (TestPoint e m a (scanTarget a.preset a.fork (u64At m a.kind) ks)
      (tr ++ scan e (u64At m a.kind) ks)) := by
  induction chain generalizing tr with
  | done =>
    simpa [scanTarget, scan] using (show Nonempty (TestPoint e m a _ tr) from ⟨p⟩)
  | @more k rest hk nz tail ih =>
    obtain ⟨_, lookup, forward⟩ := compareAt a.preset a.fork k hk nz
    let c := comparePoint ha p hk nz
    have zf : c.pt.state.pstate.z = decide (u64At m a.kind = k.number) := by
      change (cmpState p.pt.state k).pstate.z = _
      simp only [cmpZero, p.kind, kindTest]
    let b := doBranch ha c lookup forward (fun _ => zf)
    by_cases hn : u64At m a.kind = k.number
    · have idx : (if u64At m a.kind = k.number then caseIndex a.preset a.fork k else branchIndex k + 1) =
          scanTarget a.preset a.fork (u64At m a.kind) (k :: rest) := by simp only [hn, scanTarget,
          List.find?_cons, beq_self_eq_true, ite_true]
      exact ⟨b.reindex idx (by simp only [scan, hn, ite_true, List.append_nil, List.append_assoc, List.singleton_append])⟩
    · have hh : (u64At m a.kind == k.number) = false := beq_false_of_ne hn
      let bt : TestPoint e m a (branchIndex k + 1)
          ((tr ++ [atIndex e (compareIndex k) []]) ++ [atIndex e (branchIndex k) []]) :=
        b.reindex (by simp only [hn, ite_false]) rfl
      obtain ⟨next⟩ := ih bt
      exact ⟨next.reindex (by simp only [scanTarget, List.find?_cons, hh, Bool.false_eq_true, ite_false])
        (by simp only [scan, hn, ite_false, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append])⟩

structure Routed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  pt : Point e (route m a) (prefixEvents e m a)
  mem : pt.state.mem = e.state.mem

theorem dispatch (ha : admitted e m a) (he : Entry m a) : Nonempty (Routed e m a) := by
  cases bit : active a.fork with
  | false =>
    have h (f : Fork) (bit : active f = false) : kinds f = [] := by
      cases f <;> (first | contradiction | decide)
    have k0 := h a.fork bit
    have hs : selected m a = none := by rw [selected, ← findKind, k0]; rfl
    have ho : 0 = route m a := by simp [route, hs, absentIndex, k0]
    exact ⟨⟨(enter ha).reindex ho (by simp [prefixEvents, bit]), rfl⟩⟩
  | true =>
    have h (f : Fork) (bit : active f = true) : kinds f = .deposits :: (kinds f).drop 1 := by
      cases f <;> (first | contradiction | decide)
    have ks := h a.fork bit
    obtain ⟨_, lookup, forward⟩ := activeAt a.preset a.fork bit
    let p := loadKind ha he bit
    let b := doBranch (k := .deposits) ha.1 p lookup forward (fun h => (h rfl).elim)
    by_cases hz : u64At m a.kind = 0
    · have hs : selected m a = some .deposits := by
        rw [selected, hz]
        change (if active a.fork then _ else _) = _
        simp [bit]
      refine ⟨⟨b.pt.reindex ?_ ?_, b.mem⟩⟩
      · simp [route, hs, hz, Kind.number]
      · simp only [prefixEvents, bit, ite_true, hz, ite_false] <;> rfl
    · have h0 : (u64At m a.kind == 0) = false := beq_false_of_ne hz
      have hs : ((kinds a.fork).drop 1).find? (fun k => u64At m a.kind == k.number) = selected m a := by
        rw [selected, ← findKind]
        symm
        calc
          _ = (.deposits :: (kinds a.fork).drop 1).find? _ := congrArg (List.find? _) ks
          _ = _ := by simp only [List.find?_cons, Kind.number, h0, Bool.false_eq_true, ite_false]
      let c : TestPoint e m a 2 [kindEvent e a, atIndex e 1 []] :=
        b.reindex (by simp only [Kind.number, hz, ite_false]; rfl) rfl
      obtain ⟨t⟩ := walkChain ha.1 (realChain a.fork bit) c
      refine ⟨⟨t.pt.reindex ?_ ?_, t.mem⟩⟩
      · unfold scanTarget route
        rw [hs]
        cases selected m a <;> rfl
      · simp only [prefixEvents, bit, ite_true, hz, ite_false] <;> rfl

end Lantern.Proofs.ARM64.lantern_node_pending
