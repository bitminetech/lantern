import LanternProofs.BuilderPaymentsSpan

namespace Lantern.Proofs.ProcessBuilderPendingPayments

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal processBuilderPendingPayments
  getBuilderPaymentQuorumThreshold shiftPayments releasedPayments)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

def Unchanged (m : Memory) (a : Args) (b : Memory) :=
  ∀ q, ¬Writable a q → b q = m q

theorem Unchanged.push {v : Nat} (h : Unchanged m a b) (span : Output a p)
    (wr : Wrote b c p 8 v) : Unchanged m a c :=
  fun q nw => (wr.frame _ (fun w => nw (span.wr q w))).trans (h q nw)

theorem keep (wr : Wrote b c p 8 k) (fit : Fits n 8) (sep : Apart n 8 p 8) :
    u64At c n = u64At b n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply wr.frame
  unfold Within Apart at *
  omega


theorem lengthLe (a : Args) (n : Nat) : (indices a n).length ≤ n := by
  unfold indices
  simpa using List.length_filter_le (accepted a) (List.range n)

theorem indexLt (h : (indices a n)[j]? = some i) : j < n := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  have := lengthLe a n
  omega

theorem excluded (no : accepted a i ≠ true) : indices a (i+1) = indices a i := by
  simp [indices,List.range_succ,no]

theorem selected (yes : accepted a i = true) : indices a (i+1) = indices a i ++ [i] := by
  simp [indices,List.range_succ,yes]

structure Progress (m : Memory) (a : Args) (b : Memory) (i : Nat) : Prop where
  frame : Unchanged m a b
  released : Released a i b
  words : ∀ j, j < 14*slots a → u64At b (pay a j) = (a.words j).toNat

theorem begin (he : Entry m a) : Progress m a m 0 :=
  ⟨fun _ _ => rfl,by intro j i h;simp [indices] at h,he.words⟩

theorem Progress.skip (h : Progress m a b i) (no : accepted a i ≠ true) :
    Progress m a b (i+1) := by
  refine ⟨h.frame,?_,h.words⟩
  unfold Released
  rw [excluded no]
  exact h.released

theorem releaseKeep (he : Entry m a) (en : sufficient a) (le : i ≤ slots a)
    (h : Released a i b) (wr : Wrote b c p 8 k)
    (sep : Apart (entryAt a a.count) (40*(indices a i).length) p 8) :
    Released a i c := by
  intro j v hj t ht
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
  rw [keep wr (dstSpan he en (Nat.lt_of_lt_of_le (indexLt hj) le) ht).fit (by
    unfold Apart entryAt at *
    omega)]
  exact h _ _ hj _ ht

structure Copying (m : Memory) (a : Args) (b : Memory) (i j : Nat) : Prop
    extends Progress m a b i where
  copied : ∀ t, t < j →
    u64At b (entryAt a (a.count+(indices a i).length)+8*t) = (a.words (7*i+1+t)).toNat

theorem Progress.start (h : Progress m a b i) : Copying m a b i 0 :=
  ⟨h,fun t ht => (Nat.not_lt_zero t ht).elim⟩

theorem Copying.push (he : Entry m a) (en : sufficient a) (h : Copying m a b i j)
    (hi : i < slots a) (hj : j < 5)
    (wr : Wrote b c (entryAt a (a.count+(indices a i).length)+8*j) 8 (a.words (7*i+1+j)).toNat) :
    Copying m a c i (j+1) := by
  have lt := Nat.lt_of_le_of_lt (lengthLe a i) hi
  have := padding he
  refine ⟨⟨h.frame.push (dstSpan he en lt hj) wr,
    releaseKeep he en (Nat.le_of_lt hi) h.released wr (by unfold entryAt Apart;omega),?_⟩,?_⟩
  · intro k hk
    rw [keep wr (paySpan he hk).fit (by unfold entryAt pay Apart at *;omega)]
    exact h.words k hk
  · intro t ht
    by_cases eq : t = j
    · subst t;exact wr.value
    rw [keep wr (dstSpan he en lt (j:=t) (by omega)).fit (by unfold Apart;omega)]
    exact h.copied t (by omega)

theorem Copying.finish (h : Copying m a b i 5) (yes : accepted a i = true) :
    Progress m a b (i+1) := by
  refine ⟨h.frame,?_,h.words⟩
  intro j v hj t ht
  rw [selected yes] at hj
  by_cases lt : j < (indices a i).length
  · rw [List.getElem?_append_left lt] at hj
    exact h.released _ _ hj t ht
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.length_append,List.length_singleton] at bound
  have ej : j = (indices a i).length := by omega
  subst j
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hj
  have ev : i = v := Option.some.inj hj
  rw [← ev]
  exact h.copied t ht

end Lantern.Proofs.ProcessBuilderPendingPayments
