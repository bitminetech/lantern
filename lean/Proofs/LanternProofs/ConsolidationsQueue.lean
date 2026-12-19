import LanternProofs.ConsolidationsMemory

namespace Lantern.Proofs.ProcessPendingConsolidations

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open EthLib.Consensus (Validator PendingConsolidation TransitionError AccessorError getCurrentEpoch
  getBalance getValidator decreaseBalance increaseBalance liftArith liftAccessor
  passPendingConsolidations processPendingConsolidations)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {xs ys : Array UInt64} {err : Nat} {p n i j k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
variable {d : Memory}

structure Shifting (m : Memory) (a : Args) (xs : Array UInt64) (k j : Nat) (b : Memory) : Prop where
  positive : 0 < k
  bound : k+j ≤ a.count
  frame : Unchanged m a b
  stored : Stored a xs b
  size : u64At b (queueField a+8) = a.count-k
  copied : ∀ n, n < j → u64At b (ticket a n) = src a (k+n) ∧ u64At b (ticket a n+8) = dst a (k+n)
  unread : ∀ n, k+j ≤ n → n < a.count → u64At b (ticket a n) = src a n ∧
    u64At b (ticket a n+8) = dst a n

theorem Unchanged.push {v : Nat} (h : Unchanged m a b) (span : Output a p)
    (wr : Wrote b c p 8 v) : Unchanged m a c :=
  fun q nw => (wr.frame _ (fun w => nw (span.wr q w))).trans (h q nw)

theorem Stored.keepWord {v : Nat} (he : Entry m a) (h : Stored a xs b)
    (sep : Apart p 8 (cell a 0) (8*a.validators)) (wr : Wrote b c p 8 v) :
    Stored a xs c := by
  refine ⟨h.1,fun l hl => ?_⟩
  rw [keep wr (cellSpan he hl).fit (by unfold cell Apart at *;omega)]
  exact h.2 l hl

theorem startShift (he : Entry m a) (h : Progress m a b xs) (pos : 0 < k) (le : k ≤ a.count)
    (wr : Wrote b c (queueField a+8) 8 (a.count-k)) :
    Shifting m a xs k 0 c ∧ u64At c (queueField a) = a.pending := by
  have := bounds he
  refine ⟨⟨pos,le,h.frame.push (countSpan he) wr,
    Stored.keepWord he h.stored (by unfold Apart cell queueField;omega) wr,wr.value,
    fun n hn => (Nat.not_lt_zero n hn).elim,fun n _ hn => ?_⟩,?_⟩
  · rw [keep wr (n:=ticket a n) (ticketSpan he hn (off:=0) (by decide)).fit (by unfold Apart ticket queueField;omega),
      keep wr (ticketSpan he hn (off:=8) (by decide)).fit (by unfold Apart ticket queueField;omega)]
    simpa using (h.remaining he).2 n hn
  · have fit := queueSpan he (off:=0) (by decide)
    rw [keep (n:=queueField a) wr fit.fit (by unfold Apart;omega)]
    exact (h.read fit.toInput).trans he.pendingOffset

theorem Shifting.second (he : Entry m a) (h : Shifting m a xs k j b) (lt : k+j < a.count)
    (w : Wrote b c (ticket a j) 8 (src a (k+j))) :
    u64At c (ticket a (k+j)+8) = dst a (k+j) := by
  rw [keep w (ticketSpan he lt (off:=8) (by decide)).fit (by unfold Apart ticket;omega)]
  exact (h.unread _ (Nat.le_refl _) lt).2

theorem Shifting.push (he : Entry m a) (h : Shifting m a xs k j b) (lt : k+j < a.count)
    (w : Wrote b c (ticket a j) 8 (src a (k+j)))
    (v : Wrote c d (ticket a j+8) 8 (dst a (k+j))) :
    Shifting m a xs k (j+1) d := by
  have := bounds he
  have hj : j < a.count := by omega
  have stable {q : Nat} (fit : Fits q 8) (sep : Apart q 8 (ticket a j) 16) :
      u64At d q = u64At b q := by
    rw [keep v fit (by unfold Apart at *;omega),keep w fit (by unfold Apart at *;omega)]
  have u := h.frame.push (copySpan he hj (off:=0) (by decide)) w
  have st := Stored.keepWord he h.stored (by unfold Apart ticket cell;omega) w
  refine ⟨h.positive,by omega,u.push (copySpan he hj (off:=8) (by decide)) v,
    Stored.keepWord he st (by unfold Apart ticket cell;omega) v,?_,?_,?_⟩
  · rw [stable (countSpan he).fit (by unfold Apart queueField ticket;omega)]
    exact h.size
  · intro n hn
    by_cases eq : j = n
    · subst n
      rw [keep v (n:=ticket a j) (ticketSpan he hj (off:=0) (by decide)).fit (by unfold Apart;omega)]
      exact ⟨w.value,v.value⟩
    · have small : n < a.count := by omega
      rw [stable (q:=ticket a n) (ticketSpan he small (off:=0) (by decide)).fit (by unfold Apart ticket;omega),
        stable (ticketSpan he small (off:=8) (by decide)).fit (by unfold Apart ticket;omega)]
      exact h.copied n (by omega)
  · intro n lo hn
    rw [stable (q:=ticket a n) (ticketSpan he hn (off:=0) (by decide)).fit (by unfold Apart ticket;omega),
      stable (ticketSpan he hn (off:=8) (by decide)).fit (by unfold Apart ticket;omega)]
    exact h.unread n (by omega) hn

theorem Shifting.finish (he : Entry m a) (h : Shifting m a xs k j b) (eq : k+j = a.count) :
    Remaining a k b :=
  ⟨⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) (countLt he),h.size⟩,fun i hi => h.copied i (by omega)⟩

theorem finish (he : Entry m a) (hs : Stored a xs b) (hq : Remaining a k b)
    (fr : Unchanged m a b) (wr : Wrote b c a.out 8 err) :
    Stored a xs c ∧ Remaining a k c ∧ Unchanged m a c := by
  have := bounds he
  have := he.stateOut
  refine ⟨Stored.keepWord he hs (by unfold Apart cell at *;omega) wr,
    ⟨⟨hq.1.1,?_⟩,fun j hj => ?_⟩,fr.push (outSpan he) wr⟩
  · rw [keep wr (countSpan he).fit (by unfold Apart queueField at *;omega)]
    exact hq.1.2
  · have lt : j < a.count := by omega
    rw [keep wr (n:=ticket a j) (ticketSpan he lt (off:=0) (by decide)).fit (by unfold Apart ticket at *;omega),
      keep wr (ticketSpan he lt (off:=8) (by decide)).fit (by unfold Apart ticket at *;omega)]
    exact hq.2 j hj

end Lantern.Proofs.ProcessPendingConsolidations
