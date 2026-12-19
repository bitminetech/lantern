import LanternProofs.ConsolidationsSpan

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

structure Progress (m : Memory) (a : Args) (b : Memory) (xs : Array UInt64) : Prop where
  stored : Stored a xs b
  same : ∀ q, ¬Within (cell a 0) (8*a.validators) q → b q = m q

def Unchanged (m : Memory) (a : Args) (b : Memory) :=
  ∀ q, ¬Writable a q → b q = m q

theorem begin (he : Entry m a) : Progress m a m a.balances :=
  ⟨⟨he.size,he.balances⟩,fun _ _ => rfl⟩

theorem Progress.read (h : Progress m a b xs) (f : Input a p n) :
    readLE b p n = readLE m p n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte f.fit hl
  have := f.apart
  apply h.same
  unfold Within Apart at *
  omega

theorem Progress.frame (h : Progress m a b xs) : Unchanged m a b :=
  fun q hq => h.same q (fun w => hq (.inr (.inl w)))

theorem Progress.remaining (he : Entry m a) (h : Progress m a b xs) : Remaining a 0 b := by
  have n : u64At b (queueField a+8) = a.count :=
    (h.read (queueSpan he (off:=8) (by decide)).toInput).trans he.pendingCount
  refine ⟨⟨countLt he,n⟩,fun i hi => ?_⟩
  rw [Nat.zero_add]
  exact ⟨(h.read (ticketSpan he hi (off:=0) (by decide)).toInput).trans (he.queue i hi).1,
    (h.read (ticketSpan he hi (off:=8) (by decide)).toInput).trans (he.queue i hi).2⟩

theorem keep (wr : Wrote b c p 8 k) (fit : Fits n 8) (sep : Apart n 8 p 8) :
    u64At c n = u64At b n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply wr.frame
  unfold Within Apart at *
  omega


theorem Progress.put (he : Entry m a) (h : Progress m a b xs) (hi : i < a.validators)
    (wr : Wrote b c (cell a i) 8 k) :
    Progress m a c (xs.setIfInBounds i (UInt64.ofNat k)) := by
  refine ⟨⟨by simp [h.stored.1],fun j hj => ?_⟩,fun q hq => (wr.frame q ?_).trans (h.same q hq)⟩
  · by_cases eq : i = j
    · subst j
      have lt : i < xs.size := by rw [h.stored.1];exact hi
      have small : k < 2^64 := wr.value ▸ GetEligibleValidatorIndices.u64At_lt c _
      simp [bal,lt,UInt64.toNat_ofNat_of_lt' small]
      exact wr.value
    · rw [keep wr (cellSpan he hj).fit (by unfold cell Apart;omega),h.stored.2 j hj]
      simp [bal,eq]
  · unfold Within cell at *
    omega

theorem debitRead (he : Entry m a) (h : Progress m a b xs) (hi : i < a.count)
    (ne : src a i ≠ dst a i) (wr : Wrote b c (cell a (dst a i)) 8 (credit a i xs)) :
    u64At c (cell a (src a i)) = bal xs (src a i) := by
  rw [keep wr (cellSpan he (he.indices i hi).1).fit (by unfold cell Apart;omega)]
  exact h.stored.2 _ (he.indices i hi).1

theorem transfer (he : Entry m a) (h : Progress m a b xs) (hi : i < a.count)
    (ne : src a i ≠ dst a i) {d : Memory}
    (first : Wrote b c (cell a (dst a i)) 8 (credit a i xs))
    (second : Wrote c d (cell a (src a i)) 8 (debit a i xs)) :
    Progress m a d (transferred a i xs) := by
  have ready := (h.put he (he.indices i hi).2 first).put he (he.indices i hi).1 second
  have eq : transferred a i xs =
      (xs.setIfInBounds (dst a i) (UInt64.ofNat (credit a i xs))).setIfInBounds (src a i)
        (UInt64.ofNat (debit a i xs)) := by
    apply Array.ext (by simp [transferred])
    intro j h1 h2
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem h1,← Array.getElem?_eq_getElem h2]
    unfold transferred
    by_cases same : src a i = j
    · subst j
      simp [Array.getElem?_setIfInBounds,Ne.symm ne]
    · simp [Array.getElem?_setIfInBounds,same]
  rwa [eq]

end Lantern.Proofs.ProcessPendingConsolidations
