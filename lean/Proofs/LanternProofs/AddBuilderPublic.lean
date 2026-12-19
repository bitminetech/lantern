import LanternProofs.AddBuilderScan

namespace Lantern.Proofs.AddBuilderToRegistry
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open GetIndexForNewBuilder (findRem)
variable {m n : Memory} {a : Args}

structure Matching (m n : Memory) (a : Args) : Prop where
  clock : now m a = now n a
  epochs : ∀ i, i < a.count → due m a i = due n a i
  balances : ∀ i, i < a.count → funds m a i = funds n a i

theorem matching (he : Entry m a) (agree : ∀ p, Readable a p → m p = n p) :
    Matching m n a := by
  have eq (p : Nat) (h : Span a p) : u64At m p = u64At n p :=
    GetMaxPayloadGasLimit.readLE_congr (fun i hi => agree _ (h.rd _ (atByte h.fit hi)))
  constructor
  · unfold now GetIndexForNewBuilder.currentEpoch
    exact congrArg (· / GetIndexForNewBuilder.slotsPerEpoch a.preset) (eq _ (slotSpan he))
  · exact fun i hi => eq _ (itemSpan he hi (.inr rfl))
  · exact fun i hi => eq _ (itemSpan he hi (.inl rfl))

theorem Matching.same (h : Matching m n a) (he : Entry m a) (hf : Entry n a) :
    index m a = index n a := by
  have aux (idx k : Nat) (bd : idx+k = a.count) :
      findRem m a.scan idx k = findRem n a.scan idx k := by
    induction k generalizing idx with
    | zero => rw [findRem,findRem]
    | succ k ih =>
      have hi : idx < a.count := by omega
      rw [scanStep he,scanStep hf,h.epochs idx hi,h.clock,h.balances idx hi,ih (idx+1) (by omega)]
  exact he.indexEq.trans ((aux _ _ (Nat.zero_add _)).trans hf.indexEq.symm)

end Lantern.Proofs.AddBuilderToRegistry
