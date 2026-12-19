import LanternProofs.BuilderPaymentsQuorum

namespace Lantern.Proofs.ProcessBuilderPendingPayments

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open EthLib.Consensus (BuilderPendingPayment BuilderPendingWithdrawal processBuilderPendingPayments
  getBuilderPaymentQuorumThreshold shiftPayments releasedPayments)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


abbrev per (a : Args) := (GetTotalActiveBalance.toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat

theorem first (m : Memory) (a : Args) :
    ((initial m a).builderPendingPayments (by decide)).elements.toList.take (per a) =
      (List.range (slots a)).map (payment a) := by
  change (Vector.ofFn (fun i : Fin (2*per a) => payment a i.val)).toList.take _ = _
  rw [Vector.toList_ofFn]
  apply List.ext_getElem
  · simp [per,slotsEq,Nat.min_eq_left (show slots a ≤ 2*slots a by omega)]
  · intro i hi hi'
    simp

theorem releases (m : Memory) (a : Args) {v : UInt64} (eq : v.toNat = quorum a) :
    releasedPayments ((initial m a).builderPendingPayments (by decide)).elements.toList (per a) v =
      (indices a (slots a)).map fun i => (payment a i).withdrawal := by
  rw [releasedPayments,first,List.filter_map,List.map_map]
  have filt : ((fun x : BuilderPendingPayment => decide (v ≤ x.weight)) ∘ payment a) = accepted a := by
    funext j
    change decide (v ≤ a.words (7*j)) = decide (quorum a ≤ (a.words (7*j)).toNat)
    exact decide_eq_decide.mpr (by rw [UInt64.le_iff_toNat_le,eq])
  rw [filt]
  rfl

theorem shifts (m : Memory) (a : Args) (i : Fin (2*per a)) :
    (shiftPayments ((initial m a).builderPendingPayments (by decide))).elements[i] =
    if i.val < slots a then payment a (i.val+slots a) else BuilderPendingPayment.empty := by
  have val : per a = slots a := slotsEq a
  change (Vector.ofFn (fun j : Fin (2*per a) => if h : j.val < per a then
    (Vector.ofFn fun n : Fin (2*per a) => payment a n.val)[j.val + per a]'(by omega)
    else BuilderPendingPayment.empty))[i.val] = _
  rw [Vector.getElem_ofFn]
  dsimp only
  split
  · rw [Vector.getElem_ofFn]
    simp only [val]
    split <;> first | rfl | omega
  · split <;> first | rfl | omega

theorem agreement (he : Entry m a) (ok : total a < 2^64) : Agreement m a := by
  obtain ⟨v,h,eq⟩ := qOk he ok
  unfold Agreement
  simp only [ref,processBuilderPendingPayments,h,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl,congrArg (fun l => old m a ++ List.toArray l) (releases m a eq),shifts m a⟩

end Lantern.Proofs.ProcessBuilderPendingPayments
