import LanternReference.RootLookup

namespace Lantern.Reference.NodeGossipHeld

open Lantern.Models Lantern.Contract

abbrev Args := RootLookup.Args
abbrev spec : Spec Args := { RootLookup.spec .seen with name := "lantern_node_gossip_held" }
abbrev ref := RootLookup.ref

theorem capacity : spec.CapacityRulesOutTooSmall := RootLookup.capacity .seen

/-- The owner supplies the Store block view only for a missing state. -/
def candidates (a : Args) (held : Bool) : Args :=
  { a with count := if held then 0 else a.count }

def known (m : Memory) (a : Args) : Prop :=
  ∃ i, i < a.count ∧ ConsensusEquality.root m (RootLookup.atIndex a i) =
    ConsensusEquality.root m a.query

private theorem search_iff (m : Memory) (a : Args) (i n : Nat)
    (bound : i+n < 2^64) :
    RootLookup.search m a i n ≠ RootLookup.missing ↔
      ∃ j, i ≤ j ∧ j < i+n ∧ RootLookup.hit m a j := by
  induction n generalizing i with
  | zero =>
    rw [RootLookup.empty]
    constructor
    · intro h; exact False.elim (h rfl)
    · rintro ⟨j,hj,hj',_⟩; omega
  | succ n ih =>
    rw [RootLookup.more]
    by_cases hit : RootLookup.hit m a i
    · rw [ite_eq_left hit]
      exact iff_of_true (by unfold RootLookup.missing; omega) ⟨i,Nat.le_refl _,by omega,hit⟩
    · rw [ite_eq_right hit,ih (i+1) (by omega)]
      constructor
      · rintro ⟨j,l,u,h⟩; exact ⟨j,by omega,by omega,h⟩
      · rintro ⟨j,l,u,h⟩
        have ne : i ≠ j := by intro eq; exact hit (eq.symm ▸ h)
        exact ⟨j,by omega,by omega,h⟩

/-- The caller's comparison with UINT64_MAX selects IGNORE exactly
when a Store block exists but the state needed for the check is absent. -/
theorem ignore_iff (m : Memory) (a : Args) (held : Bool) (bound : a.count < 2^64) :
    ref m (candidates a held) ≠ RootLookup.missing ↔ held = false ∧ known m a := by
  cases held with
  | true =>
    change RootLookup.search m (candidates a true) 0 0 ≠ RootLookup.missing ↔ _
    simp [RootLookup.empty]
  | false =>
    change RootLookup.search m a 0 a.count ≠ RootLookup.missing ↔ _
    rw [search_iff m a 0 a.count (by omega)]
    simp [known,RootLookup.key_eq]

end Lantern.Reference.NodeGossipHeld
