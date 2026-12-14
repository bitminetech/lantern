import LanternReference.E1vSame

namespace Lantern.Reference.E1vMatch

open Lantern.Models Lantern.Contract
open ConsensusEquality (scalar root words)

abbrev Args := ConsensusEquality.Args
abbrev argsList := ConsensusEquality.argsList
abbrev Entry := ConsensusEquality.Entry 72

def value (m : Memory) (p : Nat) : EthLib.Consensus.Eth1Data :=
  ⟨root m (p+40),scalar m p,root m (p+8)⟩

def reference (l r : EthLib.Consensus.Eth1Data) : Nat := if l = r then 1 else 0

def ref (m : Memory) (a : Args) := reference (value m a.left) (value m a.right)

/-- The block conversion passed to ETHLIB's proposer. Its Eth1Block
    carries the deposit fields, while the execution layer supplies the hash. -/
def getEth1Data (b : EthLib.Consensus.Eth1Block) (hash : EthLib.Consensus.Root) :
    EthLib.Consensus.Eth1Data := ⟨b.depositRoot, b.depositCount, hash⟩

def block (m : Memory) (p : Nat) : EthLib.Consensus.Eth1Block :=
  ⟨scalar m (p+8), root m (p+56), scalar m (p+16)⟩

private theorem root_copy (m n : Memory) (l r : Nat)
    (h : ∀ i < 32, byteAt m (l+i) = byteAt n (r+i)) :
    root m l = root n r := by
  apply Vector.ext
  intro j hj
  simpa [root] using h j hj

private theorem count_copy (m n : Memory) (l r : Nat)
    (h : ∀ i < 8, byteAt m (l+i) = byteAt n (r+i)) :
    scalar m l = scalar n r := by
  unfold scalar SeenSize.ethRead
  congr 2
  apply Vector.ext
  intro j hj
  simpa using h j hj

/-- The caller rotates the vote into scratch space once. Block keys
    start at byte 16, omitting number and timestamp from the comparison. -/
theorem from_vote_and_block (m n : Memory) (a : Args) (vote b : Nat)
    (head : ∀ i < 40, byteAt n (a.left+i) = byteAt m (vote+32+i))
    (tail : ∀ i < 32, byteAt n (a.left+40+i) = byteAt m (vote+i))
    (key : ∀ i < 72, byteAt n (a.right+i) = byteAt m (b+16+i)) :
    ref n a = reference (E1vSame.value m vote) (getEth1Data (block m b) (root m (b+24))) := by
  unfold ref value E1vSame.value getEth1Data block
  rw [root_copy _ _ _ _ tail, count_copy n m a.left (vote+32) (fun i hi => head i (by omega)),
    root_copy n m (a.left+8) (vote+40) (by
      intro i hi
      simpa only [← Nat.add_assoc] using head (8+i) (by omega)),
    root_copy n m (a.right+40) (b+56) (by
      intro i hi
      simpa only [← Nat.add_assoc] using key (40+i) (by omega)),
    count_copy n m a.right (b+16) (fun i hi => key i (by omega)),
    root_copy n m (a.right+8) (b+24) (by
      intro i hi
      simpa only [← Nat.add_assoc] using key (8+i) (by omega))]
  <;> rfl

theorem value_eq (m : Memory) (l r : Nat) :
    value m l = value m r ↔ words m l r 9 = true := by
  rw [value, value, EthLib.Consensus.Eth1Data.mk.injEq, and_comm]
  simp only [
    ConsensusEquality.scalar_eq, ConsensusEquality.root_eq, words, Bool.and_eq_true,
    decide_eq_true_eq, and_true, Nat.add_assoc, and_assoc]
  <;> rfl

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if words m a.left a.right 9 then 1 else 0 := by
  simp only [ref,reference,value_eq]

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_e1v_match"
  entry := Entry
  readable := fun _ a x => Within a.left 72 x ∨ Within a.right 72 x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

/-- Both comparisons have identical read and write footprints. The
    permutation preserves equality, so every guarantee transfers. -/
theorem equal_of_comparison {isa : Isa} {bound : Memory → Args → Nat} {machine : Machine Args}
    (h : E1vSame.spec.Equal isa bound machine) : spec.Equal isa bound machine := by
  intro e m a entry admitted
  obtain ⟨terminates, correct⟩ := h e m a entry admitted
  refine ⟨terminates, fun f run exec => ?_⟩
  obtain ⟨g, returned⟩ := correct f run exec
  refine ⟨⟨?_, g.writes, g.reads, g.unchanged, g.rollback, g.noFailedEffects,
    g.calls, g.stack, g.steps, g.effects⟩, returned⟩
  change result m a run.status run.after
  unfold result
  rw [ref_eq, ← E1vSame.ref_eq]
  exact g.result

end Lantern.Reference.E1vMatch
