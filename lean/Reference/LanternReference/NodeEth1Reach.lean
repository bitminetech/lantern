import EthLib.Consensus.HonestProposer
import LanternReference.SeenRootRoom

namespace Lantern.Reference.NodeEth1Reach

open Lantern.Models Lantern.Contract EthLib.Base

abbrev viewBytes : Nat := 16

/-- Two contiguous u64 fields of Config and a separate u64 output. -/
structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.view, a.out]

structure Entry (_m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view viewBytes
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outView : Apart a.out 8 a.view viewBytes

/-- Upper time bound in the EthLib candidate-block predicate, before adding the timestamp. -/
def checkedReach (seconds blocks : UInt64) : Except ArithError UInt64 := do
  let d ← Uint64.mulChecked seconds blocks
  Uint64.mulChecked d 2

/-- EthLib evaluates the upper bound only after the lower test succeeds.
    Preserve that order, including arithmetic errors in the two timestamp sums. -/
theorem candidateExact (cfg : EthLib.Consensus.Config) (timestamp periodStart : UInt64) :
    EthLib.Consensus.isCandidateBlock cfg timestamp periodStart =
      (do
        let d ← (Uint64.mulChecked cfg.SECONDS_PER_ETH1_BLOCK cfg.ETH1_FOLLOW_DISTANCE).mapError
          EthLib.Consensus.ProposerError.arith
        if (← (Uint64.addChecked timestamp d).mapError .arith) ≤ periodStart then
          let upper ← (checkedReach cfg.SECONDS_PER_ETH1_BLOCK cfg.ETH1_FOLLOW_DISTANCE).mapError .arith
          return periodStart ≤ (← (Uint64.addChecked timestamp upper).mapError .arith)
        else return false) := by
  unfold EthLib.Consensus.isCandidateBlock checkedReach
  cases h : Uint64.mulChecked cfg.SECONDS_PER_ETH1_BLOCK cfg.ETH1_FOLLOW_DISTANCE <;> rfl

theorem reach_ok (x y : UInt64) (h : x.toNat * y.toNat * 2 < 2 ^ 64) :
    checkedReach x y = .ok (UInt64.ofNat (x.toNat * y.toNat * 2)) := by
  have h₁ : x.toNat * y.toNat < 2 ^ 64 := by omega
  have hp : (x * y).toNat = x.toNat * y.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h₁]
  have ht : (x * y).toNat * (2 : UInt64).toNat < 2 ^ 64 := by rw [hp]; exact h
  unfold checkedReach
  rw [show Uint64.mulChecked x y = .ok (x * y) by simp [Uint64.mulChecked, h₁]]
  change Uint64.mulChecked (x * y) 2 = _
  rw [Uint64.mulChecked, ite_eq_left ht]
  apply congrArg Except.ok
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' h, UInt64.toNat_mul, Nat.mod_eq_of_lt ht, hp]
  rfl

theorem reach_overflow (x y : UInt64) (h : 2 ^ 64 ≤ x.toNat * y.toNat * 2) :
    checkedReach x y = .error .overflow := by
  unfold checkedReach
  by_cases h₁ : x.toNat * y.toNat < 2 ^ 64
  · have hp : (x * y).toNat = x.toNat * y.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h₁]
    have ht : ¬(x * y).toNat * (2 : UInt64).toNat < 2 ^ 64 := by rw [hp]; exact Nat.not_lt.mpr h
    rw [show Uint64.mulChecked x y = .ok (x * y) by simp [Uint64.mulChecked, h₁]]
    change Uint64.mulChecked (x * y) 2 = _
    rw [Uint64.mulChecked, ite_eq_right ht]
  · rw [show Uint64.mulChecked x y = .error .overflow by simp [Uint64.mulChecked, h₁]]
    rfl

abbrev readWord := SeenRootRoom.readWord

def ref (m : Memory) (a : Args) : Except ArithError UInt64 :=
  checkedReach (readWord m a.view) (readWord m (a.view + 8))

def seconds (m : Memory) (a : Args) : Nat := u64At m a.view * u64At m (a.view + 8) * 2

def outcome (r : Except ArithError UInt64) (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = (if r.isOk then Status.OK else Status.INVALID_OVERFLOW) ∧
  match r with
  | .ok v => HoldsU64 m' a.out v.toNat
  | .error .overflow => ∀ p, m' p = m p
  | .error _ => False

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  outcome (ref m a) m a status m'

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (h : seconds m a < 2 ^ 64) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (seconds m a) := by
  have he : ref m a = .ok (UInt64.ofNat (seconds m a)) := by
    unfold ref readWord
    rw [reach_ok _ _ (by rw [SeenRootRoom.readWord_nat, SeenRootRoom.readWord_nat]; exact h),
      SeenRootRoom.readWord_nat, SeenRootRoom.readWord_nat]
    rfl
  rw [result, he, outcome]
  change (status = Status.OK ∧ HoldsU64 m' a.out (UInt64.ofNat (seconds m a)).toNat) ↔ _
  rw [UInt64.toNat_ofNat_of_lt' h]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (h : 2 ^ 64 ≤ seconds m a) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW ∧ ∀ p, m' p = m p := by
  have he : ref m a = .error .overflow := by
    unfold ref readWord
    apply reach_overflow
    rw [SeenRootRoom.readWord_nat, SeenRootRoom.readWord_nat]
    exact h
  rw [result, he, outcome]
  rfl

def spec : Spec Args where
  name := "lantern_node_eth1_reach"
  entry := Entry
  readable := fun _ a x => Within a.view viewBytes x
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
  have hz : status = (if (ref m a).isOk then Status.OK else Status.INVALID_OVERFLOW) := h.1
  rw [hz]
  split <;> decide

end Lantern.Reference.NodeEth1Reach
