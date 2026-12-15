import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ProduceSameData
import LanternReference.SeenSize

namespace Lantern.Reference.ProduceAttBits

open Lantern.Models Lantern.Contract EthLib.Base

/-- The caller selects the range. For the earlier forks it is just
the chosen row, and for Electra and later it is the whole draft. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  size : Nat
  out : Nat
  count : Nat
  deriving DecidableEq, Repr

def Args.stride (_ : Args) : Nat := 504

def argsList (a : Args) := [a.table,a.query,a.size,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*a.stride) p ∨ Within a.query 128 p ∨ Within a.size 8 p

def atIndex (a : Args) (i : Nat) := a.table + i*a.stride
def lengthAt (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex a i + 136)

def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

def draftLimit (p : Preset) : Nat :=
  (toEthLibPreset p).MAX_COMMITTEES_PER_SLOT.toNat * (toEthLibPreset p).SLOTS_PER_EPOCH.toNat

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 128
  sizeAligned : a.size % 8 = 0
  sizeFit : Fits a.size 8
  apartSize : Apart a.out 8 a.size 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*a.stride)
  apartQuery : Apart a.out 8 a.query 128
  countEq : u64At m a.size = a.count
  countFit : a.count ≤ draftLimit a.preset
  lengthFit : ∀ i < a.count, lengthAt m a i ≤ (toEthLibPreset a.preset).MAX_VALIDATORS_PER_COMMITTEE.toNat

/-- Compare the decoded ETHLIB AttestationData including both checkpoints.
The committee index, signature and bit storage are outside that key. -/
def ref (m : Memory) (a : Args) :=
  ((List.range' 0 a.count).map fun i =>
    if ProduceSameData.value m (atIndex a i) = ProduceSameData.value m a.query
    then lengthAt m a i else 0).sum

def same (m : Memory) (a : Args) (i d k : Nat) :=
  ConsensusEquality.words m (atIndex a i+d) (a.query+d) k

def search (m : Memory) (a : Args) (i n : Nat) :=
  ((List.range' i n).map fun j => if same m a j 0 16 then lengthAt m a j else 0).sum

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a 0 a.count := by
  simp only [ref,search,ProduceSameData.value_eq,same,Nat.add_zero]
  rfl

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = 0 := rfl

theorem more (m : Memory) (a : Args) (i n v : Nat) :
    v + search m a i (n+1) =
      (if same m a i 0 16 then v+lengthAt m a i else v) + search m a (i+1) n := by
  simp only [search,List.range'_succ,List.map_cons,List.sum_cons]
  split <;> simp [Nat.add_assoc]

theorem sameStep (m : Memory) (a : Args) (i d k : Nat) :
    same m a i d (k+1) =
      (decide (u64At m (atIndex a i+d) = u64At m (a.query+d)) && same m a i (d+8) k) := by
  simp only [same,ConsensusEquality.words,Nat.add_assoc]

theorem countLimit {m : Memory} {a : Args} (h : Entry m a) : a.count ≤ 2048 := by
  exact Nat.le_trans h.countFit (by cases a.preset <;> decide)

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m a.size

theorem lengthBound {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (lt : i < a.count) :
    lengthAt m a i ≤ 2048 :=
  Nat.le_trans (h.lengthFit i lt) (by cases a.preset <;> decide)

theorem searchBound {m : Memory} {a : Args} (he : Entry m a) (i n : Nat)
    (total : i+n = a.count) : search m a i n < 2^64 := by
  have small : search m a i n ≤ 2048*n := by
    induction n generalizing i with
    | zero => simp [empty]
    | succ n ih =>
      have := ih (i+1) (by omega)
      have len := lengthBound he (i := i) (by omega)
      rw [← Nat.zero_add (search m a i _), more]
      split <;> omega
  have := countLimit he
  omega

theorem fitAt {m : Memory} {a : Args} (_h : Entry m a) {i : Nat} (lt : i < a.count) :
    i*a.stride + 136 + 8 ≤ a.count*a.stride := by
  unfold Args.stride
  omega

theorem nextIndex (a : Args) (i : Nat) :
    atIndex a i + a.stride = atIndex a (i+1) := by
  simp only [atIndex,Nat.succ_mul,Nat.add_assoc]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

theorem rowAgree {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hm : ∀ p, Readable a p → m₁ p = m₂ p)
    (i : Nat) (lt : i < a.count) (d : Nat) (fit : d+8 ≤ 128) :
    u64At m₁ (atIndex a i+d) = u64At m₂ (atIndex a i+d) ∧
    u64At m₁ (a.query+d) = u64At m₂ (a.query+d) := by
  have t := he.tableFit
  have b := he.queryFit
  have f := fitAt he lt
  unfold Fits at t b
  constructor
  · apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    apply hm
    apply Or.inl
    unfold Within atIndex
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    apply hm
    apply Or.inr
    apply Or.inl
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_produce_att_bits"
  entry := Entry
  readable := fun _ a x => Readable a x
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

end Lantern.Reference.ProduceAttBits
