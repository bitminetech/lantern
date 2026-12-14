import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodeOutCount

open Lantern.Models Lantern.Contract EthLib.Base

/-- The owner supplies the extent of a complete prefix of the libp2p queue.
The byte length is independent of the number of events. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table a.bytes p ∨ Within a.query 8 p

/-- Each queued event starts with its inclusive, little-endian byte length. -/
def position (m : Memory) (a : Args) : Nat → Nat
  | 0 => 0
  | i+1 => let d := position m a i
           d + SeenSize.ethRead m (a.table + d) 8

def atIndex (m : Memory) (a : Args) (i : Nat) := a.table + position m a i

theorem next (m : Memory) (a : Args) (i : Nat) :
    position m a (i+1) = position m a i + u64At m (atIndex m a i) := by
  simp only [position,SeenSize.ethRead_eq,u64At,atIndex]

theorem nextIndex (m : Memory) (a : Args) (i : Nat) :
    atIndex m a i + u64At m (atIndex m a i) = atIndex m a (i+1) := by
  unfold atIndex
  rw [next,← Nat.add_assoc];rfl

/-- The prefix is partitioned by aligned records with room for the size word. -/
structure Prefix (m : Memory) (a : Args) (n : Nat) : Prop where
  last : position m a n = a.bytes
  valid : ∀ i, i < n → position m a i % 8 = 0 ∧ 8 ≤ u64At m (atIndex m a i)

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table a.bytes
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table a.bytes
  apartQuery : Apart a.out 8 a.query 8
  bytesEq : u64At m a.query = a.bytes
  complete : ∃ n, Prefix m a n

/-- Count records up to the first boundary at the given byte length. -/
def ref (m : Memory) (a : Args) :=
  ((List.range' 0 (a.bytes+1)).find? (fun i => position m a i == a.bytes)).getD 0

theorem bytesBound {m : Memory} {a : Args} (h : Entry m a) : a.bytes < 2^64 :=
  h.bytesEq ▸ SeenSize.u64At_lt m a.query

variable {m : Memory} {a : Args} {n : Nat}

theorem Prefix.le (h : Prefix m a n) : n ≤ a.bytes := by
  have aux (i : Nat) (hi : i ≤ n) : i ≤ position m a i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [next]
      have := (h.valid i (by omega)).2
      have := ih (by omega)
      omega
  exact h.last ▸ aux n (Nat.le_refl _)

theorem Prefix.bound (h : Prefix m a n) {i : Nat} (hi : i ≤ n) : position m a i ≤ a.bytes := by
  have mono (k : Nat) (hk : i ≤ k) : position m a i ≤ position m a k := by
    induction k with
    | zero => have : i = 0 := by omega
              rw [this];exact Nat.le_refl _
    | succ k ih =>
      by_cases eq : i = k+1
      · rw [eq];exact Nat.le_refl _
      rw [next];have := ih (by omega);omega
  exact Nat.le_trans (mono n hi) (Nat.le_of_eq h.last)

theorem Prefix.fit (h : Prefix m a n) {i : Nat} (hi : i < n) : position m a i + 8 ≤ a.bytes := by
  have := h.bound (i := i+1) hi
  rw [next] at this
  exact Nat.le_trans (Nat.add_le_add_left (h.valid i hi).2 _) this

theorem Prefix.ref_eq (h : Prefix m a n) : ref m a = n := by
  have aux (k i fuel : Nat) (hi : i+k = n) (hf : k < fuel) :
      (List.range' i fuel).find? (fun j => position m a j == a.bytes) = some n := by
    induction k generalizing i fuel with
    | zero =>
      cases fuel with
      | zero => omega
      | succ f =>
        have : i = n := by omega
        simp [List.range'_succ,this,h.last]
    | succ k ih =>
      cases fuel with
      | zero => omega
      | succ f =>
        have ne : position m a i ≠ a.bytes := by have := h.fit (by omega : i < n);omega
        simpa [List.range'_succ,ne] using ih (i+1) f (by omega) (by omega)
  unfold ref
  rw [aux n 0 (a.bytes+1) (by omega) (Nat.lt_succ_of_le h.le)]
  rfl

theorem Entry.prefix (h : Entry m a) : Prefix m a (ref m a) := by
  obtain ⟨n,hn⟩ := h.complete
  rw [hn.ref_eq];exact hn

theorem positionsAgree {m' : Memory} (h : Entry m a)
    (same : ∀ p, Within a.table a.bytes p → m p = m' p) :
    ref m a = ref m' a ∧ ∀ i, i ≤ ref m a → atIndex m a i = atIndex m' a i := by
  have sizes (i : Nat) (hi : i < ref m a) :
      u64At m (atIndex m a i) = u64At m' (atIndex m a i) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply same
    have fit := h.tableFit
    have := h.prefix.fit hi
    unfold Fits at fit
    unfold Within atIndex
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have pos (i : Nat) (hi : i ≤ ref m a) : position m a i = position m' a i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [next,next,sizes i hi]
      unfold atIndex
      rw [ih (by omega)]
  have pre : Prefix m' a (ref m a) := by
    refine ⟨(pos _ (Nat.le_refl _)).symm.trans h.prefix.last,?_⟩
    intro i hi
    have valid := h.prefix.valid i hi
    rw [sizes i hi] at valid
    unfold atIndex at valid ⊢
    rw [← pos i (by omega)]
    exact valid
  exact ⟨pre.ref_eq.symm,fun i hi => congrArg (a.table + ·) (pos i hi)⟩

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_out_count"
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

end Lantern.Reference.NodeOutCount
