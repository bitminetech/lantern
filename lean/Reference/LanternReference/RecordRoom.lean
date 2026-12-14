import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.RecordRoom

open Lantern.Models Lantern.Contract EthLib.Base

/-- The Phase 0 state owner supplies the occupied extent of the current
attestations and the independently established capacity of the previous list. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  count : Nat
  cap : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query]

def Readable (a : Args) (p : Address) :=
  Within a.table a.bytes p ∨ Within a.query 16 p

/-- Each pending attestation starts with its inclusive, little-endian byte length. -/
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
  queryFit : Fits a.query 16
  bytesBound : a.bytes < 2^64
  countEq : u64At m a.query = a.count
  capEq : u64At m (a.query+8) = a.cap
  «prefix» : Prefix m a a.count

/-- Decode each inclusive record size with ETHLIB and compare the total
with the capacity of the previous list. -/
def ref (m : Memory) (a : Args) : Nat :=
  if SeenSize.ethRead m (a.query+8) 8 < position m a (SeenSize.ethRead m a.query 8)
  then Status.BUFFER_TOO_SMALL else Status.OK

def status (a : Args) := if a.cap < a.bytes then Status.BUFFER_TOO_SMALL else Status.OK

theorem ref_eq {m : Memory} {a : Args} (h : Entry m a) : ref m a = status a := by
  have read (p : Nat) : SeenSize.ethRead m p 8 = u64At m p := SeenSize.ethRead_eq m p 8
  simp only [ref,read,h.capEq,h.countEq,h.prefix.last,status]

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m a.query

theorem capBound {m : Memory} {a : Args} (h : Entry m a) : a.cap < 2^64 :=
  h.capEq ▸ SeenSize.u64At_lt m (a.query+8)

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

theorem positionsAgree {m' : Memory} (h : Entry m a)
    (same : ∀ p, Within a.table a.bytes p → m p = m' p) :
    ∀ i, i ≤ a.count → atIndex m a i = atIndex m' a i := by
  have sizes (i : Nat) (hi : i < a.count) :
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
  have pos (i : Nat) (hi : i ≤ a.count) : position m a i = position m' a i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [next,next,sizes i hi]
      unfold atIndex
      rw [ih (by omega)]
  exact fun i hi => congrArg (a.table + ·) (pos i hi)

def result (m : Memory) (a : Args) (code : Nat) (m' : Memory) : Prop :=
  code = ref m a ∧ m' = m

def spec : Spec Args where
  name := "lantern_record_room"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ _ _ => False
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => a.bytes ≤ a.cap
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a code m' he hs hr
  change a.bytes ≤ a.cap at hs
  have eq : code = ref m a := hr.1
  rw [eq,ref_eq (show Entry m a from he),status,ite_eq_right (by omega : ¬a.cap < a.bytes)]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.RecordRoom
