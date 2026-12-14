import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.AppNameIs

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  left : Nat
  query : Nat
  right : Nat
  out : Nat
  count : Nat
  other : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.left,a.query,a.right,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.left a.count p ∨ Within a.query 16 p ∨ Within a.right a.other p

structure Entry (m : Memory) (a : Args) : Prop where
  leftFit : Fits a.left a.count
  rightFit : Fits a.right a.other
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 16
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartLeft : Apart a.out 8 a.left a.count
  apartRight : Apart a.out 8 a.right a.other
  apartQuery : Apart a.out 8 a.query 16
  countEq : u64At m a.query = a.count
  otherEq : u64At m (a.query+8) = a.other

/-- Compare ETHLIB's packed byte strings, including their lengths. -/
def packed (m : Memory) (p n : Nat) :=
  packBytes (Vector.ofFn (n := n) fun i => byteAt m (p + i.val))

def ref (m : Memory) (a : Args) : Nat :=
  if packed m a.left a.count = packed m a.right a.other then 1 else 0

def hit (m : Memory) (a : Args) (i : Nat) : Prop :=
  m (addr (a.left+i)) = m (addr (a.right+i))

instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by
  unfold hit
  infer_instance

def search (m : Memory) (a : Args) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if hit m a i then search m a (i+1) n else 0

theorem search_iff (m : Memory) (a : Args) (i n : Nat) :
    search m a i n = if ∀ j : Fin n, hit m a (i+j.val) then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [search]
  | succ n ih =>
    rw [search,ih]
    simp only [Fin.forall_fin_succ]
    by_cases h : hit m a i <;> simp [h,Nat.add_assoc,Nat.add_comm 1]

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if a.count = a.other then search m a 0 a.count else 0 := by
  unfold ref
  by_cases h : a.count = a.other
  · rw [ite_eq_left h,← h,search_iff]
    have eq : packed m a.left a.count = packed m a.right a.count ↔
        ∀ j : Fin a.count, hit m a (0+j.val) := by
      constructor
      · intro e j
        have ee := congrArg (fun b : ByteArray => b.data) e
        have x := congrArg (fun v : Array UInt8 => v[j.val]?) ee
        simp [packed,packBytes,j.isLt,byteAt] at x
        simpa [hit] using x
      · intro e
        unfold packed
        congr 1
        ext j hj
        simpa [byteAt,hit] using e ⟨j,hj⟩
    simp only [eq]
  · have ne : packed m a.left a.count ≠ packed m a.right a.other := by
      intro e
      exact h (by simpa [packed,packBytes,ByteArray.size] using congrArg ByteArray.size e)
    simp [ne,h]

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m a.query

theorem otherBound {m : Memory} {a : Args} (h : Entry m a) : a.other < 2^64 :=
  h.otherEq ▸ SeenSize.u64At_lt m (a.query+8)

theorem searchBound (m : Memory) (a : Args) (i n : Nat) : search m a i n < 2^64 := by
  rw [search_iff]
  split <;> decide

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_app_name_is"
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

end Lantern.Reference.AppNameIs
