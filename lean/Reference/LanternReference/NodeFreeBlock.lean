import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeFreeBlock

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) : Nat → Nat
  | 0 => a.out
  | j+1 => a.view+j*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 96
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  disjoint : Apart a.out 8 a.view 96

def Readable (a : Args) (p : Address) := Within (a.view+72) 8 p
def Writable (a : Args) (p : Address) := Within a.out 8 p ∨ Within a.view 96 p

/-- Return the old opaque ID using ETHLIB little-endian decoding, and
mark the roots and slot absent, remove both IDs and mark the block free.
A zero ID needs no release. -/
def ref (m : Memory) (a : Args) : Nat → Nat
  | 0 => SeenSize.ethRead m (a.view+72) 8
  | j+1 => if j < 9 then 2^64-1 else if j = 11 then 9 else 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 13, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_free_block"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.view 96
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

variable {a : Args} {m m' m'' : Memory}

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st f _ _ h
  rw [show st = Status.OK from h.1]
  decide


theorem Entry.input (he : Entry m a) : Fits (a.view+72) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 13) : Fits (cell a i) 8 := by
  cases i with
  | zero => exact he.outFit
  | succ i =>
    have := he.viewFit
    simp only [cell,Fits] at *
    omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  cases i <;> simp [cell,Nat.add_mod,he.viewAligned,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 13) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  cases i with
  | zero => exact Or.inl hq
  | succ i =>
    right
    simp only [cell,Within] at *
    omega

theorem separated (he : Entry m a) {i j : Nat} (hij : i < j) (hj : j < 13) :
    Apart (cell a i) 8 (cell a j) 8 := by
  have := he.disjoint
  cases i <;> cases j <;> simp only [cell,Apart] at * <;> omega

def value (m : Memory) (a : Args) : Nat → Nat
  | 0 => u64At m (a.view+72)
  | j+1 => if j < 9 then 0xffffffffffffffff else if j = 11 then 9 else 0

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := by
  cases i with
  | zero => exact SeenSize.u64At_lt _ _
  | succ j => simp only [value];split <;> first | decide | split <;> decide

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  cases i <;> simp [ref,value,SeenSize.ethRead_eq,u64At]

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 13)
    (store : HoldsU64 m'' (cell a n) (value m a n))
    (outside : ∀ q, ¬Within (cell a n) 8 q → m'' q = m' q) :
    Filled m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetWrite hn hw))).trans (hc.frame q h)
  intro j hj
  by_cases e : j = n
  · subst j;exact store
  have h := hc.words j (by omega)
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply outside
  have := he.wordFit (show j < 13 by omega)
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 13 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodeFreeBlock
