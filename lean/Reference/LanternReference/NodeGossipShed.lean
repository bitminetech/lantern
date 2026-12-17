import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeGossipShed

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out + i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 56
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 16
  disjoint : Apart a.out 16 a.view 56

def Readable (a : Args) (p : Address) := Within a.view 56 p
def Writable (a : Args) (p : Address) := Within a.out 16 p

/-- Retire a cached gossip state only after two slots and the last user.
Slot arithmetic is mathematical, including at the end of the u64 range. -/
def retire (now slot uses id : Nat) : Nat :=
  if slot + 2 ≤ now ∧ uses = 0 then id else 0

theorem eligible (now slot uses id : Nat) :
    retire now slot uses id ≠ 0 ↔ slot + 2 ≤ now ∧ uses = 0 ∧ id ≠ 0 := by
  unfold retire
  by_cases h : slot + 2 ≤ now <;> by_cases k : uses = 0 <;> simp [h,k]

def ref (m : Memory) (a : Args) (i : Nat) : Nat :=
  let read := fun p => SeenSize.ethRead m (a.view+p) 8
  let now := read 0
  if i = 0 then retire now (read 8) (read 16) (read 24)
  else if i = 1 then retire now (read 32) (read 40) (read 48)
  else 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 2, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_gossip_shed"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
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


theorem Entry.input (he : Entry m a) {i : Nat} (hi : i < 7) : Fits (a.view+i*8) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 2) : Fits (cell a i) 8 := by
  have := he.outFit
  unfold Fits at *
  unfold cell
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 2) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  unfold Writable
  simp only [cell,Within] at *
  omega

theorem separated {i j : Nat} (hij : i < j) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [cell,Apart]
  omega

def pick (now slot uses id : BitVec 64) : BitVec 64 :=
  if slot.toNat + 2 ≤ now.toNat ∧ uses = 0 then id else 0

theorem cutoff (now slot : BitVec 64) :
    slot.toNat + 2 ≤ now.toNat ↔ 2 ≤ now ∧ slot ≤ now - 2 := by
  have two : (2 : BitVec 64).toNat = 2 := rfl
  simp only [BitVec.le_def, BitVec.toNat_sub,two]
  omega

def word (m : Memory) (a : Args) (p : Nat) := addr (u64At m (a.view+p))

def value (m : Memory) (a : Args) (i : Nat) : Nat :=
  let r := word m a
  if i = 0 then (pick (r 0) (r 8) (r 16) (r 24)).toNat
  else if i = 1 then (pick (r 0) (r 32) (r 40) (r 48)).toNat
  else 0

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := by
  unfold value
  dsimp only
  split <;> first | exact BitVec.isLt _ | (split <;> first | exact BitVec.isLt _ | decide)

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  have rd (p : Nat) : (word m a p).toNat = u64At m (a.view+p) :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  have hz (p : Nat) : word m a p = 0 ↔ u64At m (a.view+p) = 0 := by
    rw [← BitVec.toNat_inj,rd];rfl
  simp only [ref,SeenSize.ethRead_eq,retire,value,pick,apply_ite BitVec.toNat,hz,rd]
  <;> rfl

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 2)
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
  have := he.wordFit (show j < 2 by omega)
  have sep := separated (a := a) (show j < n by omega)
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 2 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodeGossipShed
