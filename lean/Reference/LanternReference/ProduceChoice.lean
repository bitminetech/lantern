import EthLib.Consensus.BeaconApi.Produce
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.ProduceChoice

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out + i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 72
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  disjoint : Apart a.out 8 a.view 72

def Readable (a : Args) (p : Address) := Within a.view 72 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

abbrev radix : Nat := 2^64
abbrev ceiling : Nat := 2^256 - 1

def join (x y z w : Nat) := x + radix * (y + radix * (z + radix * w))

def choose (bid engine : Nat) (boost : UInt64) : Nat :=
  if engine < ceiling then
    if EthLib.Consensus.BeaconApi.preferLocalV3 engine bid boost then 0 else 1
  else 0

theorem saturated (bid engine : Nat) (boost : UInt64) :
    choose bid engine boost = if engine < min (boost.toNat * (bid / 100)) ceiling then 1 else 0 := by
  unfold choose EthLib.Consensus.BeaconApi.preferLocalV3
  simp only [decide_eq_true_eq]
  repeat' split
  all_goals omega

def ref (m : Memory) (a : Args) (_ : Nat) : Nat :=
  let r := fun p => SeenSize.ethRead m (a.view+p) 8
  choose (join (r 0) (r 8) (r 16) (r 24)) (join (r 32) (r 40) (r 48) (r 56)) (UInt64.ofNat (r 64))

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 1, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_produce_choice"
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


theorem Entry.input (he : Entry m a) {i : Nat} (hi : i < 9) : Fits (a.view+i*8) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 1) : Fits (cell a i) 8 := by
  have := he.outFit
  unfold Fits at *
  unfold cell
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 1) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  unfold Writable
  simp only [cell,Within] at *
  omega

theorem separated {i j : Nat} (hij : i < j) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [cell,Apart]
  omega

def word (m : Memory) (a : Args) (off : Nat) := addr (u64At m (a.view+off))

def value (m : Memory) (a : Args) (_ : Nat) : Nat :=
  let r := fun p => (word m a p).toNat
  let bid := join (r 0) (r 8) (r 16) (r 24)
  let engine := join (r 32) (r 40) (r 48) (r 56)
  if engine < min (r 64 * (bid / 100)) ceiling then 1 else 0

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := by
  unfold value
  dsimp only
  split <;> decide

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  have rd (p : Nat) : (word m a p).toNat = u64At m (a.view+p) :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  have boost : (UInt64.ofNat (u64At m (a.view+64))).toNat = u64At m (a.view+64) :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  simp only [ref,saturated,SeenSize.ethRead_eq,value,rd]
  exact congrArg (fun n => if join (u64At m (a.view+32)) (u64At m (a.view+40)) (u64At m (a.view+48))
    (u64At m (a.view+56)) < min (n * (join (u64At m (a.view+0)) (u64At m (a.view+8))
    (u64At m (a.view+16)) (u64At m (a.view+24)) / 100)) ceiling then 1 else 0) boost

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 1)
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
  have := he.wordFit (show j < 1 by omega)
  have sep := separated (a := a) (show j < n by omega)
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 1 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.ProduceChoice
