import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeProduceFailAt

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 672
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  disjoint : Apart a.out 8 a.view 672

def Readable (a : Args) (p : Address) := Within a.view 672 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

/-- ETHLIB little-endian words from the selected NodeApi entry. Only a live
produceBlockV3 connection waiting on its payload should receive HTTP 500. -/
def ref (m : Memory) (a : Args) (_ : Nat) : Nat :=
  let connection := SeenSize.ethRead m a.view 8
  let op := SeenSize.ethRead m (a.view+8) 8
  let member := SeenSize.ethRead m (a.view+664) 8
  if connection ≠ 0 ∧ op = 63 ∧ member = 2 then 500 else 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 1, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_produce_fail_at"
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



theorem Entry.sub (he : Entry m a) {off : Nat} (h : off+8 ≤ 672) : Fits (a.view+off) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.align (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.view+off)%8 = 0 := by
  rw [Nat.add_mod,he.viewAligned,h]

theorem allowRead {off : Nat} (h : off+8 ≤ 672) {q : Address} (hp : Within (a.view+off) 8 q) :
    Readable a q := by
  unfold Readable Within at *;omega


theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 1) : Fits (cell a i) 8 := by
  have := he.outFit
  simp only [Fits,cell] at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 1) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  simp only [Writable,Within,cell] at *
  omega

theorem separated (_he : Entry m a) {i j : Nat} (hij : i < j) (_hj : j < 1) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [Apart,cell]
  omega

abbrev W := BitVec 64
def word (m : Memory) (p : Nat) := addr (u64At m p)
def failureCode (connection op member : W) : W :=
  if connection ≠ 0 ∧ op = 63 ∧ member = 2 then 500 else 0

def output (m : Memory) (a : Args) (_ : Nat) : W :=
  failureCode (word m a.view) (word m (a.view+8)) (word m (a.view+664))

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl


theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  have two (w : W) : w.toNat = 2 ↔ w = 2 := by bv_omega
  have api (w : W) : w.toNat = 63 ↔ w = 63 := by bv_omega
  have zero (w : W) : w.toNat = 0 ↔ w = 0 := by bv_omega
  simp only [ref,decode,two,api,ne_eq,zero,value,output,failureCode]
  split <;> rfl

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
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 1 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodeProduceFailAt
