import EthLib.Base.Proofs.ByteOrder
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeTypeOfKind

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  table : Nat
  out : Nat
  bits : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.table,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

def loc (a : Args) := a.table + a.bits * 8

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 8
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table 272
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  apart : Apart a.out 8 a.view 8
  separate : Apart a.out 8 a.table 272

  group : u64At m a.view = a.bits
  small : a.bits < 34

def Readable (a : Args) (p : Address) := Within a.view 8 p ∨ Within a.table 272 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

abbrev W := BitVec 64

def ref (m : Memory) (a : Args) (_ : Nat) :=
  SeenSize.ethRead m (a.table + SeenSize.ethRead m a.view 8 * 8) 8

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 1, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_type_of_kind"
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



theorem Entry.locBound (he : Entry m a) : a.bits * 8 + 8 ≤ 272 := by
  have := he.small
  omega

theorem Entry.locFit (he : Entry m a) : Fits (loc a) 8 := by
  have := he.tableFit
  have := he.locBound
  unfold Fits loc at *
  omega

theorem Entry.locAligned (he : Entry m a) : loc a % 8 = 0 := by
  simp [loc,Nat.add_mod,he.tableAligned]

theorem Entry.tableRead (he : Entry m a) {q : Address} (h : Within (loc a) 8 q) : Readable a q := by
  have := he.locBound
  right
  unfold Within loc at *
  omega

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

def value (m : Memory) (a : Args) (_ : Nat) := u64At m (loc a)

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := by
  exact SeenSize.u64At_lt ..

theorem agrees (he : Entry m a) : ref m a = value m a := by
  funext i
  have rd (p : Nat) : SeenSize.ethRead m p 8 = u64At m p := by
    rw [SeenSize.ethRead_eq];rfl
  simp only [ref,rd,he.group,value,loc]

theorem tableAddr (he : Entry m a) :
    addr a.table + (addr a.bits <<< 3) = addr (loc a) := by
  have off : addr a.bits <<< 3 = addr (a.bits * 8) := by
    have bits : (addr a.bits).toNat = a.bits := Nat.mod_eq_of_lt (by have := he.small;omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,bits,Nat.shiftLeft_eq]
    rfl
  rw [off,← BitVec.ofNat_add];rfl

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

theorem Filled.finish (hc : Filled m a 1 m') (he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees he]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodeTypeOfKind
