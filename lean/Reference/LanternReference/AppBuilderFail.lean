import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.AppBuilderFail

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
abbrev dst (a : Args) := a.out

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 8
  outAligned : a.out % 8 = 0
  outFit : Fits (dst a) 24
  disjoint : Apart a.out 24 a.view 8

def Readable (a : Args) (p : Address) := Within a.view 8 p
def Writable (a : Args) (p : Address) := Within a.out 24 p

/-- NODE_EV_BUILDER failure record. The wire call word reserves bit 8 for failure.
Decode the public call with ETHLIB and preserve all its other bits. -/
def ref (m : Memory) (a : Args) : Nat → Nat
  | 0 => 24
  | 1 => 15
  | _+2 => SeenSize.ethRead m a.view 8 ||| 256

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 3, HoldsU64 f (dst a+i*8) (ref m a i)

def spec : Spec Args where
  name := "lantern_app_builder_fail"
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

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 3) : Fits (dst a+i*8) 8 := by
  have := he.outFit
  unfold Fits at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (dst a+i*8) % 8 = 0 := by
  simp [dst,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 3) (hq : Within (dst a+i*8) 8 q) :
    Writable a q := by
  unfold Writable dst Within at *
  omega


def pick (m : Memory) (a : Args) := addr (u64At m a.view) ||| 256#64

def value (m : Memory) (a : Args) : Nat → Nat
  | 0 => 24
  | 1 => 15
  | _+2 => (pick m a).toNat

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := by
  match i with
  | 0 => change 24 < 2^64;decide
  | 1 => change 15 < 2^64;decide
  | j+2 => exact (pick m a).isLt

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  match i with
  | 0 | 1 => rfl
  | j+2 =>
    simp only [ref, value, pick, SeenSize.ethRead_eq, addr, BitVec.toNat_or,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]
    rfl

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (dst a+j*8) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 3)
    (store : HoldsU64 m'' (dst a+n*8) (value m a n))
    (outside : ∀ q, ¬Within (dst a+n*8) 8 q → m'' q = m' q) :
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
  have := he.outFit
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 3 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.AppBuilderFail
