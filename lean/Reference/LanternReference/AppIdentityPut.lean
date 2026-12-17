import EthLib.Base.Proofs.ByteOrder
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.AppIdentityPut

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.out]
abbrev dst (a : Args) := a.out

structure Entry (_ : Memory) (a : Args) : Prop where
  outAligned : a.out % 8 = 0
  outFit : Fits (dst a) 984

def Readable (_ : Args) (_ : Address) := False
def Writable (a : Args) (p : Address) := Within a.out 984 p
def Header (a : Args) (p : Address) := Within a.out 48 p

/-- The complete fixed event, including its inline ByteList of 936 bytes.
ETHLIB supplies the little-endian encoding of each header word. -/
def field : Nat → Nat
  | 0 => 48 + 936
  | 1 => 12
  | 2 => 0
  | 3 => 24 + 936
  | 4 => 24
  | _ => 936

def ref (i : Nat) := ByteOrder.ofLE (ByteOrder.toLE 8 (field i))

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ (∀ i < 6, HoldsU64 f (dst a+i*8) (ref i)) ∧
    ∀ q, Within (a.out+48) 936 q → f q = m q

def spec : Spec Args where
  name := "lantern_app_identity_put"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => Writable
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

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 6) : Fits (dst a+i*8) 8 := by
  have := he.outFit
  unfold Fits at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (dst a+i*8) % 8 = 0 := by
  simp [dst,Nat.add_mod,he.outAligned]


theorem offsetHeader {q : Address} {i : Nat} (hi : i < 6) (hq : Within (dst a+i*8) 8 q) :
    Header a q := by
  unfold Header dst Within at *
  omega

theorem headerInside {q : Address} (h : Header a q) : Writable a q := by
  unfold Header Writable Within at *
  omega

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 6) (hq : Within (dst a+i*8) 8 q) :
    Writable a q := headerInside (offsetHeader hi hq)

abbrev value (_ : Memory) (_ : Args) := field

theorem fieldLt (i : Nat) : field i < 2^64 := by
  unfold field
  split <;> decide

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := fieldLt i

theorem agrees : ref = field := by
  funext i
  rw [ref, ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (fieldLt i)

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  outside : ∀ p, ¬Header a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (dst a+j*8) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 6)
    (store : HoldsU64 m'' (dst a+n*8) (value m a n))
    (outside : ∀ q, ¬Within (dst a+n*8) 8 q → m'' q = m' q) :
    Filled m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetHeader hn hw))).trans (hc.outside q h)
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

theorem Filled.frame {n : Nat} (hc : Filled m a n m') :
    ∀ p, ¬Writable a p → m' p = m p :=
  fun p h => hc.outside p (fun h' => h (headerInside h'))

theorem Filled.finish (hc : Filled m a 6 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result, agrees]
  refine ⟨rfl,hc.words,?_⟩
  intro p hp
  apply hc.outside
  unfold Header Within at *
  omega

end Lantern.Reference.AppIdentityPut
