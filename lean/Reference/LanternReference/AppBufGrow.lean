import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.AppBufGrow

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out + i*8

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 16
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 16
  disjoint : Apart a.out 16 a.view 16
  ordered : u64At m (a.view+8) ≤ u64At m a.view
  limit : u64At m a.view * 48 < 2^64

def Readable (a : Args) (p : Address) := Within a.view 16 p
def Writable (a : Args) (p : Address) := Within a.out 16 p

def entryBytes : Nat := 24

def layout (capacity live i : Nat) :=
  if i = 0 then live * entryBytes else (2 * capacity) * entryBytes

theorem coverage (capacity live : Nat) (h : live ≤ capacity) (hl : capacity * 48 < 2^64) :
    layout capacity live 0 ≤ layout capacity live 1 / 2 ∧
    layout capacity live 1 / 2 = capacity * entryBytes ∧
    layout capacity live 1 < 2^64 ∧
    (0 < capacity → layout capacity live 0 + entryBytes ≤ layout capacity live 1) := by
  simp [layout,entryBytes]
  omega

def ref (m : Memory) (a : Args) :=
  layout (SeenSize.ethRead m a.view 8) (SeenSize.ethRead m (a.view+8) 8)

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 2, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_app_buf_grow"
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


theorem Entry.input (he : Entry m a) {i : Nat} (hi : i < 2) : Fits (a.view+i*8) 8 := by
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

def value (m : Memory) (a : Args) (i : Nat) : Nat :=
  let capacity := addr (u64At m a.view)
  let live := addr (u64At m (a.view+8))
  (if i = 0 then (live + live + live) <<< 3 else (capacity + capacity + capacity) <<< 4).toNat

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 :=
  BitVec.isLt _

theorem agrees {m : Memory} {a : Args} (he : Entry m a) : ref m a = value m a := by
  have triple (x : BitVec 64) (hx : x.toNat * 48 < 2^64) :
      (x+x+x).toNat = 3*x.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_add,Nat.mod_eq_of_lt
      (show x.toNat + x.toNat < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have exactLayout (x y : BitVec 64) (h : y.toNat ≤ x.toNat) (hl : x.toNat * 48 < 2^64) (i : Nat) :
      layout x.toNat y.toNat i =
      (if i = 0 then (y+y+y) <<< 3 else (x+x+x) <<< 4).toNat := by
    unfold layout entryBytes
    split <;> simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,triple x hl,triple y (by omega)]
    all_goals rw [Nat.mod_eq_of_lt (by omega)];omega
  have rd (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  funext i
  have eq := exactLayout (addr (u64At m a.view)) (addr (u64At m (a.view+8)))
    (by rw [rd,rd];exact he.ordered) (by rw [rd];exact he.limit) i
  rw [rd,rd] at eq
  simpa only [ref,SeenSize.ethRead_eq,u64At,value] using eq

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

theorem Filled.finish (hc : Filled m a 2 m') (he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees he]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.AppBufGrow
