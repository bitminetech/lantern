import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodePoolDrop

open Lantern.Models Lantern.Contract

/-- The owner supplies the verified part extent and selected index. The
pointers reference four disjoint borrows including two fields of Node. -/
structure Args where
  index : Nat
  count : Nat
  rows : Nat
  out : Nat
  pos : Nat
  len : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.index,a.count,a.rows,a.out]
def row (a : Args) (j : Nat) := a.rows + j*96
def cell (a : Args) : Nat → Nat
  | 0 => row a a.pos
  | 1 => a.count
  | _+2 => a.out

structure Entry (m : Memory) (a : Args) : Prop where
  indexAligned : a.index % 8 = 0
  indexFit : Fits a.index 8
  countAligned : a.count % 8 = 0
  countFit : Fits a.count 8
  rowsAligned : a.rows % 8 = 0
  rowsFit : Fits a.rows (a.len*96)
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  indexOut : Apart a.index 8 a.out 8
  indexRows : Apart a.index 8 a.rows (a.len*96)
  indexCount : Apart a.index 8 a.count 8
  countRows : Apart a.count 8 a.rows (a.len*96)
  countOut : Apart a.count 8 a.out 8
  rowsOut : Apart a.rows (a.len*96) a.out 8
  length : u64At m a.count = a.len
  selected : u64At m a.index = a.pos
  valid : a.pos < a.len

def Readable (a : Args) (p : Address) :=
  Within a.index 8 p ∨ Within a.count 8 p ∨ Within a.rows (a.len*96) p
def Writable (a : Args) (p : Address) :=
  Within (row a a.pos) 8 p ∨ Within a.count 8 p ∨ Within a.out 8 p

def trim (topic : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if topic j = 0 then trim topic j else j+1

/-- Decode the part count, index, topic and data ID via ETHLIB. The
selected entry is already free when measuring the retained prefix. -/
def ref (m : Memory) (a : Args) : Nat → Nat
  | 0 => 0
  | 1 => trim (fun j => if j = SeenSize.ethRead m a.index 8 then 0 else
      SeenSize.ethRead m (row a j) 8) (SeenSize.ethRead m a.count 8)
  | _+2 => SeenSize.ethRead m (row a (SeenSize.ethRead m a.index 8)+16) 8

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 3, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_pool_drop"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a p => Within a.count 8 p ∨ Within a.rows (a.len*96) p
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




def topic (m : Memory) (a : Args) (j : Nat) :=
  if j = a.pos then 0 else u64At m (row a j)
def kept (m : Memory) (a : Args) := trim (topic m a)
def data (m : Memory) (a : Args) := u64At m (row a a.pos+16)
def value (m : Memory) (a : Args) : Nat → Nat
  | 0 => 0
  | 1 => kept m a a.len
  | _+2 => data m a

theorem agrees (he : Entry m a) : ref m a = value m a := by
  funext i
  match i with
  | 0 => rfl
  | 1 => simp only [ref,SeenSize.ethRead_eq]
         change trim (fun j => if j = u64At m a.index then 0 else u64At m (row a j)) (u64At m a.count) = _
         rw [he.selected,he.length];rfl
  | _+2 => simp only [ref,SeenSize.ethRead_eq]
           change u64At m (row a (u64At m a.index)+16) = _
           rw [he.selected];rfl

theorem kept_le (m : Memory) (a : Args) (n : Nat) : kept m a n ≤ n := by
  unfold kept
  induction n with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [trim];split <;> omega

theorem Entry.bound (he : Entry m a) : a.len < 2^64 := he.length ▸ SeenSize.u64At_lt m a.count

theorem valueLt (he : Entry m a) (i : Nat) : value m a i < 2^64 := by
  match i with
  | 0 => exact Nat.zero_lt_succ _
  | 1 => exact Nat.lt_of_le_of_lt (kept_le m a a.len) he.bound
  | _+2 => exact SeenSize.u64At_lt _ _

theorem Entry.fit (he : Entry m a) {j : Nat} (h : j < a.len) : Fits (row a j) 8 := by
  have := he.rowsFit;unfold Fits row at *;omega

theorem Entry.dataFit (he : Entry m a) : Fits (row a a.pos+16) 8 := by
  have := he.rowsFit;have := he.valid;unfold Fits row at *;omega

theorem align (he : Entry m a) (j : Nat) : row a j % 8 = 0 := by
  have := he.rowsAligned;unfold row;omega

theorem allowRead {j : Nat} (h : j < a.len) {q : Address} (hp : Within (row a j) 8 q) : Readable a q := by
  right;right;unfold Within row at *;omega

theorem allowData (he : Entry m a) {q : Address} (hp : Within (row a a.pos+16) 8 q) : Readable a q := by
  have := he.valid;right;right;unfold Within row at *;omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (_hi : i < 3) : Fits (cell a i) 8 := by
  match i with
  | 0 => exact he.fit he.valid
  | 1 => exact he.countFit
  | _+2 => exact he.outFit

theorem offsetWrite {q : Address} {i : Nat} (_hi : i < 3) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  match i with
  | 0 => exact .inl hq
  | 1 => exact .inr (.inl hq)
  | _+2 => exact .inr (.inr hq)

theorem separated (he : Entry m a) {i j : Nat} (hij : i < j) (hj : j < 3) :
    Apart (cell a i) 8 (cell a j) 8 := by
  have := he.countRows;have := he.countOut;have := he.rowsOut;have := he.valid
  have h : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [cell,row,Apart] at * <;> omega

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 3)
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
  have := he.wordFit (show j < 3 by omega)
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 3 m') (he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees he]
  exact ⟨rfl,hc.words⟩


structure Cleared (m : Memory) (a : Args) (f : Memory) : Prop where
  first : Filled m a 1 f
  outside : ∀ p, ¬Within (row a a.pos) 8 p → f p = m p

theorem Cleared.length (hc : Cleared m a m') (he : Entry m a) : u64At m' a.count = a.len := by
  apply Eq.trans _ he.length
  apply GetMaxPayloadGasLimit.u64At_congr
  intro i hi
  apply hc.outside
  have := he.countFit;have := he.countRows;have := he.valid
  unfold Within Fits Apart row at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem Cleared.read (hc : Cleared m a m') (he : Entry m a) {j : Nat} (hj : j < a.len) :
    u64At m' (row a j) = topic m a j := by
  unfold topic
  by_cases eq : j = a.pos
  · rw [ite_eq_left eq,eq];exact (hc.first.words 0 (by decide)).2
  rw [ite_eq_right eq]
  apply GetMaxPayloadGasLimit.u64At_congr
  intro i hi
  apply hc.outside
  have := he.fit hj
  unfold Within Fits row at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem topicEq (he : Entry m a) (same : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p)
    {j : Nat} (hj : j < a.len) : topic m a j = topic m' a j := by
  unfold topic;split
  · rfl
  apply GetMaxPayloadGasLimit.u64At_congr
  intro i hi
  apply same _ (allowRead hj _) (by exact id)
  have := he.fit hj
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

/-- Per-ISA traces visit slots from right to left, stopping at the first
occupied slot or after testing slot zero. -/
def scan {α : Type} (m : Memory) (a : Args) (probe : Nat → List α) (again stop : List α) :
    Nat → List α
  | 0 => stop
  | j+1 => probe j ++ (if topic m a j = 0 then again ++ scan m a probe again stop j else stop)

theorem scanEq {α : Type} (he : Entry m a)
    (same : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p)
    (probe : Nat → List α) (again stop : List α) {n : Nat} (hn : n ≤ a.len) :
    scan m a probe again stop n = scan m' a probe again stop n := by
  induction n with
  | zero => rfl
  | succ j ih => rw [scan,scan,topicEq he same (show j < a.len by omega),ih (by omega)]

end Lantern.Reference.NodePoolDrop
