import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeDropPeer

open Lantern.Models Lantern.Contract

/-- The owner supplies the verified part extent and selected byte offset. The
pointers reference three disjoint borrows including two fields of Node. -/
structure Args where
  index : Nat
  count : Nat
  rows : Nat
  pos : Nat
  len : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.index,a.count,a.rows]
def row (a : Args) (j : Nat) := a.rows + j*240
def src (a : Args) (j : Nat) := row a (a.len-1) + j*8
def cell (a : Args) : Nat → Nat
  | 0 => a.count
  | j+1 => row a a.pos + j*8

structure Entry (m : Memory) (a : Args) : Prop where
  indexAligned : a.index % 8 = 0
  indexFit : Fits a.index 8
  countAligned : a.count % 8 = 0
  countFit : Fits a.count 8
  rowsAligned : a.rows % 8 = 0
  rowsFit : Fits a.rows (a.len*240)
  indexRows : Apart a.index 8 a.rows (a.len*240)
  indexCount : Apart a.index 8 a.count 8
  countRows : Apart a.count 8 a.rows (a.len*240)
  length : u64At m a.count = a.len
  selected : u64At m a.index = a.pos*240
  valid : a.pos < a.len

def Readable (a : Args) (p : Address) :=
  Within a.index 8 p ∨ Within a.count 8 p ∨ Within a.rows (a.len*240) p
def Writable (a : Args) (p : Address) :=
  Within a.count 8 p ∨ Within (row a a.pos) 240 p

/-- Remove one public NodePeer from the verified occupied prefix.
The last entry's thirty little-endian words replace the selected entry.
The old last slot is unchanged, including on self-removal. -/
def ref (m : Memory) (a : Args) : Nat → Nat
  | 0 => SeenSize.ethRead m a.count 8 - 1
  | j+1 => SeenSize.ethRead m (row a (SeenSize.ethRead m a.count 8 - 1) + j*8) 8

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 31, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_drop_peer"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a p => Within a.count 8 p ∨ Within a.rows (a.len*240) p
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




def value (m : Memory) (a : Args) : Nat → Nat
  | 0 => a.len-1
  | j+1 => u64At m (src a j)

theorem agrees (he : Entry m a) : ref m a = value m a := by
  funext i
  have count : SeenSize.ethRead m a.count 8 = a.len := by
    rw [SeenSize.ethRead_eq];exact he.length
  cases i <;> simp only [ref,count,value,src,SeenSize.ethRead_eq] <;> rfl

theorem Entry.destination (he : Entry m a) :
    a.rows + SeenSize.ethRead m a.index 8 = row a a.pos := by
  rw [SeenSize.ethRead_eq]
  exact congrArg (a.rows + ·) he.selected

theorem Entry.bound (he : Entry m a) : a.len < 2^64 := he.length ▸ SeenSize.u64At_lt m a.count

theorem Entry.dec (he : Entry m a) : addr a.len - 1 = addr (a.len-1) := by
  have := he.valid
  have eq : addr a.len = addr (a.len-1) + 1 := by
    conv => lhs; rw [show a.len = a.len-1+1 by omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  rw [eq,BitVec.add_sub_cancel]

theorem valueLt (he : Entry m a) (i : Nat) : value m a i < 2^64 := by
  cases i with
  | zero => have := he.bound;rw [value];omega
  | succ _ => exact SeenSize.u64At_lt _ _

theorem Entry.srcFit (he : Entry m a) {j : Nat} (h : j < 30) : Fits (src a j) 8 := by
  have := he.rowsFit;have := he.valid;unfold Fits src row at *;omega

theorem Entry.srcAligned (he : Entry m a) (j : Nat) : src a j % 8 = 0 := by
  have := he.rowsAligned;unfold src row;omega

theorem allowRead (he : Entry m a) {j : Nat} (h : j < 30) {q : Address} (hp : Within (src a j) 8 q) :
    Readable a q := by
  have := he.valid;right;right;unfold Within src row at *;omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 31) : Fits (cell a i) 8 := by
  cases i with
  | zero => exact he.countFit
  | succ _ => have := he.rowsFit;have := he.valid;simp only [Fits,cell,row] at *;omega

theorem Entry.wordAligned (he : Entry m a) (j : Nat) : cell a j % 8 = 0 := by
  cases j <;> simp [cell,row,Nat.add_mod,he.countAligned,he.rowsAligned] <;> omega

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 31) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  cases i with
  | zero => exact .inl hq
  | succ _ => right;simp only [cell,Within] at *;omega

theorem separated (he : Entry m a) {i j : Nat} (hij : i < j) (hj : j < 31) :
    Apart (cell a i) 8 (cell a j) 8 := by
  have := he.countRows;have := he.valid
  cases i <;> cases j <;> simp only [cell,row,Apart] at * <;> omega

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  pending : ∀ j, j < 30 → n ≤ j+1 → u64At mem (src a j) = u64At m (src a j)
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 31)
    (store : HoldsU64 m'' (cell a n) (value m a n))
    (outside : ∀ q, ¬Within (cell a n) 8 q → m'' q = m' q) :
    Filled m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetWrite hn hw))).trans (hc.frame q h)
  · intro j hj later
    refine (GetMaxPayloadGasLimit.u64At_congr ?_).trans (hc.pending j hj (by omega))
    intro k hk
    apply outside
    have fit := he.srcFit hj
    have := he.countRows
    have := he.valid
    simp only [Within,Fits,src,row,Apart] at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    cases n <;> simp only [cell,row] at * <;> omega
  intro j hj
  by_cases e : j = n
  · subst j;exact store
  have h := hc.words j (by omega)
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply outside
  have := he.wordFit (show j < 31 by omega)
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 31 m') (he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees he]
  exact ⟨rfl,hc.words⟩


end Lantern.Reference.NodeDropPeer
