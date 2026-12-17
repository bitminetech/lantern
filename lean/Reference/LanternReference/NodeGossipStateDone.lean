import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeGossipStateDone

open Lantern.Models Lantern.Contract

structure Args where
  id : Nat
  rows : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.id,a.rows,a.out]
def cell (a : Args) : Nat → Nat
  | 0 => a.rows+48
  | 1 => a.rows+104
  | _+2 => a.out

structure Entry (_ : Memory) (a : Args) : Prop where
  idAligned : a.id % 8 = 0
  idFit : Fits a.id 8
  rowsAligned : a.rows % 8 = 0
  rowsFit : Fits a.rows 112
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  disjoint : Apart a.out 8 a.rows 112
  idOut : Apart a.id 8 a.out 8
  idRows : Apart a.id 8 a.rows 112

def Readable (a : Args) (p : Address) := Within a.id 8 p ∨ Within a.rows 112 p
def Writable (a : Args) (p : Address) :=
  Within a.out 8 p ∨ Within (a.rows+48) 8 p ∨ Within (a.rows+104) 8 p

/-- ETHLIB little-endian fields of the internal two-entry proposer cache.
A null handle is inert. Consume only the first matching nonzero handle,
saturating at zero uses. An uncached handle is returned for release. -/
def ref (m : Memory) (a : Args) : Nat → Nat :=
  let id := SeenSize.ethRead m a.id 8
  let a0 := SeenSize.ethRead m a.rows 8
  let n0 := SeenSize.ethRead m (a.rows+48) 8
  let a1 := SeenSize.ethRead m (a.rows+56) 8
  let n1 := SeenSize.ethRead m (a.rows+104) 8
  let left := if id = a0 then 0 else id
  fun i => match i with
  | 0 => if id = a0 ∧ id ≠ 0 then n0 - 1 else n0
  | 1 => if left = a1 ∧ left ≠ 0 then n1 - 1 else n1
  | _+2 => if left = a1 then 0 else left

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 3, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_gossip_state_done"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.rows 112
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



theorem Entry.sub (he : Entry m a) {off : Nat} (h : off+8 ≤ 112) : Fits (a.rows+off) 8 := by
  have := he.rowsFit
  unfold Fits at *
  omega

theorem Entry.align (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.rows+off)%8 = 0 := by
  rw [Nat.add_mod,he.rowsAligned,h]

theorem allowRead {off : Nat} (h : off+8 ≤ 112) {q : Address} (hp : Within (a.rows+off) 8 q) :
    Readable a q := by
  right;unfold Within at *;omega

theorem nextRow (he : Entry m a) (first : ∀ p, ¬Within (a.rows+48) 8 p → m' p = m p)
    {off : Nat} (lo : 56 ≤ off) (hi : off+8 ≤ 112) : u64At m' (a.rows+off) = u64At m (a.rows+off) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro i h
  apply first
  have hf := he.rowsFit
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (_hi : i < 3) : Fits (cell a i) 8 := by
  have := he.rowsFit
  have := he.outFit
  match i with
  | 0 | 1 | _+2 => simp only [cell,Fits] at *;omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  match i with
  | 0 | 1 | _+2 => simp [cell,Nat.add_mod,he.rowsAligned,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (_hi : i < 3) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  match i with
  | 0 => exact .inr (.inl hq)
  | 1 => exact .inr (.inr hq)
  | _+2 => exact .inl hq

theorem separated (he : Entry m a) {i j : Nat} (hij : i < j) (hj : j < 3) :
    Apart (cell a i) 8 (cell a j) 8 := by
  have := he.disjoint
  match i,j with
  | 0,1 | 0,_+2 | 1,_+2 => simp only [cell,Apart] at *;omega
  | 0,0 | 1,0 | 1,1 | _+2,_ => omega

def word (m : Memory) (p : Nat) := addr (u64At m p)
def rest (id key : BitVec 64) := if id = key then (0 : BitVec 64) else id
def decrease (id key n : BitVec 64) :=
  if id = key ∧ id ≠ 0 ∧ n ≠ 0 then n - 1 else n

def leftId (m : Memory) (a : Args) := rest (word m a.id) (word m a.rows)
def output (m : Memory) (a : Args) : Nat → BitVec 64
  | 0 => decrease (word m a.id) (word m a.rows) (word m (a.rows+48))
  | 1 => decrease (leftId m a) (word m (a.rows+56)) (word m (a.rows+104))
  | _+2 => rest (leftId m a) (word m (a.rows+56))
def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl

theorem restNat (id key : BitVec 64) :
    (if id.toNat = key.toNat then 0 else id.toNat) = (rest id key).toNat := by
  simp only [BitVec.toNat_inj,rest];split <;> rfl

theorem decreaseNat (id key n : BitVec 64) :
    (if id.toNat = key.toNat ∧ id.toNat ≠ 0 then n.toNat-1 else n.toNat) =
      (decrease id key n).toNat := by
  have nz (w : BitVec 64) : w ≠ 0 ↔ w.toNat ≠ 0 := not_congr BitVec.toNat_inj.symm
  simp only [decrease,BitVec.toNat_inj,nz]
  by_cases h : id = key ∧ id.toNat ≠ 0
  · by_cases pos : n.toNat ≠ 0
    · rw [ite_eq_left h,ite_eq_left ⟨h.1,h.2,pos⟩,BitVec.toNat_sub,show (1 : BitVec 64).toNat = 1 from rfl]
      omega
    · rw [ite_eq_left h,ite_eq_right (fun k => pos k.2.2)]
      omega
  · rw [ite_eq_right h,ite_eq_right (fun k => h ⟨k.1,k.2.1⟩)]

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  match i with
  | 0 | 1 | _+2 => simp only [ref,value,output,decode,restNat,decreaseNat,leftId]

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

theorem Filled.finish (hc : Filled m a 3 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodeGossipStateDone
