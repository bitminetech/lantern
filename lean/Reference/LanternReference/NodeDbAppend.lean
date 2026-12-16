import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeDbAppend

open Lantern.Models Lantern.Contract

/-- The last three fields come from the caller's independent allocation and
layout information. Only the first six addresses occupy argument registers. -/
structure Args where
  list : Nat
  ident : Nat
  segment : Nat
  sidecars : Nat
  offset : Nat
  record : Nat
  extent : Nat
  start : Nat
  used : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.list,a.ident,a.segment,a.sidecars,a.offset,a.record]

abbrev countPtr (a : Args) := a.list+16
abbrev dst (a : Args) := a.list+a.start+a.used

structure Input (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  aligned : p % 8 = 0
  apart : Apart a.list a.extent p n

structure Entry (m : Memory) (a : Args) : Prop where
  listFit : Fits a.list a.extent
  listAligned : a.list % 8 = 0
  extentEq : u64At m a.list = a.extent
  startEq : u64At m (a.list+8) = a.start
  countEq : u64At m (countPtr a) = a.used
  header : 24 ≤ a.start
  startAligned : a.start % 8 = 0
  usedAligned : a.used % 8 = 0
  room : a.start+a.used+128 ≤ a.extent
  ident : Input a a.ident 8
  segment : Input a a.segment 8
  sidecars : Input a a.sidecars 8
  offset : Input a a.offset 8
  record : Input a a.record 80

def Readable (a : Args) (q : Address) :=
  Within a.list 24 q ∨ Within a.ident 8 q ∨ Within a.segment 8 q ∨
  Within a.sidecars 8 q ∨ Within a.offset 8 q ∨ Within a.record 80 q

def Writable (a : Args) (q : Address) :=
  Within (countPtr a) 8 q ∨ Within (dst a) 128 q

/-- Payload fields follow the node action layout. The DbRecord contains
exactly ten little-endian words, including its ByteList header. -/
def src (a : Args) : Nat → Nat
  | 0 => a.ident
  | 1 => a.segment
  | 2 => a.sidecars
  | 3 => a.offset
  | j+4 => a.record+j*8

def word (read : Nat → Nat) (a : Args) : Nat → Nat
  | 0 => 128
  | 1 => 9
  | j+2 => read (src a j)

def ref (m : Memory) (a : Args) :=
  let read := fun p => SeenSize.ethRead m p 8
  (read (countPtr a)+128, word read a)

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ HoldsU64 f (countPtr a) (ref m a).1 ∧
    ∀ i < 16, HoldsU64 f (dst a+i*8) ((ref m a).2 i)

def spec : Spec Args where
  name := "lantern_node_db_append"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.list a.extent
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

theorem Entry.outFit (he : Entry m a) : Fits (dst a) 128 := by
  have := he.room
  have := he.listFit
  unfold Fits dst at *
  omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 16) : Fits (dst a+i*8) 8 := by
  have := he.outFit
  unfold Fits at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (dst a+i*8) % 8 = 0 := by
  simp [dst,Nat.add_mod,he.listAligned,he.startAligned,he.usedAligned]

theorem Entry.usedLt (he : Entry m a) : a.used+128 < 2^64 := by
  have := he.room
  have := he.listFit
  have := he.header
  unfold Fits at *
  omega

theorem Entry.countFit (he : Entry m a) : Fits (countPtr a) 8 := by
  have := he.room
  have := he.listFit
  have := he.header
  unfold Fits countPtr at *
  omega

theorem Entry.startFit (he : Entry m a) : Fits (a.list+8) 8 := by
  have := he.countFit
  unfold Fits countPtr at *
  omega

theorem Entry.writtenInside (he : Entry m a) {q : Address} (hq : Writable a q) :
    Within a.list a.extent q := by
  have := he.room
  have := he.header
  unfold Writable countPtr dst Within at *
  omega

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 16) (hq : Within (dst a+i*8) 8 q) :
    Writable a q := by
  right
  unfold Within at *
  omega

theorem Entry.source (he : Entry m a) {i : Nat} (hi : i < 14) :
    Input a (src a i) 8 ∧ ∀ q, Within (src a i) 8 q → Readable a q := by
  match i with
  | 0 => exact ⟨he.ident,fun _ h => .inr (.inl h)⟩
  | 1 => exact ⟨he.segment,fun _ h => .inr (.inr (.inl h))⟩
  | 2 => exact ⟨he.sidecars,fun _ h => .inr (.inr (.inr (.inl h)))⟩
  | 3 => exact ⟨he.offset,fun _ h => .inr (.inr (.inr (.inr (.inl h))))⟩
  | j+4 =>
    obtain ⟨fit,al,sep⟩ := he.record
    simp only [src]
    refine ⟨⟨?_,?_,?_⟩,fun q h => .inr (.inr (.inr (.inr (.inr ?_))))⟩
    all_goals simp only [Fits,Apart,Within] at * <;> omega

abbrev value (m : Memory) (a : Args) := word (u64At m) a

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := by
  match i with
  | 0 => change 128 < 2^64;decide
  | 1 => change 9 < 2^64;decide
  | j+2 => exact SeenSize.u64At_lt _ _

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  count : HoldsU64 mem (countPtr a) (a.used+128)
  words : ∀ j, j < n → HoldsU64 mem (dst a+j*8) (value m a j)

theorem initial (eq : ∀ p, m' p = m p)
    (count : HoldsU64 m'' (countPtr a) (a.used+128))
    (outside : ∀ p, ¬Within (countPtr a) 8 p → m'' p = m' p) : Filled m a 0 m'' :=
  ⟨fun p h => (outside p (fun hw => h (.inl hw))).trans (eq p),count,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Filled.read {n i : Nat} (h : Filled m a n m') (he : Entry m a) (hi : i < 14) :
    u64At m' (src a i) = u64At m (src a i) := by
  obtain ⟨⟨fit,_,apart⟩,_⟩ := he.source hi
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  intro hw
  have inside := he.writtenInside hw
  unfold Fits Apart Within at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at inside
  omega

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 16)
    (store : HoldsU64 m'' (dst a+n*8) (value m a n))
    (outside : ∀ q, ¬Within (dst a+n*8) 8 q → m'' q = m' q) :
    Filled m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetWrite hn hw))).trans (hc.frame q h)
  · refine ⟨hc.count.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) hc.count.2⟩
    intro i hi
    apply outside
    have := he.countFit
    have := he.header
    unfold Within Fits countPtr dst at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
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

theorem Filled.finish (hc : Filled m a 16 m') (he : Entry m a) : result m a Status.OK m' := by
  have rd : (fun p => SeenSize.ethRead m p 8) = u64At m := by
    funext p
    exact SeenSize.ethRead_eq m p 8
  unfold result ref
  rw [rd]
  change _ ∧ HoldsU64 m' (countPtr a) (u64At m (countPtr a)+128) ∧ _
  rw [he.countEq]
  exact ⟨rfl,hc.count,hc.words⟩

end Lantern.Reference.NodeDbAppend
