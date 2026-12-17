import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodePoolCheckDone

open Lantern.Models Lantern.Contract

structure Args where
  event : Nat
  rows : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.event,a.rows,a.out]
def cell (a : Args) : Nat → Nat
  | 0 => a.rows+8
  | _+1 => a.out

structure Entry (_ : Memory) (a : Args) : Prop where
  eventAligned : a.event % 8 = 0
  eventFit : Fits a.event 80
  rowsAligned : a.rows % 8 = 0
  rowsFit : Fits a.rows 24
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  disjoint : Apart a.out 8 a.rows 24
  eventOut : Apart a.event 80 a.out 8
  eventRows : Apart a.event 80 a.rows 24

def Readable (a : Args) (p : Address) := Within a.event 80 p ∨ Within a.rows 24 p
def Writable (a : Args) (p : Address) := Within a.out 8 p ∨ Within (a.rows+8) 8 p

/-- Completion only applies while the indexed entry is occupied, checking,
and still holds the same BufferId. ETHLIB supplies little-endian decoding. -/
def ref (m : Memory) (a : Args) (i : Nat) : Nat :=
  let data := SeenSize.ethRead m (a.event+48) 8
  let code := SeenSize.ethRead m (a.event+72) 8
  let topic := SeenSize.ethRead m a.rows 8
  let state := SeenSize.ethRead m (a.rows+8) 8
  let stored := SeenSize.ethRead m (a.rows+16) 8
  let live := data = stored ∧ topic ≠ 0 ∧ state = 2
  if i = 0 then (if live ∧ code = Status.OK then 1 else state)
  else if live ∧ code ≠ Status.OK then 1 else 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 2, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_pool_check_done"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.rows 24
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



theorem Entry.sub (he : Entry m a) {off : Nat} (h : off+8 ≤ 24) : Fits (a.rows+off) 8 := by
  have := he.rowsFit
  unfold Fits at *
  omega

theorem Entry.align (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.rows+off)%8 = 0 := by
  rw [Nat.add_mod,he.rowsAligned,h]

theorem allowRead {off : Nat} (h : off+8 ≤ 24) {q : Address} (hp : Within (a.rows+off) 8 q) :
    Readable a q := by
  right;unfold Within at *;omega


theorem Entry.eventSub (he : Entry m a) {off : Nat} (h : off+8 ≤ 80) : Fits (a.event+off) 8 := by
  have := he.eventFit
  unfold Fits at *
  omega

theorem Entry.eventAlign (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.event+off)%8 = 0 := by
  rw [Nat.add_mod,he.eventAligned,h]

theorem allowEvent {off : Nat} (h : off+8 ≤ 80) {q : Address} (hp : Within (a.event+off) 8 q) :
    Readable a q := by
  left;unfold Within at *;omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (_hi : i < 2) : Fits (cell a i) 8 := by
  cases i
  · exact he.sub (by decide)
  · exact he.outFit

theorem offsetWrite {q : Address} {i : Nat} (_hi : i < 2) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  cases i
  · exact .inr hq
  · exact .inl hq

theorem separated (he : Entry m a) {i j : Nat} (hij : i < j) (hj : j < 2) :
    Apart (cell a i) 8 (cell a j) 8 := by
  have := he.disjoint
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  unfold Apart at *
  simp only [cell];omega

abbrev W := BitVec 64
def word (m : Memory) (p : Nat) := addr (u64At m p)
def eligible (data stored topic state : W) : W :=
  if data = stored ∧ topic ≠ 0 ∧ state = 2 then 1 else 0
def accepted (live code : W) : W := if code = 0 then live else 0

def output (m : Memory) (a : Args) (i : Nat) : W :=
  let state := word m (a.rows+8)
  let live := eligible (word m (a.event+48)) (word m (a.rows+16)) (word m a.rows) state
  let ok := accepted live (word m (a.event+72))
  if i = 0 then state - ok else live - ok

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl


theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  have two (w : W) : w.toNat = 2 ↔ w = 2 := by bv_omega
  have ok (w : W) : w.toNat = Status.OK ↔ w = 0 := by change w.toNat = 0 ↔ w = 0; bv_omega
  simp only [ref,decode,BitVec.toNat_inj,two,ok,value,output,accepted,eligible,ne_eq]
  generalize word m (a.event+48) = d
  generalize word m (a.rows+16) = stored
  generalize word m (a.rows+8) = state
  generalize word m (a.event+72) = code
  generalize word m a.rows = topic
  have z (w : W) : w.toNat = 0 ↔ w = 0 := by bv_omega
  simp only [z]
  by_cases live : d = stored ∧ topic ≠ 0 ∧ state = 2
  · obtain ⟨rfl,h,rfl⟩ := live
    by_cases yes : code = 0 <;> by_cases n : i = 0 <;>
      simp only [h,yes,n,not_false_eq_true,not_true_eq_false,and_true,
        and_false,ite_true,ite_false] <;> rfl
  · by_cases n : i = 0 <;> by_cases yes : code = 0 <;>
      simp only [live,n,yes,false_and,ite_true,ite_false] <;> first | rfl | simp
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
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 2 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodePoolCheckDone
