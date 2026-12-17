import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeEnvelopeImportEvent

open Lantern.Models Lantern.Contract

structure Args where
  topic : Nat
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.topic,a.view,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  topicAligned : a.topic % 8 = 0
  topicFit : Fits a.topic 8
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 104
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 16
  disjoint : Apart a.out 16 a.view 104
  topicOut : Apart a.topic 8 a.out 16
  topicView : Apart a.topic 8 a.view 104

def Readable (a : Args) (p : Address) := Within a.topic 8 p ∨ Within a.view 104 p
def Writable (a : Args) (p : Address) := Within a.out 16 p

/-- Decode the public event inputs with ETHLIB. The optimistic flag is bit 9,
set for a payload whose execution has not yet been validated. -/
def ref (m : Memory) (a : Args) (i : Nat) : Nat :=
  let topic := SeenSize.ethRead m a.topic 8
  let status := SeenSize.ethRead m a.view 8
  let id := SeenSize.ethRead m (a.view+96) 8
  if i = 0 then id else if status = 2 then topic ||| 512 else topic

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 2, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_envelope_import_event"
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



theorem Entry.sub (he : Entry m a) {off : Nat} (h : off+8 ≤ 104) : Fits (a.view+off) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.align (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.view+off)%8 = 0 := by
  rw [Nat.add_mod,he.viewAligned,h]

theorem allowRead {off : Nat} (h : off+8 ≤ 104) {q : Address} (hp : Within (a.view+off) 8 q) :
    Readable a q := by
  right;unfold Within at *;omega


theorem Entry.topicSub (he : Entry m a) {off : Nat} (h : off+8 ≤ 8) : Fits (a.topic+off) 8 := by
  have := he.topicFit
  unfold Fits at *
  omega

theorem Entry.topicAlign (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.topic+off)%8 = 0 := by
  rw [Nat.add_mod,he.topicAligned,h]

theorem allowTopic {off : Nat} (h : off+8 ≤ 8) {q : Address} (hp : Within (a.topic+off) 8 q) :
    Readable a q := by
  left;unfold Within at *;omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 2) : Fits (cell a i) 8 := by
  have := he.outFit
  simp only [Fits,cell] at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 2) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  simp only [Writable,Within,cell] at *
  omega

theorem separated (_he : Entry m a) {i j : Nat} (hij : i < j) (_hj : j < 2) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [Apart,cell]
  omega

abbrev W := BitVec 64
def word (m : Memory) (p : Nat) := addr (u64At m p)
def argument (topic status : W) : W := if status = 2 then topic ||| 512 else topic

def output (m : Memory) (a : Args) (i : Nat) : W :=
  if i = 0 then word m (a.view+96) else argument (word m a.topic) (word m a.view)

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl


theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  have two (w : W) : w.toNat = 2 ↔ w = 2 := by bv_omega
  simp only [ref,decode,two,value,output,argument]
  by_cases j : i = 0 <;> by_cases st : word m a.view = 2 <;>
    simp only [j,st,ite_true,ite_false,BitVec.toNat_or] <;> rfl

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

end Lantern.Reference.NodeEnvelopeImportEvent
