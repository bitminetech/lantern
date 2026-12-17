import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeEnvelopeImport

open Lantern.Models Lantern.Contract

structure Args where
  payload : Nat
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.payload,a.view,a.out]
def cell (a : Args) : Nat → Nat
  | 0 => a.view+40
  | 1 => a.view+144
  | 2 => a.out
  | _+3 => a.out+8

structure Entry (_ : Memory) (a : Args) : Prop where
  payloadAligned : a.payload % 8 = 0
  payloadFit : Fits a.payload 8
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 152
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 16
  disjoint : Apart a.out 16 a.view 152
  payloadOut : Apart a.payload 8 a.out 16
  payloadView : Apart a.payload 8 a.view 152

def Readable (a : Args) (p : Address) := Within a.payload 8 p ∨ Within a.view 152 p
def Writable (a : Args) (p : Address) :=
  Within (a.view+40) 8 p ∨ Within (a.view+144) 8 p ∨ Within a.out 16 p

/-- Install the supplied payload decision and the IMPORTING marker. The work
uses the entry's original post-state ID and envelope byte ID. All three
public inputs are decoded with ETHLIB's little-endian reader. -/
def ref (m : Memory) (a : Args) : Nat → Nat
  | 0 => SeenSize.ethRead m a.payload 8
  | 1 => 5
  | 2 => SeenSize.ethRead m a.view 8
  | _+3 => SeenSize.ethRead m (a.view+136) 8

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 4, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_envelope_import"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.view 152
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



theorem Entry.sub (he : Entry m a) {off : Nat} (h : off+8 ≤ 152) : Fits (a.view+off) 8 := by
  have := he.viewFit
  unfold Fits at *
  omega

theorem Entry.align (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.view+off)%8 = 0 := by
  rw [Nat.add_mod,he.viewAligned,h]

theorem allowRead {off : Nat} (h : off+8 ≤ 152) {q : Address} (hp : Within (a.view+off) 8 q) :
    Readable a q := by
  right;unfold Within at *;omega


theorem Entry.payloadSub (he : Entry m a) {off : Nat} (h : off+8 ≤ 8) : Fits (a.payload+off) 8 := by
  have := he.payloadFit
  unfold Fits at *
  omega

theorem Entry.payloadAlign (he : Entry m a) {off : Nat} (h : off % 8 = 0) : (a.payload+off)%8 = 0 := by
  rw [Nat.add_mod,he.payloadAligned,h]

theorem allowPayload {off : Nat} (h : off+8 ≤ 8) {q : Address} (hp : Within (a.payload+off) 8 q) :
    Readable a q := by
  left;unfold Within at *;omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (_hi : i < 4) : Fits (cell a i) 8 := by
  have := he.outFit
  have := he.viewFit
  match i with
  | 0 | 1 | 2 | _+3 => simp only [Fits,cell] at *;omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  match i with
  | 0 | 1 | 2 | _+3 => simp [cell,Nat.add_mod,he.outAligned,he.viewAligned]

theorem offsetWrite {q : Address} {i : Nat} (_hi : i < 4) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  match i with
  | 0 | 1 | 2 | _+3 => simp only [Writable,Within,cell] at *;omega

theorem separated (he : Entry m a) {i j : Nat} (hij : i < j) (hj : j < 4) :
    Apart (cell a i) 8 (cell a j) 8 := by
  have := he.disjoint
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hj' with rfl|rfl|rfl <;> rcases hi' with rfl|rfl|rfl <;>
    simp only [Apart,cell] at * <;> omega

abbrev W := BitVec 64
def word (m : Memory) (p : Nat) := addr (u64At m p)
def output (m : Memory) (a : Args) : Nat → W
  | 0 => word m a.payload
  | 1 => 5
  | 2 => word m a.view
  | _+3 => word m (a.view+136)

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl


theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => simp only [ref,value,output,decode] <;> rfl

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 4)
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
  have := he.wordFit (show j < 4 by omega)
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 4 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodeEnvelopeImport
