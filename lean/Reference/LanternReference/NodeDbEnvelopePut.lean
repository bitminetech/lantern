import LanternReference.ConsensusEquality
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeDbEnvelopePut

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  child : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.child,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 248
  childAligned : a.child % 8 = 0
  childFit : Fits a.child 248
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 32
  apart : Apart a.out 32 a.view 248
  separate : Apart a.out 32 a.child 248

def Readable (a : Args) (p : Address) := Within a.view 248 p ∨ Within a.child 248 p
def Writable (a : Args) (p : Address) := Within a.out 32 p

/-- Only an imported envelope whose execution hash is the child's parent
hash can supply the archive record. Compare complete ETHLIB roots. -/
def ref (m : Memory) (a : Args) : Nat → Nat
  | 0 => if SeenSize.ethRead m (a.view+224) 8 = 6 ∧
            ConsensusEquality.root m (a.view+176) = ConsensusEquality.root m (a.child+144)
         then 6 else 0
  | 1 => SeenSize.ethRead m (a.view+216) 8
  | 2 => SeenSize.ethRead m (a.view+232) 8
  | _+3 => SeenSize.ethRead m (a.view+64) 8

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 4, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_db_envelope_put"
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



theorem fieldFit {p off : Nat} (fit : Fits p 248) (h : off+8 ≤ 248) : Fits (p+off) 8 := by
  unfold Fits at *
  omega

theorem fieldAligned {p off : Nat} (align : p%8 = 0) (h : off%8 = 0) : (p+off)%8 = 0 := by
  rw [Nat.add_mod,align,h]

theorem fieldRead {p off : Nat} (h : off+8 ≤ 248) {q : Address} (hp : Within (p+off) 8 q) :
    Within p 248 q := by
  unfold Within at *;omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 4) : Fits (cell a i) 8 := by
  have := he.outFit
  simp only [Fits,cell] at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 4) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  simp only [Writable,Within,cell] at *
  omega

theorem separated (_he : Entry m a) {i j : Nat} (hij : i < j) (_hj : j < 4) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [Apart,cell]
  omega

abbrev W := BitVec 64
def word (m : Memory) (p : Nat) := addr (u64At m p)
def mismatch (m : Memory) (a : Args) : W :=
  word m (a.view+224) ^^^ 6 |||
    (word m (a.view+176) ^^^ word m (a.child+144)) |||
    (word m (a.view+184) ^^^ word m (a.child+152)) |||
    (word m (a.view+192) ^^^ word m (a.child+160)) |||
    (word m (a.view+200) ^^^ word m (a.child+168))

def output (m : Memory) (a : Args) : Nat → W
  | 0 => if mismatch m a = 0 then 6 else 0
  | 1 => word m (a.view+216)
  | 2 => word m (a.view+232)
  | _+3 => word m (a.view+64)

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl



theorem wordNat (m : Memory) (p : Nat) : (word m p).toNat = u64At m p := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

theorem matchesRoot (m : Memory) (a : Args) : mismatch m a = 0 ↔
    SeenSize.ethRead m (a.view+224) 8 = 6 ∧
    ConsensusEquality.root m (a.view+176) = ConsensusEquality.root m (a.child+144) := by
  rw [ConsensusEquality.root_eq,decode]
  change mismatch m a = 0#64 ↔ _
  simp only [mismatch,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
  simp only [← BitVec.toNat_inj,
    wordNat,ConsensusEquality.words,Nat.add_assoc,Bool.and_eq_true,decide_eq_true_eq,
    and_true,and_assoc] <;> rfl

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  match i with
  | 0 =>
    simp only [value,output,ref,← matchesRoot]
    split <;> rfl
  | 1 | 2 | _+3 => simp only [ref,value,output,decode]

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

end Lantern.Reference.NodeDbEnvelopePut
