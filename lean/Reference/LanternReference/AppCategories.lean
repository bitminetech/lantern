import EthLib.Base.Proofs.ByteOrder
import LanternReference.ConsensusEquality
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.AppCategories

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  row : Nat
  out : Nat
  deriving DecidableEq, Repr

def Args.child (a : Args) := a.row + 8

def argsList (a : Args) := [a.view,a.row,a.out]
def cell (a : Args) (i : Nat) := a.out+i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 32
  rowAligned : a.row % 8 = 0
  rowFit : Fits a.row 40
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 8
  apart : Apart a.out 8 a.view 32
  separate : Apart a.out 8 a.row 40

def Readable (a : Args) (p : Address) := Within a.view 32 p ∨ Within a.row 40 p
def Writable (a : Args) (p : Address) := Within a.out 8 p

/-- Compare the length and all 24 name bytes as a single packed ETHLIB key.
The caller supplies canonical zero padding for a short name. -/
def key (m : Memory) (p : Nat) :=
  EthLib.Base.packBytes (Vector.ofFn (n := 32) fun i => byteAt m (p+i.val))

def ref (m : Memory) (a : Args) (_ : Nat) :=
  if key m a.view = key m a.child then SeenSize.ethRead m a.row 8 else 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 1, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_app_categories"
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



theorem Entry.childAligned (he : Entry m a) : a.child % 8 = 0 := by
  simp [Args.child,he.rowAligned]

theorem Entry.childFit (he : Entry m a) : Fits a.child 32 := by
  have := he.rowFit
  unfold Fits Args.child at *
  omega

theorem Entry.maskFit (he : Entry m a) : Fits a.row 8 := by
  have := he.rowFit
  unfold Fits at *
  omega

theorem nameRead {q : Address} (h : Within a.child 32 q) : Readable a q := by
  right
  unfold Within Args.child at *
  omega

theorem maskRead {q : Address} (h : Within a.row 8 q) : Readable a q := by
  right
  unfold Within at *
  omega

theorem fieldFit {p off : Nat} (fit : Fits p 32) (h : off+8 ≤ 32) : Fits (p+off) 8 := by
  unfold Fits at *
  omega

theorem fieldAligned {p off : Nat} (align : p%8 = 0) (h : off%8 = 0) : (p+off)%8 = 0 := by
  rw [Nat.add_mod,align,h]

theorem fieldRead {p off : Nat} (h : off+8 ≤ 32) {q : Address} (hp : Within (p+off) 8 q) :
    Within p 32 q := by
  unfold Within at *;omega

theorem Entry.wordFit (he : Entry m a) {i : Nat} (hi : i < 1) : Fits (cell a i) 8 := by
  have := he.outFit
  simp only [Fits,cell] at *
  omega

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : (cell a i) % 8 = 0 := by
  simp [cell,Nat.add_mod,he.outAligned]

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 1) (hq : Within (cell a i) 8 q) :
    Writable a q := by
  simp only [Writable,Within,cell] at *
  omega

theorem separated (_he : Entry m a) {i j : Nat} (hij : i < j) (_hj : j < 1) :
    Apart (cell a i) 8 (cell a j) 8 := by
  simp only [Apart,cell]
  omega

abbrev W := BitVec 64
def word (m : Memory) (p : Nat) := addr (u64At m p)
def mismatch (m : Memory) (a : Args) : W :=
  (word m (a.view+0) ^^^ word m (a.child+0)) |||
    (word m (a.view+8) ^^^ word m (a.child+8)) |||
    (word m (a.view+16) ^^^ word m (a.child+16)) |||
    (word m (a.view+24) ^^^ word m (a.child+24))

def output (m : Memory) (a : Args) (_ : Nat) : W :=
  if mismatch m a = 0 then word m a.row else 0

def value (m : Memory) (a : Args) (i : Nat) := (output m a i).toNat
theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

theorem decode (m : Memory) (p : Nat) : SeenSize.ethRead m p 8 = (word m p).toNat := by
  rw [SeenSize.ethRead_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]
  rfl



theorem wordNat (m : Memory) (p : Nat) : (word m p).toNat = u64At m p := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

theorem matchesRoot (m : Memory) (a : Args) : mismatch m a = 0 ↔
    ConsensusEquality.root m a.view = ConsensusEquality.root m a.child := by
  rw [ConsensusEquality.root_eq]
  change mismatch m a = 0#64 ↔ _
  simp only [mismatch,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
  simp only [← BitVec.toNat_inj,
    wordNat,ConsensusEquality.words,Nat.add_assoc,Bool.and_eq_true,decide_eq_true_eq,
    and_true,and_assoc,Nat.add_zero] <;> rfl

theorem keyEq (m : Memory) (p q : Nat) :
    key m p = key m q ↔ ConsensusEquality.root m p = ConsensusEquality.root m q := by
  constructor
  · intro h
    have equal := congrArg ByteArray.data h
    unfold ConsensusEquality.root
    ext i hi
    have atByte := congrArg (fun x : Array UInt8 => x[i]?) equal
    simpa [key,EthLib.Base.packBytes,hi] using atByte
  · exact fun h => congrArg EthLib.Base.packBytes h

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  simp only [ref,keyEq,← matchesRoot,decode,value,output]
  split <;> rfl

structure Filled (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (cell a j) (value m a j)

theorem empty (m : Memory) (a : Args) : Filled m a 0 m :=
  ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Filled.next {n : Nat} (hc : Filled m a n m') (he : Entry m a) (hn : n < 1)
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
  have := he.wordFit (show j < 1 by omega)
  have sep := separated he (show j < n by omega) hn
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled m a 1 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.AppCategories
