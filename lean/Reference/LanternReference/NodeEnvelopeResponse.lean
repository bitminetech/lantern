import EthLib.Consensus.Gossip.Message
import LanternReference.AppFork
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeEnvelopeResponse

open Lantern.Models Lantern.Contract

structure Args where
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]
def cell (a : Args) (i : Nat) := a.out + i*8

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 32
  outAligned : a.out % 8 = 0
  outFit : Fits a.out 16
  disjoint : Apart a.out 16 a.view 32

def Readable (a : Args) (p : Address) := Within a.view 32 p
def Writable (a : Args) (p : Address) := Within a.out 16 p

/-- ETHLIB admits execution payload envelope gossip from Gloas. -/
def firstFork := (AppFork.number .glamsterdam).getD 8

theorem firstFork_eq : firstFork = 7 := rfl

theorem available (f : Fork) :
    firstFork ≤ f.number ↔ EthLib.Base.Fork.glamsterdam ≤ forkToEthLib f := by
  cases f <;> decide

/-- By-root responses can replace an invalid envelope. A bid with missing
columns waits for blobs instead of proceeding to envelope processing. -/
def join (block envelope fork available : Nat) : Nat × Nat :=
  if block ≠ 4 ∧ (envelope = 0 ∨ envelope = 7) ∧ firstFork ≤ fork then
    if available = 0 then (2,0) else (1,1)
  else (0,0)

def ref (m : Memory) (a : Args) (i : Nat) : Nat :=
  let pair := join (SeenSize.ethRead m a.view 8) (SeenSize.ethRead m (a.view+8) 8)
    (SeenSize.ethRead m (a.view+16) 8) (SeenSize.ethRead m (a.view+24) 8)
  if i = 0 then pair.1 else if i = 1 then pair.2 else 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 2, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_envelope_response"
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


theorem Entry.input (he : Entry m a) {i : Nat} (hi : i < 4) : Fits (a.view+i*8) 8 := by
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

def selected (block envelope fork : BitVec 64) : Prop :=
  block ≠ 4 ∧ (envelope = 0 ∨ envelope = 7) ∧ 7 ≤ fork.toNat

instance (x y z : BitVec 64) : Decidable (selected x y z) := by unfold selected; infer_instance

def transition (x y z w : BitVec 64) (i : Nat) : BitVec 64 :=
  if selected x y z then
    if i = 0 then (if w = 0 then 2 else 1) else if i = 1 then (if w = 0 then 0 else 1) else 0
  else 0

def value (m : Memory) (a : Args) (i : Nat) : Nat :=
  (transition (addr (u64At m a.view)) (addr (u64At m (a.view+8)))
    (addr (u64At m (a.view+16))) (addr (u64At m (a.view+24))) i).toNat

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 :=
  BitVec.isLt _

private theorem words (x y z w : BitVec 64) (i : Nat) :
    let pair := join x.toNat y.toNat z.toNat w.toNat
    (if i = 0 then pair.1 else if i = 1 then pair.2 else 0) =
      (transition x y z w i).toNat := by
  have h (a b : BitVec 64) : a = b ↔ a.toNat = b.toNat :=
    ⟨congrArg _,BitVec.eq_of_toNat_eq⟩
  simp [transition,selected,join,firstFork_eq,ne_eq,h,apply_ite BitVec.toNat]
  by_cases hsel : ¬x.toNat = 4 ∧ (y.toNat = 0 ∨ y.toNat = 7) ∧ 7 ≤ z.toNat <;>
    by_cases hw : w.toNat = 0 <;> simp [hsel,hw]

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  have rd (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  unfold value
  rw [← words, rd, rd, rd, rd]
  simp only [ref,SeenSize.ethRead_eq,u64At]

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

theorem Filled.finish (hc : Filled m a 2 m') (_he : Entry m a) : result m a Status.OK m' := by
  rw [result,agrees]
  exact ⟨rfl,hc.words⟩

end Lantern.Reference.NodeEnvelopeResponse
