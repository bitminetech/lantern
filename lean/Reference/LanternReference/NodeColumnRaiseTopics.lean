import EthLib.Consensus.Gossip.Topics
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeColumnRaiseTopics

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

def fresh (after prior : Nat) := after &&& (after ^^^ prior)

theorem membership (after prior j : Nat) :
    (fresh after prior).testBit j = true ↔
      after.testBit j = true ∧ prior.testBit j = false := by
  simp [fresh,Nat.testBit_and,Nat.testBit_xor]
  cases after.testBit j <;> cases prior.testBit j <;> decide

/-- Project each column onto its subnet before removing any old topics. -/
def projected (count columns : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs =>
    (if columns.testBit c then 2 ^ (c % count) else 0) ||| projected count columns cs

theorem projection (count columns j : Nat) (cs : List Nat) :
    (projected count columns cs).testBit j = true ↔
      ∃ c ∈ cs, columns.testBit c = true ∧ c % count = j := by
  induction cs with
  | nil => simp [projected]
  | cons c cs ih =>
    cases h : columns.testBit c <;>
      simp [projected,h,Nat.testBit_or,ih] <;> try grind

def required (cfg : EthLib.Consensus.Config) (columns j : Nat) : Prop :=
  ∃ c < 128, columns.testBit c = true ∧
    EthLib.Consensus.computeSubnetForDataColumnSidecar cfg (UInt64.ofNat c) =
      .ok (UInt64.ofNat j)

theorem projectedTopics (cfg : EthLib.Consensus.Config) (columns j : Nat)
    (hc : cfg.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0) (hj : j < 128) :
    (projected cfg.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat columns (List.range 128)).testBit j = true ↔
      required cfg columns j := by
  rw [projection,required]
  apply exists_congr
  intro c
  rw [List.mem_range]
  apply and_congr_right
  intro h
  apply and_congr_right
  intro _
  unfold EthLib.Consensus.computeSubnetForDataColumnSidecar
  simp only [hc,↓reduceIte]
  change _ ↔ (Except.ok (UInt64.ofNat c % cfg.DATA_COLUMN_SIDECAR_SUBNET_COUNT) :
    Except (EthLib.Networking.Gossip.SubnetError EthLib.Consensus.ShuffleError) UInt64) = .ok (UInt64.ofNat j)
  rw [Except.ok.injEq,← UInt64.toNat_inj,
      show ∀ x y : UInt64, (x % y).toNat = x.toNat % y.toNat from fun _ _ => BitVec.toNat_umod,
      UInt64.toNat_ofNat_of_lt' (by omega : c < 2^64),UInt64.toNat_ofNat_of_lt' (by omega : j < 2^64)]

theorem newTopics (cfg : EthLib.Consensus.Config) (after prior j : Nat)
    (hc : cfg.DATA_COLUMN_SIDECAR_SUBNET_COUNT ≠ 0) (hj : j < 128) :
    let image := fun columns => projected cfg.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat columns (List.range 128)
    (fresh (image after) (image prior)).testBit j = true ↔
      required cfg after j ∧ ¬required cfg prior j := by
  dsimp only
  rw [membership,projectedTopics cfg after j hc hj,← projectedTopics cfg prior j hc hj]
  simp

def ref (m : Memory) (a : Args) (i : Nat) : Nat :=
  let read := fun p => SeenSize.ethRead m (a.view+p) 8
  if i = 0 then fresh (read 0) (read 8)
  else if i = 1 then fresh (read 16) (read 24) else 0

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ ∀ i < 2, HoldsU64 f (cell a i) (ref m a i)

def spec : Spec Args where
  name := "lantern_node_column_raise_topics"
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

def selected (x y : BitVec 64) := x &&& (x ^^^ y)

def transition (x y z w : BitVec 64) (i : Nat) : BitVec 64 :=
  if i = 0 then selected x y else if i = 1 then selected z w else 0

def value (m : Memory) (a : Args) (i : Nat) : Nat :=
  (transition (addr (u64At m a.view)) (addr (u64At m (a.view+8)))
    (addr (u64At m (a.view+16))) (addr (u64At m (a.view+24))) i).toNat

theorem valueLt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := BitVec.isLt _

private theorem words (x y z w : BitVec 64) (i : Nat) :
    (if i = 0 then fresh x.toNat y.toNat else if i = 1 then fresh z.toNat w.toNat else 0) =
      (transition x y z w i).toNat := by
  simp [transition,selected,fresh,apply_ite BitVec.toNat]

theorem agrees (m : Memory) (a : Args) : ref m a = value m a := by
  funext i
  have rd (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
  unfold value
  rw [← words, rd, rd, rd, rd]
  simp only [ref,SeenSize.ethRead_eq,u64At,Nat.add_zero]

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

end Lantern.Reference.NodeColumnRaiseTopics
